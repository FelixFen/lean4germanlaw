import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.SexualOffencesThree

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s177_1 := "stgb.177.1.1.sexual-assault-against-the-recognisable-will-six-months-to-five-years"
abbrev s177_2 := "stgb.177.2.1.same-penalty-where-one-of-the-five-grounds-is-met"
abbrev s177_2n1 := "stgb.177.2.1.1.exploiting-that-the-person-cannot-form-or-express-a-contrary-will"
abbrev s177_2n2 := "stgb.177.2.1.2.exploiting-a-considerable-impairment-unless-consent-was-secured"
abbrev s177_2n3 := "stgb.177.2.1.3.exploiting-an-element-of-surprise"
abbrev s177_2n4 := "stgb.177.2.1.4.exploiting-a-situation-with-a-threatened-serious-harm-on-resistance"
abbrev s177_2n5 := "stgb.177.2.1.5.coercing-by-threat-of-a-serious-harm"
abbrev s177_3 := "stgb.177.3.1.attempt-is-punishable"
abbrev s177_4 := "stgb.177.4.1.inability-to-form-a-will-based-on-illness-or-disability-not-under-one-year"
abbrev s177_5 := "stgb.177.5.1.violence-threat-to-life-or-helplessness-not-under-one-year"
abbrev s177_5n1 := "stgb.177.5.1.1.using-violence-against-the-victim"
abbrev s177_5n2 := "stgb.177.5.1.2.threatening-danger-to-life-or-limb"
abbrev s177_5n3 := "stgb.177.5.1.3.exploiting-a-situation-of-helplessness-against-the-actor"
abbrev s177_6s1 := "stgb.177.6.1.especially-serious-cases-not-under-two-years"
abbrev s177_6s2 := "stgb.177.6.2.rule-examples-of-an-especially-serious-case"
abbrev s177_6n1 := "stgb.177.6.2.1.acts-degrading-the-victim-in-particular-penetration"
abbrev s177_6n2 := "stgb.177.6.2.2.offence-committed-jointly-by-several"
abbrev s177_7 := "stgb.177.7.1.weapon-means-of-resistance-or-danger-to-health-not-under-three-years"
abbrev s177_7n1 := "stgb.177.7.1.1.carrying-a-weapon-or-another-dangerous-tool"
abbrev s177_7n2 := "stgb.177.7.1.2.carrying-a-tool-or-means-to-prevent-or-overcome-resistance"
abbrev s177_7n3 := "stgb.177.7.1.3.endangering-the-victim-with-serious-damage-to-health"
abbrev s177_8 := "stgb.177.8.1.use-of-a-weapon-severe-mistreatment-or-danger-of-death-not-under-five-years"
abbrev s177_8n1 := "stgb.177.8.1.1.using-a-weapon-or-another-dangerous-tool-during-the-act"
abbrev s177_8n2 := "stgb.177.8.1.2.the-victim-is-severely-mistreated-or-endangered-in-life"
abbrev s177_8n2a := "stgb.177.8.1.2.a.severe-physical-mistreatment-during-the-act"
abbrev s177_8n2b := "stgb.177.8.1.2.b.danger-of-death-through-the-act"
abbrev s177_9a := "stgb.177.9.1.less-serious-cases-of-paragraphs-one-and-two-three-months-to-three-years"
abbrev s177_9b := "stgb.177.9.1.less-serious-cases-of-paragraphs-four-and-five-six-months-to-ten-years"
abbrev s177_9c := "stgb.177.9.1.less-serious-cases-of-paragraphs-seven-and-eight-one-to-ten-years"
abbrev s178 := "stgb.178.1.death-at-least-recklessly-caused-by-the-sexual-assault"
abbrev s180_1h := "stgb.180.1.1.person-under-sixteen-and-sexual-acts-with-a-third-person"
abbrev s180_1n1 := "stgb.180.1.1.1.promoting-by-mediation"
abbrev s180_1n2 := "stgb.180.1.1.2.promoting-by-granting-or-procuring-an-opportunity"
abbrev s180_1t := "stgb.180.1.1.promoting-up-to-three-years-or-fine"
abbrev s180_1s2 := "stgb.180.1.2.custodian-exception-unless-the-duty-of-upbringing-is-grossly-violated"
abbrev s180_2 := "stgb.180.2.1.inducing-or-promoting-paid-acts-of-a-person-under-eighteen"
abbrev s180_3 := "stgb.180.3.1.attempt-is-punishable-in-the-case-of-paragraph-two"
abbrev s180a_1 := "stgb.180a.1.1.commercial-establishment-keeping-persons-dependent-up-to-three-years-or-fine"
abbrev s180a_2 := "stgb.180a.2.1.same-penalty-for-housing-minors-or-exploiting-housed-persons"
abbrev s180a_2n1 := "stgb.180a.2.1.1.housing-a-person-under-eighteen-for-prostitution"
abbrev s180a_2n2 := "stgb.180a.2.1.2.urging-or-exploiting-a-person-who-is-housed"
abbrev s181a_1 := "stgb.181a.1.1.pimping-six-months-to-five-years"
abbrev s181a_1n1 := "stgb.181a.1.1.1.exploiting-a-person-engaged-in-prostitution"
abbrev s181a_1n2 := "stgb.181a.1.1.2.monitoring-for-gain-or-determining-the-circumstances-of-prostitution"
abbrev s181a_1t := "stgb.181a.1.1.ongoing-relationship-beyond-the-individual-case"
abbrev s181a_2 := "stgb.181a.2.1.impairing-independence-by-commercial-brokering-up-to-three-years-or-fine"
abbrev s181a_3 := "stgb.181a.3.1.the-same-applies-towards-a-spouse-or-partner"
abbrev s181b := "stgb.181b.1.court-may-order-supervision-of-conduct-after-listed-offences"
abbrev s182_1h := "stgb.182.1.1.person-under-eighteen-abused-exploiting-a-predicament"
abbrev s182_1n1 := "stgb.182.1.1.1.sexual-acts-on-the-person-or-let-them-be-done-to-the-actor"
abbrev s182_1n2 := "stgb.182.1.1.2.inducing-the-person-towards-a-third-person"
abbrev s182_1t := "stgb.182.1.1.abuse-in-a-predicament-up-to-five-years-or-fine"
abbrev s182_2 := "stgb.182.2.1.adult-abusing-a-person-under-eighteen-for-payment"
abbrev s182_3h := "stgb.182.3.1.person-over-twenty-one-abusing-a-person-under-sixteen"
abbrev s182_3n1 := "stgb.182.3.1.1.sexual-acts-on-the-person-or-let-them-be-done-to-the-actor"
abbrev s182_3n2 := "stgb.182.3.1.2.inducing-the-person-towards-a-third-person"
abbrev s182_3t := "stgb.182.3.1.exploiting-the-lack-of-ability-to-self-determination-up-to-three-years-or-fine"
abbrev s182_4 := "stgb.182.4.1.attempt-is-punishable"
abbrev s182_5 := "stgb.182.5.1.prosecution-in-paragraph-three-cases-only-on-request-or-public-interest"
abbrev s182_6 := "stgb.182.6.1.court-may-refrain-from-punishment-where-the-wrong-is-slight"
abbrev s183_1 := "stgb.183.1.1.exhibitionistic-act-by-a-man-up-to-one-year-or-fine"
abbrev s183_2 := "stgb.183.2.1.prosecution-only-on-request-or-public-interest"
abbrev s183_3 := "stgb.183.3.1.court-may-suspend-the-sentence-despite-a-need-for-longer-treatment"
abbrev s183_4 := "stgb.183.4.1.paragraph-three-applies-also-to-other-punishment-for-an-exhibitionistic-act"
abbrev s183_4n1 := "stgb.183.4.1.1.punished-under-another-provision-with-a-maximum-of-one-year"
abbrev s183_4n2 := "stgb.183.4.1.2.punished-under-section-174-or-176a"
abbrev s183a := "stgb.183a.1.public-sexual-acts-causing-annoyance-up-to-one-year-or-fine"
abbrev s184_1h := "stgb.184.1.1.pornographic-content-within-the-meaning-of-section-11"
abbrev s184_1n1 := "stgb.184.1.1.1.offering-or-making-available-to-a-person-under-eighteen"
abbrev s184_1n2 := "stgb.184.1.1.2.making-available-at-a-place-accessible-to-minors"
abbrev s184_1n3 := "stgb.184.1.1.3.retail-outside-shops-mail-order-or-lending-libraries"
abbrev s184_1n3a := "stgb.184.1.1.3a.commercial-rental-except-in-shops-closed-to-minors"
abbrev s184_1n4 := "stgb.184.1.1.4.importing-by-mail-order"
abbrev s184_1n5 := "stgb.184.1.1.5.advertising-publicly-at-a-place-accessible-to-minors"
abbrev s184_1n6 := "stgb.184.1.1.6.sending-without-being-requested"
abbrev s184_1n7 := "stgb.184.1.1.7.showing-in-a-paid-public-film-screening"
abbrev s184_1n8 := "stgb.184.1.1.8.preparing-a-use-under-numbers-one-to-seven"
abbrev s184_1n9 := "stgb.184.1.1.9.exporting-for-distribution-abroad-against-foreign-law"
abbrev s184_1t := "stgb.184.1.1.distribution-up-to-one-year-or-fine"
abbrev s184_2s1 := "stgb.184.2.1.numbers-one-and-two-do-not-apply-to-the-custodian"
abbrev s184_2s2 := "stgb.184.2.2.number-three-a-does-not-apply-in-dealings-with-commercial-borrowers"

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
  complaint : Evidence := .unknown
  publicInterest : Evidence := .unknown
  lowWrong : Evidence := .unknown
  -- § 177
  againstWill : Evidence := .unknown
  exploitsIncapacity : Evidence := .unknown
  exploitsImpairment : Evidence := .unknown
  assured : Evidence := .unknown
  exploitsSurprise : Evidence := .unknown
  exploitsThreatSituation : Evidence := .unknown
  coercedByThreat : Evidence := .unknown
  illnessBased : Evidence := .unknown
  usesViolence : Evidence := .unknown
  threatensLife : Evidence := .unknown
  exploitsHelplessness : Evidence := .unknown
  especiallySevere : Evidence := .unknown
  degradingActs : Evidence := .unknown
  jointly : Evidence := .unknown
  indicationRebutted : Evidence := .unknown
  carriesWeapon : Evidence := .unknown
  carriesMeans : Evidence := .unknown
  dangersHealth : Evidence := .unknown
  usesWeapon : Evidence := .unknown
  severeMistreatment : Evidence := .unknown
  dangerOfDeath : Evidence := .unknown
  lessSevere : Evidence := .unknown
  -- § 178
  deathCaused : Evidence := .unknown
  deathReckless : Evidence := .unknown
  -- § 180
  actsWithThird : Evidence := .unknown
  byMediation : Evidence := .unknown
  byOpportunity : Evidence := .unknown
  custodianActs : Evidence := .unknown
  dutyBreached : Evidence := .unknown
  inducesPaidActs : Evidence := .unknown
  mediatesPaidActs : Evidence := .unknown
  -- § 180a
  commercial : Evidence := .unknown
  runsEstablishment : Evidence := .unknown
  keptDependent : Evidence := .unknown
  housesMinor : Evidence := .unknown
  housesProstitute : Evidence := .unknown
  urgesProstitution : Evidence := .unknown
  exploitsHoused : Evidence := .unknown
  -- § 181a
  exploitsProstitute : Evidence := .unknown
  profitMotive : Evidence := .unknown
  monitors : Evidence := .unknown
  determinesCircumstances : Evidence := .unknown
  preventsExit : Evidence := .unknown
  relationBeyondCase : Evidence := .unknown
  impairsIndependence : Evidence := .unknown
  commercialBrokering : Evidence := .unknown
  towardsSpouse : Evidence := .unknown
  -- § 181b
  convictedListed : Evidence := .unknown
  -- § 182
  exploitsPredicament : Evidence := .unknown
  paid : Evidence := .unknown
  exploitsLackOfSelfDetermination : Evidence := .unknown
  -- § 183
  actorIsMan : Evidence := .unknown
  exhibitionistic : Evidence := .unknown
  harasses : Evidence := .unknown
  prisonSentence : Evidence := .unknown
  treatmentExpected : Evidence := .unknown
  punishedOther : Evidence := .unknown
  otherMaxMonths : Option Nat := none
  punishedSpecial : Evidence := .unknown
  -- § 183a
  publicly : Evidence := .unknown
  annoyance : Evidence := .unknown
  annoyanceKnowing : Evidence := .unknown
  coveredBy183 : Evidence := .unknown
  -- § 184
  pornContent : Evidence := .unknown
  offersContent : Evidence := .unknown
  atMinorPlace : Evidence := .unknown
  retailOutside : Evidence := .unknown
  rental : Evidence := .unknown
  rentalInClosedShop : Evidence := .unknown
  rentalToCommercial : Evidence := .unknown
  importsMailOrder : Evidence := .unknown
  advertises : Evidence := .unknown
  unsolicited : Evidence := .unknown
  paidFilmShow : Evidence := .unknown
  preparesUse : Evidence := .unknown
  exportsAbroad : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-- Alter in Jahren unter der Grenze; ohne Angabe nie erfüllt. -/
def below (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (a < limit) | none => false
/-- Alter in vollendeten Jahren mindestens an der Grenze; ohne Angabe nie erfüllt. -/
def atLeast (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (limit ≤ a) | none => false
/-- Wert höchstens an der Grenze; ohne Angabe nie erfüllt. -/
def atMost (limit : Nat) (value : Option Nat) : Bool := match value with | some a => decide (a ≤ limit) | none => false

/-- Strafrahmen: sechs Monate bis fünf Jahre (§ 177 Abs. 1 und 2, § 181a Abs. 1). -/
def range6to60 : Range := { minMonths := 6, maxMonths := 60 }
/-- Strafrahmen: drei Monate bis drei Jahre (§ 177 Abs. 9, minder schwere Fälle der Absätze 1 und 2). -/
def range3to36 : Range := { minMonths := 3, maxMonths := 36 }
/-- Strafrahmen: sechs Monate bis zehn Jahre (§ 177 Abs. 9, minder schwere Fälle der Absätze 4 und 5). -/
def range6to120 : Range := { minMonths := 6, maxMonths := 120 }
/-- Strafrahmen: ein Jahr bis zehn Jahre (§ 177 Abs. 9, minder schwere Fälle der Absätze 7 und 8). -/
def range12to120 : Range := { minMonths := 12, maxMonths := 120 }
/-- Strafrahmen: nicht unter einem Jahr (§ 177 Abs. 4 und 5), Höchstmaß 15 Jahre nach § 38 Abs. 2. -/
def rangeFrom1y : Range := { minMonths := 12 }
/-- Strafrahmen: nicht unter zwei Jahren (§ 177 Abs. 6). -/
def rangeFrom2y : Range := { minMonths := 24 }
/-- Strafrahmen: nicht unter drei Jahren (§ 177 Abs. 7). -/
def rangeFrom3y : Range := { minMonths := 36 }
/-- Strafrahmen: nicht unter fünf Jahren (§ 177 Abs. 8). -/
def rangeFrom5y : Range := { minMonths := 60 }
/-- Strafrahmen: nicht unter zehn Jahren, die zeitige Alternative des § 178. -/
def rangeFrom10y : Range := { minMonths := 120 }
/-- Strafrahmen: bis zu einem Jahr oder Geldstrafe (§§ 183, 183a, 184 Abs. 1). -/
def rangeUpTo1Year : Range := { minMonths := 1, maxMonths := 12, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu drei Jahren oder Geldstrafe (§§ 180 Abs. 1, 180a, 181a Abs. 2, 182 Abs. 3). -/
def rangeUpTo3Years : Range := { minMonths := 1, maxMonths := 36, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu fünf Jahren oder Geldstrafe (§§ 180 Abs. 2, 182 Abs. 1 und 2). -/
def rangeUpTo5Years : Range := { minMonths := 1, maxMonths := 60, fineMaxRates := some 360 }

/-! ## Gemeinsame Bausteine -/

def Act.intentF (h : Act) (s : String) : Guard := f "Der Täter handelt vorsätzlich" h.intent s
def Act.minor (h : Act) : Guard := .check "Die Person ist unter achtzehn Jahre alt" (below 18 h.victimAge)
def Act.under16 (h : Act) : Guard := .check "Die Person ist unter sechzehn Jahre alt" (below 16 h.victimAge)
def Act.act1 (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter nimmt die Handlung an der Person vor oder lässt sie an sich von ihr vornehmen" h.performs s]
def Act.byThird (h : Act) (s : String) : Guard :=
  f "Der Täter bestimmt die Person dazu, sexuelle Handlungen an oder von einem Dritten vorzunehmen oder zu dulden" h.inducesThird s
def Act.act2 (h : Act) (s : String) : Guard := .any [h.act1 s, h.byThird s]
def Act.attempt (h : Act) (s : String) : Guard := .all [
  f "Der Täter fasst den Tatentschluss" h.resolve s,
  f "Der Täter setzt zur Tat unmittelbar an" h.immediate s,
  .neg (f "Die Tat ist vollendet" h.completed s)]
def Act.requestOrInterest (h : Act) (s : String) : Guard := .any [
  f "Ein Strafantrag liegt vor" h.complaint s,
  f "Die Strafverfolgungsbehörde hält wegen des besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest s]

/-! ## § 177 -/

def Act.core1_177 (h : Act) (s : String) : Guard := .all [
  f "Die Handlung erfolgt gegen den erkennbaren Willen der Person" h.againstWill s, h.act2 s]
def Act.a1_177 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core1_177 s]
def Act.a2n1_177 (h : Act) (s : String) : Guard :=
  f "Der Täter nutzt aus, dass die Person nicht in der Lage ist, einen entgegenstehenden Willen zu bilden oder zu äußern" h.exploitsIncapacity s
def Act.a2n2_177 (h : Act) (s : String) : Guard := .all [
  f "Der Täter nutzt aus, dass die Person in der Bildung oder Äußerung des Willens erheblich eingeschränkt ist" h.exploitsImpairment s,
  .neg (f "Der Täter hat sich der Zustimmung der Person versichert" h.assured s)]
def Act.a2n3_177 (h : Act) (s : String) : Guard :=
  f "Der Täter nutzt ein Überraschungsmoment aus" h.exploitsSurprise s
def Act.a2n4_177 (h : Act) (s : String) : Guard :=
  f "Der Täter nutzt eine Lage aus, in der dem Opfer bei Widerstand ein empfindliches Übel droht" h.exploitsThreatSituation s
def Act.a2n5_177 (h : Act) (s : String) : Guard :=
  f "Der Täter hat die Person durch Drohung mit einem empfindlichen Übel zur Handlung genötigt" h.coercedByThreat s
def Act.ground2_177 (h : Act) (s : String) : Guard :=
  .any [h.a2n1_177 s, h.a2n2_177 s, h.a2n3_177 s, h.a2n4_177 s, h.a2n5_177 s]
def Act.core2_177 (h : Act) (s : String) : Guard := .all [h.ground2_177 s, h.act2 s]
def Act.a2_177 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core2_177 s]
def Act.base_177 (h : Act) (s : String) : Guard := .any [h.a1_177 s, h.a2_177 s]
def Act.a3_177 (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.core1_177 s, h.core2_177 s]]
def Act.a4_177 (h : Act) (s : String) : Guard := .all [h.intentF s, h.a2n1_177 s, h.act2 s,
  f "Die Unfähigkeit zur Willensbildung beruht auf einer Krankheit oder Behinderung des Opfers" h.illnessBased s]
def Act.a5n1_177 (h : Act) (s : String) : Guard := f "Der Täter wendet gegenüber dem Opfer Gewalt an" h.usesViolence s
def Act.a5n2_177 (h : Act) (s : String) : Guard := f "Der Täter droht dem Opfer mit gegenwärtiger Gefahr für Leib oder Leben" h.threatensLife s
def Act.a5n3_177 (h : Act) (s : String) : Guard :=
  f "Der Täter nutzt eine Lage aus, in der das Opfer der Einwirkung des Täters schutzlos ausgeliefert ist" h.exploitsHelplessness s
def Act.a5_177 (h : Act) (s : String) : Guard := .all [h.base_177 s, .any [h.a5n1_177 s, h.a5n2_177 s, h.a5n3_177 s]]
def Act.a6n1_177 (h : Act) (s : String) : Guard :=
  f "Der Täter vollzieht den Beischlaf oder nimmt ähnliche, das Opfer besonders erniedrigende Handlungen vor" h.degradingActs s
def Act.a6n2_177 (h : Act) (s : String) : Guard := f "Die Tat wird von mehreren gemeinschaftlich begangen" h.jointly s
def Act.a6s1_177 (h : Act) (s : String) : Guard := .all [h.base_177 s,
  f "Es liegt ein besonders schwerer Fall vor" h.especiallySevere s]
def Act.a6s2_177 (h : Act) (s : String) : Guard := .all [h.base_177 s, .any [h.a6n1_177 s, h.a6n2_177 s],
  .neg (f "Die Indizwirkung des Regelbeispiels ist entkräftet" h.indicationRebutted s)]
def Act.a7n1_177 (h : Act) (s : String) : Guard :=
  f "Der Täter führt eine Waffe oder ein anderes gefährliches Werkzeug bei sich" h.carriesWeapon s
def Act.a7n2_177 (h : Act) (s : String) : Guard :=
  f "Der Täter führt sonst ein Werkzeug oder Mittel bei sich, um Widerstand durch Gewalt oder Drohung mit Gewalt zu verhindern oder zu überwinden" h.carriesMeans s
def Act.a7n3_177 (h : Act) (s : String) : Guard :=
  f "Der Täter bringt das Opfer in die Gefahr einer schweren Gesundheitsschädigung" h.dangersHealth s
def Act.a7_177 (h : Act) (s : String) : Guard := .all [h.base_177 s, .any [h.a7n1_177 s, h.a7n2_177 s, h.a7n3_177 s]]
def Act.a8n1_177 (h : Act) (s : String) : Guard :=
  f "Der Täter verwendet bei der Tat eine Waffe oder ein anderes gefährliches Werkzeug" h.usesWeapon s
def Act.a8n2a_177 (h : Act) (s : String) : Guard := f "Der Täter misshandelt das Opfer bei der Tat körperlich schwer" h.severeMistreatment s
def Act.a8n2b_177 (h : Act) (s : String) : Guard := f "Der Täter bringt das Opfer durch die Tat in die Gefahr des Todes" h.dangerOfDeath s
def Act.a8n2_177 (h : Act) (s : String) : Guard := .any [h.a8n2a_177 s, h.a8n2b_177 s]
def Act.a8_177 (h : Act) (s : String) : Guard := .all [h.base_177 s, .any [h.a8n1_177 s, h.a8n2_177 s]]
def Act.lessSevereF (h : Act) (s : String) : Guard := f "Es liegt ein minder schwerer Fall vor" h.lessSevere s
def Act.a9a_177 (h : Act) (s : String) : Guard := .all [h.lessSevereF s, h.base_177 s]
def Act.a9b_177 (h : Act) (s : String) : Guard := .all [h.lessSevereF s, .any [h.a4_177 s, h.a5_177 s]]
def Act.a9c_177 (h : Act) (s : String) : Guard := .all [h.lessSevereF s, .any [h.a7_177 s, h.a8_177 s]]

/-! ## § 178 -/

def Act.a_178 (h : Act) (s : String) : Guard := .all [h.base_177 s,
  f "Der Täter verursacht durch die Tat den Tod des Opfers" h.deathCaused s,
  f "Der Täter handelt wenigstens leichtfertig" h.deathReckless s]

/-! ## § 180 -/

def Act.head_180 (h : Act) (s : String) : Guard := .all [h.under16,
  f "Es liegen sexuelle Handlungen der Person an oder vor einem Dritten oder eines Dritten an ihr vor" h.actsWithThird s]
def Act.exempt_180 (h : Act) (s : String) : Guard := .all [
  f "Der zur Sorge für die Person Berechtigte handelt" h.custodianActs s,
  .neg (f "Der Sorgeberechtigte verletzt durch das Vorschubleisten seine Erziehungspflicht gröblich" h.dutyBreached s)]
def Act.a1n1_180 (h : Act) (s : String) : Guard := f "Der Täter leistet durch seine Vermittlung Vorschub" h.byMediation s
def Act.a1n2_180 (h : Act) (s : String) : Guard := .all [
  f "Der Täter leistet durch Gewähren oder Verschaffen von Gelegenheit Vorschub" h.byOpportunity s,
  .neg (h.exempt_180 s)]
def Act.a1_180 (h : Act) (s : String) : Guard := .all [h.intentF s, h.head_180 s, .any [h.a1n1_180 s, h.a1n2_180 s]]
def Act.core2_180 (h : Act) (s : String) : Guard := .any [
  f "Der Täter bestimmt die Person zu entgeltlichen sexuellen Handlungen an oder vor einem Dritten" h.inducesPaidActs s,
  f "Der Täter leistet entgeltlichen sexuellen Handlungen durch seine Vermittlung Vorschub" h.mediatesPaidActs s]
def Act.a2_180 (h : Act) (s : String) : Guard := .all [h.intentF s, h.minor, h.core2_180 s]
def Act.a3_180 (h : Act) (s : String) : Guard := .all [h.attempt s, h.minor, h.core2_180 s]

/-! ## § 180a -/

def Act.a1_180a (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Der Täter handelt gewerbsmäßig" h.commercial s,
  f "Der Täter unterhält oder leitet einen Betrieb, in dem Personen der Prostitution nachgehen" h.runsEstablishment s,
  f "Die Personen werden in persönlicher oder wirtschaftlicher Abhängigkeit gehalten" h.keptDependent s]
def Act.a2n1_180a (h : Act) (s : String) : Guard := .all [h.minor,
  f "Der Täter gewährt der Person zur Ausübung der Prostitution Wohnung, gewerbsmäßig Unterkunft oder gewerbsmäßig Aufenthalt" h.housesMinor s]
def Act.a2n2_180a (h : Act) (s : String) : Guard := .all [
  f "Der Täter gewährt der Person zur Ausübung der Prostitution Wohnung" h.housesProstitute s,
  .any [f "Der Täter hält die Person zur Prostitution an" h.urgesProstitution s,
        f "Der Täter beutet die Person im Hinblick auf die Prostitution aus" h.exploitsHoused s]]
def Act.a2_180a (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a2n1_180a s, h.a2n2_180a s]]

/-! ## § 181a -/

def Act.a1n1_181a (h : Act) (s : String) : Guard :=
  f "Der Täter beutet eine Person aus, die der Prostitution nachgeht" h.exploitsProstitute s
def Act.a1n2_181a (h : Act) (s : String) : Guard := .all [
  f "Der Täter handelt seines Vermögensvorteils wegen" h.profitMotive s,
  .any [f "Der Täter überwacht die Person bei der Ausübung der Prostitution" h.monitors s,
        f "Der Täter bestimmt Ort, Zeit, Ausmaß oder andere Umstände der Prostitutionsausübung" h.determinesCircumstances s,
        f "Der Täter trifft Maßnahmen, die die Person davon abhalten sollen, die Prostitution aufzugeben" h.preventsExit s]]
def Act.rel_181a (h : Act) (s : String) : Guard :=
  f "Der Täter unterhält im Hinblick darauf Beziehungen zur Person, die über den Einzelfall hinausgehen" h.relationBeyondCase s
def Act.a1_181a (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a1n1_181a s, h.a1n2_181a s], h.rel_181a s]
def Act.core2_181a (h : Act) (s : String) : Guard := .all [
  f "Der Täter beeinträchtigt die persönliche oder wirtschaftliche Unabhängigkeit der Person" h.impairsIndependence s,
  f "Der Täter fördert die Prostitutionsausübung gewerbsmäßig durch Vermittlung sexuellen Verkehrs" h.commercialBrokering s]
def Act.a2_181a (h : Act) (s : String) : Guard := .all [h.intentF s, h.core2_181a s, h.rel_181a s]
def Act.a3_181a (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Der Täter handelt gegenüber seinem Ehegatten oder Lebenspartner" h.towardsSpouse s,
  .any [.all [.any [h.a1n1_181a s, h.a1n2_181a s], h.rel_181a s], .all [h.core2_181a s, h.rel_181a s]]]

/-! ## § 181b -/

def Act.a_181b (h : Act) (s : String) : Guard :=
  f "Der Täter ist wegen einer in § 181b genannten Straftat verurteilt" h.convictedListed s

/-! ## § 182 -/

def Act.h1_182 (h : Act) (s : String) : Guard := .all [h.minor,
  f "Der Täter nutzt eine Zwangslage der Person aus" h.exploitsPredicament s]
def Act.a1n1_182 (h : Act) (s : String) : Guard := h.act1 s
def Act.a1n2_182 (h : Act) (s : String) : Guard := h.byThird s
def Act.core1_182 (h : Act) (s : String) : Guard := .all [h.h1_182 s, .any [h.a1n1_182 s, h.a1n2_182 s]]
def Act.a1_182 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core1_182 s]
def Act.core2_182 (h : Act) (s : String) : Guard := .all [
  .check "Der Täter ist mindestens achtzehn Jahre alt" (atLeast 18 h.actorAge), h.minor,
  f "Die Handlung erfolgt gegen Entgelt" h.paid s, h.act1 s]
def Act.a2_182 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core2_182 s]
def Act.h3_182 (h : Act) (s : String) : Guard := .all [
  .check "Der Täter ist mindestens einundzwanzig Jahre alt" (atLeast 21 h.actorAge), h.under16]
def Act.a3n1_182 (h : Act) (s : String) : Guard := h.act1 s
def Act.a3n2_182 (h : Act) (s : String) : Guard := h.byThird s
def Act.core3_182 (h : Act) (s : String) : Guard := .all [h.h3_182 s, .any [h.a3n1_182 s, h.a3n2_182 s],
  f "Der Täter nutzt die ihm gegenüber fehlende Fähigkeit des Opfers zur sexuellen Selbstbestimmung aus" h.exploitsLackOfSelfDetermination s]
def Act.a3_182 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core3_182 s]
def Act.a4_182 (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.core1_182 s, h.core2_182 s, h.core3_182 s]]
def Act.a5_182 (h : Act) (s : String) : Guard := .all [h.a3_182 s, h.requestOrInterest s]
def Act.a6_182 (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.core1_182 s, h.core2_182 s, h.core3_182 s],
  f "Das Unrecht der Tat ist bei Berücksichtigung des Verhaltens der Person gering" h.lowWrong s]

/-! ## § 183 und § 183a -/

def Act.core_183 (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist ein Mann" h.actorIsMan s,
  f "Es liegt eine exhibitionistische Handlung vor" h.exhibitionistic s,
  f "Die Handlung belästigt eine andere Person" h.harasses s]
def Act.a1_183 (h : Act) (s : String) : Guard := .all [h.intentF s, h.core_183 s]
def Act.a2_183 (h : Act) (s : String) : Guard := .all [h.core_183 s, h.requestOrInterest s]
def Act.a3_183 (h : Act) (s : String) : Guard := .all [
  f "Eine Freiheitsstrafe liegt vor" h.prisonSentence s,
  f "Es ist zu erwarten, dass der Täter erst nach längerer Heilbehandlung keine exhibitionistischen Handlungen mehr vornehmen wird" h.treatmentExpected s]
def Act.a4n1_183 (h : Act) (s : String) : Guard := .all [
  f "Der Täter wird nach einer anderen Vorschrift bestraft" h.punishedOther s,
  .check "Die andere Vorschrift droht im Höchstmaß Freiheitsstrafe bis zu einem Jahr oder Geldstrafe an" (atMost 12 h.otherMaxMonths)]
def Act.a4n2_183 (h : Act) (s : String) : Guard :=
  f "Der Täter wird nach § 174 Abs. 3 Nr. 1 oder § 176a Abs. 1 Nr. 1 bestraft" h.punishedSpecial s
def Act.a4_183 (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine exhibitionistische Handlung vor" h.exhibitionistic s, .any [h.a4n1_183 s, h.a4n2_183 s], h.a3_183 s]
def Act.a_183a (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es liegt eine sexuelle Handlung vor" h.sexualAct s,
  f "Der Täter handelt öffentlich" h.publicly s,
  f "Die Handlung erregt ein Ärgernis" h.annoyance s,
  f "Der Täter handelt absichtlich oder wissentlich" h.annoyanceKnowing s,
  .neg (f "Die Tat ist in § 183 mit Strafe bedroht" h.coveredBy183 s)]

/-! ## § 184 -/

def Act.h_184 (h : Act) (s : String) : Guard := f "Es liegt ein pornographischer Inhalt im Sinne des § 11 Abs. 3 vor" h.pornContent s
def Act.exemptC_184 (h : Act) (s : String) : Guard := .all [
  f "Der zur Sorge für die Person Berechtigte handelt" h.custodianActs s,
  .neg (f "Der Sorgeberechtigte verletzt durch die Handlung seine Erziehungspflicht gröblich" h.dutyBreached s)]
def Act.exemptB_184 (h : Act) (s : String) : Guard :=
  f "Die Handlung erfolgt im Geschäftsverkehr mit gewerblichen Entleihern" h.rentalToCommercial s
def Act.a1n1_184 (h : Act) (s : String) : Guard := .all [h.minor,
  f "Der Täter bietet den Inhalt der Person an, überlässt oder macht ihn ihr zugänglich" h.offersContent s,
  .neg (h.exemptC_184 s)]
def Act.a1n2_184 (h : Act) (s : String) : Guard := .all [
  f "Der Täter macht den Inhalt an einem Ort zugänglich, der Personen unter achtzehn Jahren zugänglich ist oder von ihnen eingesehen werden kann" h.atMinorPlace s,
  .neg (h.exemptC_184 s)]
def Act.a1n3_184 (h : Act) (s : String) : Guard :=
  f "Der Täter bietet den Inhalt im Einzelhandel außerhalb von Geschäftsräumen, im Versandhandel oder in Leihbüchereien an oder überlässt ihn" h.retailOutside s
def Act.a1n3a_184 (h : Act) (s : String) : Guard := .all [
  f "Der Täter bietet den Inhalt im Wege gewerblicher Vermietung an oder überlässt ihn" h.rental s,
  .neg (f "Die Vermietung erfolgt in einem Ladengeschäft, das Personen unter achtzehn Jahren nicht zugänglich ist" h.rentalInClosedShop s),
  .neg (h.exemptB_184 s)]
def Act.a1n4_184 (h : Act) (s : String) : Guard :=
  f "Der Täter unternimmt es, den Inhalt im Wege des Versandhandels einzuführen" h.importsMailOrder s
def Act.a1n5_184 (h : Act) (s : String) : Guard :=
  f "Der Täter bietet den Inhalt öffentlich an einem für Minderjährige zugänglichen Ort oder durch Verbreiten von Schriften an oder bewirbt ihn" h.advertises s
def Act.a1n6_184 (h : Act) (s : String) : Guard :=
  f "Der Täter lässt den Inhalt an einen anderen gelangen, ohne dazu aufgefordert zu sein" h.unsolicited s
def Act.a1n7_184 (h : Act) (s : String) : Guard :=
  f "Der Täter zeigt den Inhalt in einer öffentlichen Filmvorführung gegen Entgelt" h.paidFilmShow s
def Act.a1n8_184 (h : Act) (s : String) : Guard :=
  f "Der Täter stellt den Inhalt her, bezieht, liefert oder hält ihn vorrätig, um ihn nach den Nummern 1 bis 7 zu verwenden" h.preparesUse s
def Act.a1n9_184 (h : Act) (s : String) : Guard :=
  f "Der Täter unternimmt es, den Inhalt auszuführen, um ihn im Ausland unter Verstoß gegen die dortigen Strafvorschriften zu verbreiten" h.exportsAbroad s
def Act.a1_184 (h : Act) (s : String) : Guard := .all [h.intentF s, h.h_184 s,
  .any [h.a1n1_184 s, h.a1n2_184 s, h.a1n3_184 s, h.a1n3a_184 s, h.a1n4_184 s, h.a1n5_184 s, h.a1n6_184 s, h.a1n7_184 s,
        h.a1n8_184 s, h.a1n9_184 s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-177-1" s177_1 (s!"Sexueller Übergriff gegen den erkennbaren Willen: {range6to60.text}") (h.a1_177 s177_1),
   b "stgb-177-2" s177_2 (s!"Sexueller Übergriff unter Ausnutzung einer der fünf Lagen, ebenso bestraft: {range6to60.text}") (h.a2_177 s177_2),
   b "stgb-177-2n1" s177_2n1 ("Ausnutzen der Unfähigkeit, einen entgegenstehenden Willen zu bilden oder zu äußern") (h.a2n1_177 s177_2n1),
   b "stgb-177-2n2" s177_2n2 ("Ausnutzen einer erheblichen Einschränkung der Willensbildung, sofern keine Zustimmung versichert wurde") (h.a2n2_177 s177_2n2),
   b "stgb-177-2n3" s177_2n3 ("Ausnutzen eines Überraschungsmoments") (h.a2n3_177 s177_2n3),
   b "stgb-177-2n4" s177_2n4 ("Ausnutzen einer Lage, in der bei Widerstand ein empfindliches Übel droht") (h.a2n4_177 s177_2n4),
   b "stgb-177-2n5" s177_2n5 ("Nötigung zur Handlung durch Drohung mit einem empfindlichen Übel") (h.a2n5_177 s177_2n5),
   b "stgb-177-3" s177_3 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range6to60).text}") (h.a3_177 s177_3),
   b "stgb-177-4" s177_4 (s!"Unfähigkeit zur Willensbildung auf Grund von Krankheit oder Behinderung: {rangeFrom1y.text}") (h.a4_177 s177_4),
   b "stgb-177-5" s177_5 (s!"Gewalt, Lebensgefahrdrohung oder schutzlose Lage: {rangeFrom1y.text}") (h.a5_177 s177_5),
   b "stgb-177-5n1" s177_5n1 ("Gewalt gegenüber dem Opfer") (h.a5n1_177 s177_5n1),
   b "stgb-177-5n2" s177_5n2 ("Drohung mit gegenwärtiger Gefahr für Leib oder Leben") (h.a5n2_177 s177_5n2),
   b "stgb-177-5n3" s177_5n3 ("Ausnutzen einer schutzlosen Lage") (h.a5n3_177 s177_5n3),
   b "stgb-177-6s1" s177_6s1 (s!"Besonders schwerer Fall: {rangeFrom2y.text}") (h.a6s1_177 s177_6s1),
   b "stgb-177-6s2" s177_6s2 (s!"Regelbeispiel eines besonders schweren Falls, sofern die Indizwirkung nicht entkräftet ist: {rangeFrom2y.text}") (h.a6s2_177 s177_6s2),
   b "stgb-177-6n1" s177_6n1 ("Besonders erniedrigende Handlungen, insbesondere mit Eindringen in den Körper (Vergewaltigung)") (h.a6n1_177 s177_6n1),
   b "stgb-177-6n2" s177_6n2 ("Gemeinschaftliche Begehung durch mehrere") (h.a6n2_177 s177_6n2),
   b "stgb-177-7" s177_7 (s!"Mitführen einer Waffe oder eines Mittels oder Gefahr einer schweren Gesundheitsschädigung: {rangeFrom3y.text}") (h.a7_177 s177_7),
   b "stgb-177-7n1" s177_7n1 ("Mitführen einer Waffe oder eines gefährlichen Werkzeugs") (h.a7n1_177 s177_7n1),
   b "stgb-177-7n2" s177_7n2 ("Mitführen eines Werkzeugs oder Mittels, um Widerstand zu überwinden") (h.a7n2_177 s177_7n2),
   b "stgb-177-7n3" s177_7n3 ("Gefahr einer schweren Gesundheitsschädigung des Opfers") (h.a7n3_177 s177_7n3),
   b "stgb-177-8" s177_8 (s!"Verwenden einer Waffe, schwere Misshandlung oder Todesgefahr: {rangeFrom5y.text}") (h.a8_177 s177_8),
   b "stgb-177-8n1" s177_8n1 ("Verwenden einer Waffe oder eines gefährlichen Werkzeugs") (h.a8n1_177 s177_8n1),
   b "stgb-177-8n2" s177_8n2 ("Schwere Misshandlung oder Todesgefahr des Opfers") (h.a8n2_177 s177_8n2),
   b "stgb-177-8n2a" s177_8n2a ("Körperlich schwere Misshandlung bei der Tat") (h.a8n2a_177 s177_8n2a),
   b "stgb-177-8n2b" s177_8n2b ("Gefahr des Todes durch die Tat") (h.a8n2b_177 s177_8n2b),
   b "stgb-177-9a" s177_9a (s!"Minder schwerer Fall der Absätze 1 und 2: {range3to36.text}") (h.a9a_177 s177_9a),
   b "stgb-177-9b" s177_9b (s!"Minder schwerer Fall der Absätze 4 und 5: {range6to120.text}") (h.a9b_177 s177_9b),
   b "stgb-177-9c" s177_9c (s!"Minder schwerer Fall der Absätze 7 und 8: {range12to120.text}") (h.a9c_177 s177_9c),
   b "stgb-178" s178 (s!"Todesfolge: lebenslange Freiheitsstrafe oder {rangeFrom10y.text}") (h.a_178 s178),
   b "stgb-180-1h" s180_1h ("Sexuelle Handlungen einer Person unter sechzehn Jahren mit einem Dritten") (h.head_180 s180_1h),
   b "stgb-180-1n1" s180_1n1 ("Vorschubleisten durch Vermittlung") (h.a1n1_180 s180_1n1),
   b "stgb-180-1n2" s180_1n2 ("Vorschubleisten durch Gewähren oder Verschaffen von Gelegenheit, außer beim Sorgeberechtigten") (h.a1n2_180 s180_1n2),
   b "stgb-180-1t" s180_1t (s!"Förderung sexueller Handlungen Minderjähriger: {rangeUpTo3Years.text}") (h.a1_180 s180_1t),
   b "stgb-180-1s2" s180_1s2 ("Ausnahme für den Sorgeberechtigten, sofern er die Erziehungspflicht nicht gröblich verletzt") (h.exempt_180 s180_1s2),
   b "stgb-180-2" s180_2 (s!"Bestimmen oder Vermitteln entgeltlicher Handlungen einer Person unter achtzehn Jahren: {rangeUpTo5Years.text}") (h.a2_180 s180_2),
   b "stgb-180-3" s180_3 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory rangeUpTo5Years).text}") (h.a3_180 s180_3),
   b "stgb-180a-1" s180a_1 (s!"Ausbeutung von Prostituierten im Betrieb: {rangeUpTo3Years.text}") (h.a1_180a s180a_1),
   b "stgb-180a-2" s180a_2 (s!"Gewähren von Wohnung, Unterkunft oder Aufenthalt oder Ausbeuten, ebenso bestraft: {rangeUpTo3Years.text}") (h.a2_180a s180a_2),
   b "stgb-180a-2n1" s180a_2n1 ("Gewähren von Wohnung, Unterkunft oder Aufenthalt an eine Person unter achtzehn Jahren") (h.a2n1_180a s180a_2n1),
   b "stgb-180a-2n2" s180a_2n2 ("Anhalten zur Prostitution oder Ausbeuten einer Person, der Wohnung gewährt wird") (h.a2n2_180a s180a_2n2),
   b "stgb-181a-1" s181a_1 (s!"Zuhälterei: {range6to60.text}") (h.a1_181a s181a_1),
   b "stgb-181a-1n1" s181a_1n1 ("Ausbeuten einer Person, die der Prostitution nachgeht") (h.a1n1_181a s181a_1n1),
   b "stgb-181a-1n2" s181a_1n2 ("Überwachen, Bestimmen der Umstände oder Abhalten vom Ausstieg aus Gewinnstreben") (h.a1n2_181a s181a_1n2),
   b "stgb-181a-1t" s181a_1t ("Beziehungen, die über den Einzelfall hinausgehen") (h.rel_181a s181a_1t),
   b "stgb-181a-2" s181a_2 (s!"Beeinträchtigen der Unabhängigkeit durch gewerbsmäßiges Vermitteln: {rangeUpTo3Years.text}") (h.a2_181a s181a_2),
   b "stgb-181a-3" s181a_3 (s!"Handlungen gegenüber dem Ehegatten oder Lebenspartner ebenso bestraft: {range6to60.text} (Absatz 1), {rangeUpTo3Years.text} (Absatz 2)") (h.a3_181a s181a_3),
   b "stgb-181b" s181b ("Kann-Vorschrift: Das Gericht kann Führungsaufsicht anordnen") (h.a_181b s181b),
   b "stgb-182-1h" s182_1h ("Missbrauch einer Person unter achtzehn Jahren unter Ausnutzung einer Zwangslage") (h.h1_182 s182_1h),
   b "stgb-182-1n1" s182_1n1 ("Sexuelle Handlungen an der Person oder durch sie") (h.a1n1_182 s182_1n1),
   b "stgb-182-1n2" s182_1n2 ("Bestimmen der Person zu Handlungen mit einem Dritten") (h.a1n2_182 s182_1n2),
   b "stgb-182-1t" s182_1t (s!"Sexueller Missbrauch von Jugendlichen in einer Zwangslage: {rangeUpTo5Years.text}") (h.a1_182 s182_1t),
   b "stgb-182-2" s182_2 (s!"Entgeltlicher Missbrauch einer Person unter achtzehn Jahren, ebenso bestraft: {rangeUpTo5Years.text}") (h.a2_182 s182_2),
   b "stgb-182-3h" s182_3h ("Person über einundzwanzig Jahre missbraucht eine Person unter sechzehn Jahren") (h.h3_182 s182_3h),
   b "stgb-182-3n1" s182_3n1 ("Sexuelle Handlungen an der Person oder durch sie") (h.a3n1_182 s182_3n1),
   b "stgb-182-3n2" s182_3n2 ("Bestimmen der Person zu Handlungen mit einem Dritten") (h.a3n2_182 s182_3n2),
   b "stgb-182-3t" s182_3t (s!"Missbrauch einer Person unter sechzehn Jahren durch eine Person über einundzwanzig Jahre: {rangeUpTo3Years.text}") (h.a3_182 s182_3t),
   b "stgb-182-4" s182_4 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory rangeUpTo5Years).text} (Absätze 1 und 2), {(Mitigation.mandatory rangeUpTo3Years).text} (Absatz 3)") (h.a4_182 s182_4),
   b "stgb-182-5" s182_5 ("Verfolgbar nur auf Strafantrag oder bei besonderem öffentlichen Interesse") (h.a5_182 s182_5),
   b "stgb-182-6" s182_6 ("Kann-Vorschrift: Das Gericht kann von Strafe absehen") (h.a6_182 s182_6),
   b "stgb-183-1" s183_1 (s!"Exhibitionistische Handlungen: {rangeUpTo1Year.text}") (h.a1_183 s183_1),
   b "stgb-183-2" s183_2 ("Verfolgbar nur auf Strafantrag oder bei besonderem öffentlichen Interesse") (h.a2_183 s183_2),
   b "stgb-183-3" s183_3 ("Kann-Vorschrift: Aussetzung der Vollstreckung zur Bewährung trotz längerer Heilbehandlung") (h.a3_183 s183_3),
   b "stgb-183-4" s183_4 ("Absatz 3 gilt auch bei Bestrafung nach einer anderen Vorschrift") (h.a4_183 s183_4),
   b "stgb-183-4n1" s183_4n1 ("Bestrafung nach einer anderen Vorschrift mit Höchstmaß von einem Jahr") (h.a4n1_183 s183_4n1),
   b "stgb-183-4n2" s183_4n2 ("Bestrafung nach § 174 Abs. 3 Nr. 1 oder § 176a Abs. 1 Nr. 1") (h.a4n2_183 s183_4n2),
   b "stgb-183a" s183a (s!"Erregung öffentlichen Ärgernisses: {rangeUpTo1Year.text}") (h.a_183a s183a),
   b "stgb-184-1h" s184_1h ("Pornographischer Inhalt im Sinne des § 11 Abs. 3") (h.h_184 s184_1h),
   b "stgb-184-1n1" s184_1n1 ("Anbieten, Überlassen oder Zugänglichmachen gegenüber einer Person unter achtzehn Jahren") (h.a1n1_184 s184_1n1),
   b "stgb-184-1n2" s184_1n2 ("Zugänglichmachen an einem Ort, der Minderjährigen zugänglich ist") (h.a1n2_184 s184_1n2),
   b "stgb-184-1n3" s184_1n3 ("Anbieten oder Überlassen im Einzelhandel außerhalb von Geschäftsräumen, im Versandhandel oder in Leihbüchereien") (h.a1n3_184 s184_1n3),
   b "stgb-184-1n3a" s184_1n3a ("Gewerbliche Vermietung außerhalb von für Minderjährige gesperrten Ladengeschäften") (h.a1n3a_184 s184_1n3a),
   b "stgb-184-1n4" s184_1n4 ("Einführen im Wege des Versandhandels") (h.a1n4_184 s184_1n4),
   b "stgb-184-1n5" s184_1n5 ("Öffentliches Anbieten oder Bewerben") (h.a1n5_184 s184_1n5),
   b "stgb-184-1n6" s184_1n6 ("Zusenden ohne Aufforderung") (h.a1n6_184 s184_1n6),
   b "stgb-184-1n7" s184_1n7 ("Zeigen in einer entgeltlichen öffentlichen Filmvorführung") (h.a1n7_184 s184_1n7),
   b "stgb-184-1n8" s184_1n8 ("Vorbereitungshandlung für eine Verwendung nach den Nummern 1 bis 7") (h.a1n8_184 s184_1n8),
   b "stgb-184-1n9" s184_1n9 ("Ausführen zur Verbreitung im Ausland unter Verstoß gegen dortige Strafvorschriften") (h.a1n9_184 s184_1n9),
   b "stgb-184-1t" s184_1t (s!"Verbreitung pornographischer Inhalte: {rangeUpTo1Year.text}") (h.a1_184 s184_1t),
   b "stgb-184-2s1" s184_2s1 ("Ausnahme für den Sorgeberechtigten, sofern er die Erziehungspflicht nicht gröblich verletzt") (h.exemptC_184 s184_2s1),
   b "stgb-184-2s2" s184_2s2 ("Ausnahme für den Geschäftsverkehr mit gewerblichen Entleihern") (h.exemptB_184 s184_2s2)]

namespace Examples

/-- Alle Tatsachen festgestellt, alle Altersgrenzen eingehalten, die Tat vollendet, keine Ausnahme einschlägig. -/
def full : Act := {
  actor := "Täter A", intent := .yes, sexualAct := .yes, performs := .yes, inducesThird := .yes, victimAge := some 15,
  actorAge := some 30, resolve := .yes, immediate := .yes, completed := .yes, complaint := .yes, publicInterest := .yes,
  lowWrong := .yes, againstWill := .yes, exploitsIncapacity := .yes, exploitsImpairment := .yes, assured := .no,
  exploitsSurprise := .yes, exploitsThreatSituation := .yes, coercedByThreat := .yes, illnessBased := .yes, usesViolence := .yes,
  threatensLife := .yes, exploitsHelplessness := .yes, especiallySevere := .yes, degradingActs := .yes, jointly := .yes,
  indicationRebutted := .no, carriesWeapon := .yes, carriesMeans := .yes, dangersHealth := .yes, usesWeapon := .yes,
  severeMistreatment := .yes, dangerOfDeath := .yes, lessSevere := .yes, deathCaused := .yes, deathReckless := .yes,
  actsWithThird := .yes, byMediation := .yes, byOpportunity := .yes, custodianActs := .no, dutyBreached := .no,
  inducesPaidActs := .yes, mediatesPaidActs := .yes, commercial := .yes, runsEstablishment := .yes, keptDependent := .yes,
  housesMinor := .yes, housesProstitute := .yes, urgesProstitution := .yes, exploitsHoused := .yes, exploitsProstitute := .yes,
  profitMotive := .yes, monitors := .yes, determinesCircumstances := .yes, preventsExit := .yes, relationBeyondCase := .yes,
  impairsIndependence := .yes, commercialBrokering := .yes, towardsSpouse := .yes, convictedListed := .yes,
  exploitsPredicament := .yes, paid := .yes, exploitsLackOfSelfDetermination := .yes, actorIsMan := .yes, exhibitionistic := .yes,
  harasses := .yes, prisonSentence := .yes, treatmentExpected := .yes, punishedOther := .yes, otherMaxMonths := some 12,
  punishedSpecial := .yes, publicly := .yes, annoyance := .yes, annoyanceKnowing := .yes, coveredBy183 := .no, pornContent := .yes,
  offersContent := .yes, atMinorPlace := .yes, retailOutside := .yes, rental := .yes, rentalInClosedShop := .no,
  rentalToCommercial := .no, importsMailOrder := .yes, advertises := .yes, unsolicited := .yes, paidFilmShow := .yes,
  preparesUse := .yes, exportsAbroad := .yes }

def noG : Act := { full with
    exploitsIncapacity := .no, exploitsImpairment := .no, exploitsSurprise := .no,
    exploitsThreatSituation := .no, coercedByThreat := .no }
/-- Weder erkennbarer Wille noch eine der fünf Lagen des Absatzes 2: kein Grunddelikt. -/
def noW : Act := { noG with againstWill := .no }
/-- Keine der zehn Begehungsformen des § 184 Abs. 1 liegt vor. -/
def noForms : Act := { full with
    offersContent := .no, atMinorPlace := .no, retailOutside := .no, rental := .no,
    importsMailOrder := .no, advertises := .no, unsolicited := .no, paidFilmShow := .no, preparesUse := .no, exportsAbroad := .no }

theorem sexual_assault_needs_the_will_the_grounds_the_act_and_intent :
    (full.a1_177 s177_1).established ∧
    (({ full with againstWill := .no } : Act).a1_177 s177_1).established == false ∧
    (({ full with againstWill := .unknown } : Act).a1_177 s177_1).established == false ∧
    (({ full with againstWill := .disputed } : Act).a1_177 s177_1).established == false ∧
    (({ full with intent := .unknown } : Act).a1_177 s177_1).established == false ∧
    (({ full with performs := .no, inducesThird := .no } : Act).a1_177 s177_1).established == false ∧
    (({ full with performs := .no } : Act).a1_177 s177_1).established ∧
    (({ full with sexualAct := .no, inducesThird := .no } : Act).a1_177 s177_1).established == false ∧
    (full.a2_177 s177_2).established ∧
    (noW.a2_177 s177_2).established == false ∧
    (({ noG with coercedByThreat := .yes } : Act).a2_177 s177_2).established ∧
    (({ noG with performs := .no, inducesThird := .no } : Act).a2_177 s177_2).established == false ∧
    (full.a2n1_177 s177_2n1).established ∧
    (({ full with exploitsIncapacity := .no } : Act).a2n1_177 s177_2n1).established == false ∧
    (full.a2n3_177 s177_2n3).established ∧
    (({ full with exploitsSurprise := .no } : Act).a2n3_177 s177_2n3).established == false ∧
    (full.a2n4_177 s177_2n4).established ∧
    (({ full with exploitsThreatSituation := .no } : Act).a2n4_177 s177_2n4).established == false ∧
    (full.a2n5_177 s177_2n5).established ∧
    (({ full with coercedByThreat := .no } : Act).a2n5_177 s177_2n5).established == false ∧
    (full.a2n2_177 s177_2n2).established ∧
    (({ full with assured := .yes } : Act).a2n2_177 s177_2n2).established == false ∧
    (({ full with assured := .unknown } : Act).a2n2_177 s177_2n2).established == false ∧
    (({ full with exploitsImpairment := .no } : Act).a2n2_177 s177_2n2).established == false ∧
    (({ full with completed := .no } : Act).a3_177 s177_3).established ∧
    (full.a3_177 s177_3).established == false ∧
    (({ full with completed := .no, immediate := .no } : Act).a3_177 s177_3).established == false ∧
    (({ full with completed := .no, resolve := .unknown } : Act).a3_177 s177_3).established == false ∧
    (({ noW with completed := .no } : Act).a3_177 s177_3).established == false := by
  decide +kernel

theorem qualifications_need_the_base_offence_the_means_and_a_reckless_death :
    (full.a4_177 s177_4).established ∧
    (({ full with illnessBased := .no } : Act).a4_177 s177_4).established == false ∧
    (({ full with exploitsIncapacity := .no } : Act).a4_177 s177_4).established == false ∧
    (({ full with intent := .unknown } : Act).a4_177 s177_4).established == false ∧
    (full.a5_177 s177_5).established ∧
    (({ full with usesViolence := .no, threatensLife := .no, exploitsHelplessness := .no } : Act).a5_177 s177_5).established == false ∧
    (({ full with usesViolence := .no, threatensLife := .no } : Act).a5_177 s177_5).established ∧
    (({ noW with usesViolence := .yes } : Act).a5_177 s177_5).established == false ∧
    (full.a5n1_177 s177_5n1).established ∧
    (({ full with usesViolence := .no } : Act).a5n1_177 s177_5n1).established == false ∧
    (full.a5n2_177 s177_5n2).established ∧
    (({ full with threatensLife := .no } : Act).a5n2_177 s177_5n2).established == false ∧
    (full.a5n3_177 s177_5n3).established ∧
    (({ full with exploitsHelplessness := .no } : Act).a5n3_177 s177_5n3).established == false ∧
    (full.a6s1_177 s177_6s1).established ∧
    (({ full with especiallySevere := .no } : Act).a6s1_177 s177_6s1).established == false ∧
    (({ noW with especiallySevere := .yes } : Act).a6s1_177 s177_6s1).established == false ∧
    (full.a6s2_177 s177_6s2).established ∧
    (({ full with indicationRebutted := .yes } : Act).a6s2_177 s177_6s2).established == false ∧
    (({ full with indicationRebutted := .unknown } : Act).a6s2_177 s177_6s2).established == false ∧
    (({ full with jointly := .no } : Act).a6s2_177 s177_6s2).established ∧
    (({ full with jointly := .no, degradingActs := .no } : Act).a6s2_177 s177_6s2).established == false ∧
    (full.a6n1_177 s177_6n1).established ∧
    (({ full with degradingActs := .no } : Act).a6n1_177 s177_6n1).established == false ∧
    (full.a6n2_177 s177_6n2).established ∧
    (({ full with jointly := .no } : Act).a6n2_177 s177_6n2).established == false ∧
    (full.a7_177 s177_7).established ∧
    (({ full with carriesWeapon := .no, carriesMeans := .no, dangersHealth := .no } : Act).a7_177 s177_7).established == false ∧
    (({ full with carriesWeapon := .no, carriesMeans := .no } : Act).a7_177 s177_7).established ∧
    (full.a7n1_177 s177_7n1).established ∧
    (({ full with carriesWeapon := .no } : Act).a7n1_177 s177_7n1).established == false ∧
    (full.a7n2_177 s177_7n2).established ∧
    (({ full with carriesMeans := .no } : Act).a7n2_177 s177_7n2).established == false ∧
    (full.a7n3_177 s177_7n3).established ∧
    (({ full with dangersHealth := .no } : Act).a7n3_177 s177_7n3).established == false ∧
    (full.a8_177 s177_8).established ∧
    (({ full with usesWeapon := .no } : Act).a8_177 s177_8).established ∧
    (({ full with usesWeapon := .no, severeMistreatment := .no } : Act).a8_177 s177_8).established ∧
    (({ full with usesWeapon := .no, severeMistreatment := .no, dangerOfDeath := .no } : Act).a8_177 s177_8).established == false ∧
    (full.a8n1_177 s177_8n1).established ∧
    (({ full with usesWeapon := .no } : Act).a8n1_177 s177_8n1).established == false ∧
    (({ full with severeMistreatment := .no } : Act).a8n2_177 s177_8n2).established ∧
    (({ full with severeMistreatment := .no, dangerOfDeath := .no } : Act).a8n2_177 s177_8n2).established == false ∧
    (({ full with severeMistreatment := .no } : Act).a8n2a_177 s177_8n2a).established == false ∧
    (full.a8n2a_177 s177_8n2a).established ∧
    (({ full with dangerOfDeath := .unknown } : Act).a8n2b_177 s177_8n2b).established == false ∧
    (full.a8n2b_177 s177_8n2b).established ∧
    (full.a9a_177 s177_9a).established ∧
    (({ full with lessSevere := .no } : Act).a9a_177 s177_9a).established == false ∧
    (({ noW with lessSevere := .yes } : Act).a9a_177 s177_9a).established == false ∧
    (full.a9b_177 s177_9b).established ∧
    (({ full with illnessBased := .no, usesViolence := .no, threatensLife := .no, exploitsHelplessness := .no } : Act).a9b_177 s177_9b).established == false ∧
    (({ full with illnessBased := .no } : Act).a9b_177 s177_9b).established ∧
    (full.a9c_177 s177_9c).established ∧
    (({ full with lessSevere := .unknown } : Act).a9c_177 s177_9c).established == false ∧
    (({ full with carriesWeapon := .no, carriesMeans := .no, dangersHealth := .no, usesWeapon := .no, severeMistreatment := .no, dangerOfDeath := .no } : Act).a9c_177 s177_9c).established == false ∧
    (full.a_178 s178).established ∧
    (({ full with deathReckless := .no } : Act).a_178 s178).established == false ∧
    (({ full with deathCaused := .unknown } : Act).a_178 s178).established == false ∧
    (noW.a_178 s178).established == false := by
  decide +kernel

theorem promotion_exploitation_and_pimping_need_their_own_elements :
    (full.head_180 s180_1h).established ∧
    (({ full with victimAge := some 16 } : Act).head_180 s180_1h).established == false ∧
    (({ full with actsWithThird := .no } : Act).head_180 s180_1h).established == false ∧
    (full.a1n1_180 s180_1n1).established ∧
    (({ full with byMediation := .no } : Act).a1n1_180 s180_1n1).established == false ∧
    (full.a1n2_180 s180_1n2).established ∧
    (({ full with custodianActs := .yes } : Act).a1n2_180 s180_1n2).established == false ∧
    (({ full with custodianActs := .yes, dutyBreached := .yes } : Act).a1n2_180 s180_1n2).established ∧
    (({ full with custodianActs := .unknown } : Act).a1n2_180 s180_1n2).established == false ∧
    (({ full with byOpportunity := .no } : Act).a1n2_180 s180_1n2).established == false ∧
    (full.exempt_180 s180_1s2).established == false ∧
    (({ full with custodianActs := .yes } : Act).exempt_180 s180_1s2).established ∧
    (({ full with custodianActs := .yes, dutyBreached := .yes } : Act).exempt_180 s180_1s2).established == false ∧
    (full.a1_180 s180_1t).established ∧
    (({ full with victimAge := some 16 } : Act).a1_180 s180_1t).established == false ∧
    (({ full with byMediation := .no, byOpportunity := .no } : Act).a1_180 s180_1t).established == false ∧
    (({ full with byMediation := .no, custodianActs := .yes } : Act).a1_180 s180_1t).established == false ∧
    (({ full with custodianActs := .yes } : Act).a1_180 s180_1t).established ∧
    (({ full with intent := .unknown } : Act).a1_180 s180_1t).established == false ∧
    (full.a2_180 s180_2).established ∧
    (({ full with victimAge := some 18 } : Act).a2_180 s180_2).established == false ∧
    (({ full with inducesPaidActs := .no } : Act).a2_180 s180_2).established ∧
    (({ full with inducesPaidActs := .no, mediatesPaidActs := .no } : Act).a2_180 s180_2).established == false ∧
    (({ full with victimAge := none } : Act).a2_180 s180_2).established == false ∧
    (full.a3_180 s180_3).established == false ∧
    (({ full with completed := .no } : Act).a3_180 s180_3).established ∧
    (({ full with completed := .no, immediate := .no } : Act).a3_180 s180_3).established == false ∧
    (({ full with completed := .no, victimAge := some 18 } : Act).a3_180 s180_3).established == false ∧
    (full.a1_180a s180a_1).established ∧
    (({ full with commercial := .no } : Act).a1_180a s180a_1).established == false ∧
    (({ full with keptDependent := .unknown } : Act).a1_180a s180a_1).established == false ∧
    (({ full with runsEstablishment := .no } : Act).a1_180a s180a_1).established == false ∧
    (full.a2_180a s180a_2).established ∧
    (({ full with housesMinor := .no } : Act).a2_180a s180a_2).established ∧
    (({ full with victimAge := some 18 } : Act).a2_180a s180a_2).established ∧
    (({ full with victimAge := some 18, housesProstitute := .no } : Act).a2_180a s180a_2).established == false ∧
    (full.a2n1_180a s180a_2n1).established ∧
    (({ full with victimAge := some 18 } : Act).a2n1_180a s180a_2n1).established == false ∧
    (({ full with housesMinor := .no } : Act).a2n1_180a s180a_2n1).established == false ∧
    (({ full with urgesProstitution := .no } : Act).a2n2_180a s180a_2n2).established ∧
    (({ full with urgesProstitution := .no, exploitsHoused := .no } : Act).a2n2_180a s180a_2n2).established == false ∧
    (full.a1n1_181a s181a_1n1).established ∧
    (({ full with exploitsProstitute := .no } : Act).a1n1_181a s181a_1n1).established == false ∧
    (full.a1n2_181a s181a_1n2).established ∧
    (({ full with profitMotive := .no } : Act).a1n2_181a s181a_1n2).established == false ∧
    (({ full with monitors := .no, determinesCircumstances := .no, preventsExit := .no } : Act).a1n2_181a s181a_1n2).established == false ∧
    (({ full with monitors := .no } : Act).a1n2_181a s181a_1n2).established ∧
    (full.rel_181a s181a_1t).established ∧
    (({ full with relationBeyondCase := .no } : Act).rel_181a s181a_1t).established == false ∧
    (full.a1_181a s181a_1).established ∧
    (({ full with relationBeyondCase := .no } : Act).a1_181a s181a_1).established == false ∧
    (({ full with exploitsProstitute := .no } : Act).a1_181a s181a_1).established ∧
    (({ full with exploitsProstitute := .no, profitMotive := .no } : Act).a1_181a s181a_1).established == false ∧
    (full.a2_181a s181a_2).established ∧
    (({ full with commercialBrokering := .no } : Act).a2_181a s181a_2).established == false ∧
    (({ full with impairsIndependence := .unknown } : Act).a2_181a s181a_2).established == false ∧
    (full.a3_181a s181a_3).established ∧
    (({ full with towardsSpouse := .no } : Act).a3_181a s181a_3).established == false ∧
    (({ full with exploitsProstitute := .no, profitMotive := .no, impairsIndependence := .no } : Act).a3_181a s181a_3).established == false ∧
    (({ full with exploitsProstitute := .no, profitMotive := .no } : Act).a3_181a s181a_3).established ∧
    (full.a_181b s181b).established ∧
    (({ full with convictedListed := .no } : Act).a_181b s181b).established == false ∧
    (({ full with convictedListed := .unknown } : Act).a_181b s181b).established == false := by
  decide +kernel

theorem abuse_of_youths_and_exhibitionism_need_ages_requests_and_the_public_nature :
    (full.h1_182 s182_1h).established ∧
    (({ full with victimAge := some 18 } : Act).h1_182 s182_1h).established == false ∧
    (({ full with exploitsPredicament := .no } : Act).h1_182 s182_1h).established == false ∧
    (full.a1n1_182 s182_1n1).established ∧
    (({ full with sexualAct := .no } : Act).a1n1_182 s182_1n1).established == false ∧
    (full.a1n2_182 s182_1n2).established ∧
    (({ full with inducesThird := .no } : Act).a1n2_182 s182_1n2).established == false ∧
    (full.a1_182 s182_1t).established ∧
    (({ full with exploitsPredicament := .no } : Act).a1_182 s182_1t).established == false ∧
    (({ full with performs := .no } : Act).a1_182 s182_1t).established ∧
    (({ full with performs := .no, inducesThird := .no } : Act).a1_182 s182_1t).established == false ∧
    (({ full with victimAge := some 18 } : Act).a1_182 s182_1t).established == false ∧
    (({ full with intent := .unknown } : Act).a1_182 s182_1t).established == false ∧
    (full.a2_182 s182_2).established ∧
    (({ full with actorAge := some 17 } : Act).a2_182 s182_2).established == false ∧
    (({ full with actorAge := none } : Act).a2_182 s182_2).established == false ∧
    (({ full with actorAge := some 18 } : Act).a2_182 s182_2).established ∧
    (({ full with paid := .no } : Act).a2_182 s182_2).established == false ∧
    (({ full with victimAge := some 18 } : Act).a2_182 s182_2).established == false ∧
    (({ full with performs := .no } : Act).a2_182 s182_2).established == false ∧
    (full.h3_182 s182_3h).established ∧
    (({ full with actorAge := some 20 } : Act).h3_182 s182_3h).established == false ∧
    (({ full with actorAge := some 21 } : Act).h3_182 s182_3h).established ∧
    (({ full with victimAge := some 16 } : Act).h3_182 s182_3h).established == false ∧
    (full.a3n1_182 s182_3n1).established ∧
    (({ full with performs := .no } : Act).a3n1_182 s182_3n1).established == false ∧
    (full.a3n2_182 s182_3n2).established ∧
    (({ full with inducesThird := .no } : Act).a3n2_182 s182_3n2).established == false ∧
    (full.a3_182 s182_3t).established ∧
    (({ full with exploitsLackOfSelfDetermination := .no } : Act).a3_182 s182_3t).established == false ∧
    (({ full with actorAge := some 20 } : Act).a3_182 s182_3t).established == false ∧
    (({ full with victimAge := some 16 } : Act).a3_182 s182_3t).established == false ∧
    (({ full with performs := .no, inducesThird := .no } : Act).a3_182 s182_3t).established == false ∧
    (({ full with performs := .no } : Act).a3_182 s182_3t).established ∧
    (({ full with completed := .no } : Act).a4_182 s182_4).established ∧
    (full.a4_182 s182_4).established == false ∧
    (({ full with completed := .no, immediate := .no } : Act).a4_182 s182_4).established == false ∧
    (({ full with completed := .no, exploitsPredicament := .no, paid := .no, exploitsLackOfSelfDetermination := .no } : Act).a4_182 s182_4).established == false ∧
    (full.a5_182 s182_5).established ∧
    (({ full with complaint := .no } : Act).a5_182 s182_5).established ∧
    (({ full with publicInterest := .no } : Act).a5_182 s182_5).established ∧
    (({ full with complaint := .no, publicInterest := .no } : Act).a5_182 s182_5).established == false ∧
    (({ full with actorAge := some 20 } : Act).a5_182 s182_5).established == false ∧
    (full.a6_182 s182_6).established ∧
    (({ full with lowWrong := .no } : Act).a6_182 s182_6).established == false ∧
    (({ full with lowWrong := .unknown } : Act).a6_182 s182_6).established == false ∧
    (({ full with exploitsPredicament := .no, paid := .no, exploitsLackOfSelfDetermination := .no } : Act).a6_182 s182_6).established == false := by
  decide +kernel

theorem exhibitionism_and_public_annoyance_need_the_man_the_request_and_the_exceptions :
    (full.core_183 s183_1).established ∧
    (({ full with actorIsMan := .no } : Act).core_183 s183_1).established == false ∧
    (({ full with harasses := .no } : Act).core_183 s183_1).established == false ∧
    (full.a1_183 s183_1).established ∧
    (({ full with intent := .unknown } : Act).a1_183 s183_1).established == false ∧
    (({ full with exhibitionistic := .no } : Act).a1_183 s183_1).established == false ∧
    (full.a2_183 s183_2).established ∧
    (({ full with complaint := .no } : Act).a2_183 s183_2).established ∧
    (({ full with complaint := .no, publicInterest := .no } : Act).a2_183 s183_2).established == false ∧
    (full.a3_183 s183_3).established ∧
    (({ full with prisonSentence := .no } : Act).a3_183 s183_3).established == false ∧
    (({ full with treatmentExpected := .unknown } : Act).a3_183 s183_3).established == false ∧
    (full.a4n1_183 s183_4n1).established ∧
    (({ full with otherMaxMonths := some 13 } : Act).a4n1_183 s183_4n1).established == false ∧
    (({ full with otherMaxMonths := none } : Act).a4n1_183 s183_4n1).established == false ∧
    (({ full with punishedOther := .no } : Act).a4n1_183 s183_4n1).established == false ∧
    (full.a4n2_183 s183_4n2).established ∧
    (({ full with punishedSpecial := .no } : Act).a4n2_183 s183_4n2).established == false ∧
    (full.a4_183 s183_4).established ∧
    (({ full with punishedOther := .no, punishedSpecial := .no } : Act).a4_183 s183_4).established == false ∧
    (({ full with punishedOther := .no } : Act).a4_183 s183_4).established ∧
    (({ full with treatmentExpected := .no } : Act).a4_183 s183_4).established == false ∧
    (({ full with exhibitionistic := .no } : Act).a4_183 s183_4).established == false ∧
    (({ full with actorIsMan := .no } : Act).a4_183 s183_4).established ∧
    (full.a_183a s183a).established ∧
    (({ full with publicly := .no } : Act).a_183a s183a).established == false ∧
    (({ full with annoyanceKnowing := .no } : Act).a_183a s183a).established == false ∧
    (({ full with coveredBy183 := .yes } : Act).a_183a s183a).established == false ∧
    (({ full with coveredBy183 := .unknown } : Act).a_183a s183a).established == false ∧
    (({ full with annoyance := .no } : Act).a_183a s183a).established == false ∧
    (({ full with sexualAct := .no } : Act).a_183a s183a).established == false := by
  decide +kernel

theorem distribution_of_pornographic_content_needs_the_content_and_one_form_of_supply :
    (full.h_184 s184_1h).established ∧
    (({ full with pornContent := .no } : Act).h_184 s184_1h).established == false ∧
    (full.a1n1_184 s184_1n1).established ∧
    (({ full with victimAge := some 18 } : Act).a1n1_184 s184_1n1).established == false ∧
    (({ full with victimAge := none } : Act).a1n1_184 s184_1n1).established == false ∧
    (({ full with custodianActs := .yes } : Act).a1n1_184 s184_1n1).established == false ∧
    (({ full with custodianActs := .yes, dutyBreached := .yes } : Act).a1n1_184 s184_1n1).established ∧
    (({ full with offersContent := .no } : Act).a1n1_184 s184_1n1).established == false ∧
    (full.a1n2_184 s184_1n2).established ∧
    (({ full with custodianActs := .yes } : Act).a1n2_184 s184_1n2).established == false ∧
    (({ full with custodianActs := .unknown } : Act).a1n2_184 s184_1n2).established == false ∧
    (({ full with atMinorPlace := .no } : Act).a1n2_184 s184_1n2).established == false ∧
    (full.a1n3_184 s184_1n3).established ∧
    (({ full with retailOutside := .no } : Act).a1n3_184 s184_1n3).established == false ∧
    (full.a1n3a_184 s184_1n3a).established ∧
    (({ full with rentalInClosedShop := .yes } : Act).a1n3a_184 s184_1n3a).established == false ∧
    (({ full with rentalInClosedShop := .unknown } : Act).a1n3a_184 s184_1n3a).established == false ∧
    (({ full with rentalToCommercial := .yes } : Act).a1n3a_184 s184_1n3a).established == false ∧
    (({ full with rental := .no } : Act).a1n3a_184 s184_1n3a).established == false ∧
    (full.a1n4_184 s184_1n4).established ∧
    (({ full with importsMailOrder := .no } : Act).a1n4_184 s184_1n4).established == false ∧
    (full.a1n5_184 s184_1n5).established ∧
    (({ full with advertises := .no } : Act).a1n5_184 s184_1n5).established == false ∧
    (full.a1n6_184 s184_1n6).established ∧
    (({ full with unsolicited := .no } : Act).a1n6_184 s184_1n6).established == false ∧
    (full.a1n7_184 s184_1n7).established ∧
    (({ full with paidFilmShow := .no } : Act).a1n7_184 s184_1n7).established == false ∧
    (full.a1n8_184 s184_1n8).established ∧
    (({ full with preparesUse := .no } : Act).a1n8_184 s184_1n8).established == false ∧
    (full.a1n9_184 s184_1n9).established ∧
    (({ full with exportsAbroad := .no } : Act).a1n9_184 s184_1n9).established == false ∧
    (full.a1_184 s184_1t).established ∧
    (({ full with pornContent := .no } : Act).a1_184 s184_1t).established == false ∧
    (({ full with intent := .unknown } : Act).a1_184 s184_1t).established == false ∧
    (noForms.a1_184 s184_1t).established == false ∧
    (({ noForms with unsolicited := .yes } : Act).a1_184 s184_1t).established ∧
    (({ noForms with offersContent := .yes, custodianActs := .yes } : Act).a1_184 s184_1t).established == false ∧
    (full.exemptC_184 s184_2s1).established == false ∧
    (({ full with custodianActs := .yes } : Act).exemptC_184 s184_2s1).established ∧
    (({ full with custodianActs := .yes, dutyBreached := .yes } : Act).exemptC_184 s184_2s1).established == false ∧
    (full.exemptB_184 s184_2s2).established == false ∧
    (({ full with rentalToCommercial := .yes } : Act).exemptB_184 s184_2s2).established := by
  decide +kernel


private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Alter, Willensbildung, Mittel, Umstände der Tat, Anträge und Folgen sind festgestellt; Tatbestandsmerkmale werden nur aus den festgestellten Tatsachen geprüft."]⟩
def cases : List PackageCase := [
  demo "177-all-facts" "Alle Merkmale der Vorschriften sind festgestellt." full,
  demo "177-against-will" "Die Person lässt einen entgegenstehenden Willen erkennen; der Täter handelt dennoch." noG,
  demo "177-no-recognisable-will" "Ein entgegenstehender Wille ist nicht erkennbar und keine der fünf Lagen liegt vor." noW,
  demo "177-unknown-will" "Ob der entgegenstehende Wille erkennbar war, ist nicht festgestellt." ({ noW with againstWill := .unknown } : Act),
  demo "177-incapable" "Die Person kann keinen entgegenstehenden Willen bilden; der Täter nutzt das aus." ({ noW with exploitsIncapacity := .yes } : Act),
  demo "177-incapable-illness" "Die Unfähigkeit zur Willensbildung beruht auf einer Krankheit." ({ noW with exploitsIncapacity := .yes, illnessBased := .yes } : Act),
  demo "177-incapable-other-cause" "Die Unfähigkeit zur Willensbildung beruht nicht auf einer Krankheit oder Behinderung." ({ noW with exploitsIncapacity := .yes, illnessBased := .no } : Act),
  demo "177-impaired" "Die Person ist in der Willensbildung erheblich eingeschränkt; der Täter nutzt das aus." ({ noW with exploitsImpairment := .yes } : Act),
  demo "177-impaired-consent-secured" "Die Person ist eingeschränkt, doch der Täter hat sich der Zustimmung versichert." ({ noW with exploitsImpairment := .yes, assured := .yes } : Act),
  demo "177-surprise" "Der Täter nutzt ein Überraschungsmoment aus." ({ noW with exploitsSurprise := .yes } : Act),
  demo "177-threat-situation" "Dem Opfer droht bei Widerstand ein empfindliches Übel; der Täter nutzt die Lage aus." ({ noW with exploitsThreatSituation := .yes } : Act),
  demo "177-coercion" "Der Täter nötigt die Person durch Drohung mit einem empfindlichen Übel." ({ noW with coercedByThreat := .yes } : Act),
  demo "177-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "177-attempt-not-immediate" "Der Täter fasst einen Plan, setzt aber noch nicht unmittelbar an." ({ full with completed := .no, immediate := .no } : Act),
  demo "177-attempt-no-offence" "Der Täter setzt an, doch weder Wille noch eine der Lagen liegen vor." ({ noW with completed := .no } : Act),
  demo "177-violence" "Der Täter wendet Gewalt gegenüber dem Opfer an; keine andere Alternative des Absatzes 5 liegt vor." ({ noG with threatensLife := .no, exploitsHelplessness := .no } : Act),
  demo "177-helpless-only" "Das Opfer ist dem Täter schutzlos ausgeliefert; weder Gewalt noch Drohung liegen vor." ({ noG with usesViolence := .no, threatensLife := .no } : Act),
  demo "177-no-means" "Weder Gewalt noch Drohung noch eine schutzlose Lage liegen vor." ({ noG with usesViolence := .no, threatensLife := .no, exploitsHelplessness := .no } : Act),
  demo "177-especially-severe" "Das Gericht nimmt einen besonders schweren Fall an." full,
  demo "177-not-especially-severe" "Das Gericht nimmt keinen besonders schweren Fall an." ({ full with especiallySevere := .no } : Act),
  demo "177-rule-jointly" "Mehrere begehen die Tat gemeinschaftlich; erniedrigende Handlungen liegen nicht vor." ({ full with degradingActs := .no } : Act),
  demo "177-rule-rebutted" "Das Regelbeispiel liegt vor, die Indizwirkung ist aber entkräftet." ({ full with indicationRebutted := .yes } : Act),
  demo "177-rule-none" "Weder erniedrigende Handlungen noch gemeinschaftliche Begehung liegen vor." ({ full with degradingActs := .no, jointly := .no } : Act),
  demo "177-weapon-carried" "Der Täter führt eine Waffe bei sich; kein anderes Merkmal des Absatzes 7 liegt vor." ({ full with carriesMeans := .no, dangersHealth := .no, usesWeapon := .no, severeMistreatment := .no, dangerOfDeath := .no } : Act),
  demo "177-weapon-used" "Der Täter verwendet bei der Tat ein gefährliches Werkzeug." ({ full with severeMistreatment := .no, dangerOfDeath := .no } : Act),
  demo "177-danger-of-death" "Das Opfer gerät durch die Tat in Lebensgefahr; eine Waffe wird nicht verwendet." ({ full with usesWeapon := .no, severeMistreatment := .no } : Act),
  demo "177-no-aggravation" "Keines der Merkmale der Absätze 7 und 8 liegt vor." ({ full with carriesWeapon := .no, carriesMeans := .no, dangersHealth := .no, usesWeapon := .no, severeMistreatment := .no, dangerOfDeath := .no } : Act),
  demo "177-less-severe" "Ein minder schwerer Fall liegt vor." full,
  demo "177-not-less-severe" "Ein minder schwerer Fall liegt nicht vor." ({ full with lessSevere := .no } : Act),
  demo "178-death" "Das Opfer stirbt durch die Tat; der Täter handelt leichtfertig." full,
  demo "178-death-not-reckless" "Der Tod ist nicht wenigstens leichtfertig verursacht." ({ full with deathReckless := .no } : Act),
  demo "178-no-offence" "Eine Tat nach § 177 liegt nicht vor." noW,
  demo "180-promotion" "Der Täter fördert sexuelle Handlungen einer Person unter sechzehn Jahren durch Vermittlung und Gelegenheit." full,
  demo "180-custodian" "Die sorgeberechtigte Person gewährt die Gelegenheit; die Erziehungspflicht wird nicht verletzt." ({ full with custodianActs := .yes } : Act),
  demo "180-custodian-gross-breach" "Die sorgeberechtigte Person verletzt durch das Vorschubleisten ihre Erziehungspflicht gröblich." ({ full with custodianActs := .yes, dutyBreached := .yes } : Act),
  demo "180-age-sixteen" "Die Person ist sechzehn Jahre alt." ({ full with victimAge := some 16 } : Act),
  demo "180-paid-acts-under-eighteen" "Der Täter bestimmt eine Person unter achtzehn Jahren zu entgeltlichen Handlungen mit einem Dritten." ({ full with mediatesPaidActs := .no } : Act),
  demo "180-paid-acts-adult" "Die Person ist achtzehn Jahre alt." ({ full with victimAge := some 18 } : Act),
  demo "180-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "180-attempt-not-immediate" "Der Täter setzt noch nicht unmittelbar an." ({ full with completed := .no, immediate := .no } : Act),
  demo "180a-establishment" "Der Täter betreibt gewerbsmäßig einen Betrieb und hält die dort tätigen Personen in Abhängigkeit." full,
  demo "180a-not-commercial" "Der Betrieb wird nicht gewerbsmäßig geführt." ({ full with commercial := .no } : Act),
  demo "180a-housing-under-eighteen" "Der Täter gewährt einer Person unter achtzehn Jahren Wohnung zur Ausübung der Prostitution." ({ full with urgesProstitution := .no, exploitsHoused := .no } : Act),
  demo "180a-urging-adult" "Der Täter hält eine volljährige Person, der er Wohnung gewährt, zur Prostitution an." ({ full with victimAge := some 18, exploitsHoused := .no } : Act),
  demo "180a-no-urging" "Eine volljährige Person wird weder angehalten noch ausgebeutet." ({ full with victimAge := some 18, urgesProstitution := .no, exploitsHoused := .no } : Act),
  demo "181a-exploitation" "Der Täter beutet eine Person aus und unterhält darüber hinausgehende Beziehungen zu ihr." full,
  demo "181a-no-lasting-relationship" "Es besteht keine Beziehung, die über den Einzelfall hinausgeht." ({ full with relationBeyondCase := .no } : Act),
  demo "181a-brokering" "Der Täter fördert die Prostitutionsausübung gewerbsmäßig durch Vermittlung, ohne auszubeuten." ({ full with exploitsProstitute := .no, profitMotive := .no } : Act),
  demo "181a-no-element" "Weder Ausbeutung noch Überwachung noch Beeinträchtigung der Unabhängigkeit liegen vor." ({ full with exploitsProstitute := .no, profitMotive := .no, impairsIndependence := .no } : Act),
  demo "181a-not-spouse" "Die Handlung richtet sich nicht gegen den Ehegatten oder Lebenspartner." ({ full with towardsSpouse := .no } : Act),
  demo "181b-listed-offence" "Der Täter ist wegen einer in § 181b genannten Straftat verurteilt." full,
  demo "181b-not-listed" "Die Verurteilung betrifft keine in § 181b genannte Straftat." ({ full with convictedListed := .no } : Act),
  demo "182-predicament" "Der Täter nutzt die Zwangslage einer Person unter achtzehn Jahren aus." full,
  demo "182-adult-victim" "Die Person ist achtzehn Jahre alt." ({ full with victimAge := some 18 } : Act),
  demo "182-paid" "Eine volljährige Person handelt gegen Entgelt an einer Person unter achtzehn Jahren." ({ full with exploitsPredicament := .no, exploitsLackOfSelfDetermination := .no } : Act),
  demo "182-paid-actor-seventeen" "Der Täter ist siebzehn Jahre alt und handelt gegen Entgelt." ({ full with actorAge := some 17, exploitsPredicament := .no, exploitsLackOfSelfDetermination := .no } : Act),
  demo "182-over-twenty-one" "Eine Person über einundzwanzig Jahre nutzt die fehlende Fähigkeit einer Person unter sechzehn Jahren zur Selbstbestimmung aus." ({ full with exploitsPredicament := .no, paid := .no } : Act),
  demo "182-twenty" "Der Täter ist zwanzig Jahre alt." ({ full with actorAge := some 20, exploitsPredicament := .no, paid := .no } : Act),
  demo "182-no-request" "Weder ein Strafantrag noch ein besonderes öffentliches Interesse liegen vor." ({ full with complaint := .no, publicInterest := .no } : Act),
  demo "182-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "182-slight-wrong" "Das Unrecht der Tat ist bei Berücksichtigung des Verhaltens der Person gering." full,
  demo "182-wrong-not-slight" "Das Unrecht der Tat ist nicht gering." ({ full with lowWrong := .no } : Act),
  demo "183-exhibitionistic" "Ein Mann belästigt eine andere Person durch eine exhibitionistische Handlung." full,
  demo "183-not-a-man" "Die handelnde Person ist keine männliche Person." ({ full with actorIsMan := .no } : Act),
  demo "183-no-request" "Weder ein Strafantrag noch ein besonderes öffentliches Interesse liegen vor." ({ full with complaint := .no, publicInterest := .no } : Act),
  demo "183-no-treatment-expected" "Eine längere Heilbehandlung wird nicht erwartet." ({ full with treatmentExpected := .no } : Act),
  demo "183-other-provision-higher" "Die andere Vorschrift droht ein Höchstmaß von drei Jahren an." ({ full with otherMaxMonths := some 36, punishedSpecial := .no } : Act),
  demo "183-other-provision-unspecified" "Das Höchstmaß der anderen Vorschrift ist nicht festgestellt." ({ full with otherMaxMonths := none, punishedSpecial := .no } : Act),
  demo "183a-public" "Jemand nimmt öffentlich eine sexuelle Handlung vor und erregt damit absichtlich ein Ärgernis." full,
  demo "183a-covered-by-183" "Die Tat ist in § 183 mit Strafe bedroht." ({ full with coveredBy183 := .yes } : Act),
  demo "183a-not-public" "Die Handlung erfolgt nicht öffentlich." ({ full with publicly := .no } : Act),
  demo "184-minor-offered" "Ein pornographischer Inhalt wird einer Person unter achtzehn Jahren zugänglich gemacht." full,
  demo "184-custodian" "Die sorgeberechtigte Person handelt und verletzt ihre Erziehungspflicht nicht gröblich." ({ full with custodianActs := .yes } : Act),
  demo "184-custodian-gross-breach" "Die sorgeberechtigte Person verletzt ihre Erziehungspflicht gröblich." ({ full with custodianActs := .yes, dutyBreached := .yes } : Act),
  demo "184-adult" "Der Inhalt wird nur einer volljährigen Person zugänglich gemacht." ({ full with victimAge := some 18 } : Act),
  demo "184-rental-closed-shop" "Die Vermietung erfolgt in einem für Minderjährige gesperrten Ladengeschäft." ({ full with rentalInClosedShop := .yes } : Act),
  demo "184-rental-commercial-borrowers" "Die Vermietung erfolgt im Geschäftsverkehr mit gewerblichen Entleihern." ({ full with rentalToCommercial := .yes } : Act),
  demo "184-no-form" "Keine der Begehungsformen des Absatzes 1 liegt vor." noForms,
  demo "184-unsolicited" "Der Inhalt wird ungefragt an eine andere Person gesandt." ({ noForms with unsolicited := .yes } : Act),
  demo "184-no-content" "Es liegt kein pornographischer Inhalt vor." ({ full with pornContent := .no } : Act)
]

end Examples

def package : Package := ⟨"sexual-offences-three",
  "Sexuelle Übergriffe, Förderung sexueller Handlungen, Zuhälterei, Missbrauch von Jugendlichen, Exhibitionismus und pornographische Inhalte nach §§ 177 bis 184 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.SexualOffencesThree
