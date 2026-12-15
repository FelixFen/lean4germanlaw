import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ConsequencesTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range mandatory statutoryMinimumMonths)

abbrev s39 := "stgb.39.1.whole-weeks-and-months-under-one-year-otherwise-whole-months-and-years"
abbrev s41 := "stgb.41.1.fine-alongside-prison-after-enrichment"
abbrev s45_1 := "stgb.45.1.1.loss-of-public-offices-and-electability-for-five-years"
abbrev s45_2 := "stgb.45.2.1.court-may-deny-the-capacities-for-two-to-five-years"
abbrev s45_3 := "stgb.45.3.1.loss-of-held-positions-with-the-loss-of-capacity-for-offices"
abbrev s45_4 := "stgb.45.4.1.loss-of-held-rights-with-the-loss-of-electability"
abbrev s45_5 := "stgb.45.5.1.court-may-deny-the-right-to-vote-for-two-to-five-years"
abbrev s45a_1 := "stgb.45a.1.1.loss-takes-effect-on-finality-of-the-judgment"
abbrev s45a_2a := "stgb.45a.2.1.period-runs-from-service-limitation-or-remission"
abbrev s45a_2b := "stgb.45a.2.2.period-runs-only-from-the-end-of-the-measure"
abbrev s45a_3 := "stgb.45a.3.1.probation-time-counts-towards-the-period"
abbrev s45b_a := "stgb.45b.1.1.court-may-restore-lost-capacities-and-rights"
abbrev s45b_n1 := "stgb.45b.1.1.1.half-of-the-period-has-run"
abbrev s45b_n2 := "stgb.45b.1.1.2.no-further-intentional-offences-expected"
abbrev s45b_2 := "stgb.45b.2.1.time-in-custody-is-not-counted"
abbrev s46b_a := "stgb.46b.1.1.offence-with-raised-minimum-or-life-imprisonment"
abbrev s46b_n1 := "stgb.46b.1.1.1.disclosure-helps-to-uncover-an-offence"
abbrev s46b_n2 := "stgb.46b.1.1.2.timely-disclosure-prevents-an-offence"
abbrev s46b_m := "stgb.46b.1.1.court-may-mitigate-under-section-49-paragraph-1"
abbrev s46b_c := "stgb.46b.1.2.classification-counts-aggravations-and-no-mitigations"
abbrev s46b_p := "stgb.46b.1.3.participant-must-reach-beyond-the-own-contribution"
abbrev s46b_d := "stgb.46b.1.4.court-may-forgo-punishment-instead-of-mitigation"
abbrev s46b_2a := "stgb.46b.2.1.court-weighs-the-listed-circumstances"
abbrev s46b_2n1 := "stgb.46b.2.1.1.nature-timing-and-weight-of-the-disclosure"
abbrev s46b_2n2 := "stgb.46b.2.1.2.relation-to-the-gravity-of-the-offence-and-guilt"
abbrev s46b_3 := "stgb.46b.3.1.no-relief-after-the-opening-of-main-proceedings"
abbrev s50 := "stgb.50.1.a-circumstance-is-considered-only-once"
abbrev s56b_1a := "stgb.56b.1.1.court-may-impose-conditions-for-atonement"
abbrev s56b_1b := "stgb.56b.1.2.no-unreasonable-demands-in-conditions"
abbrev s56b_2a := "stgb.56b.2.1.court-may-order-reparation-payment-or-service"
abbrev s56b_2n1 := "stgb.56b.2.1.1.reparation-of-the-damage"
abbrev s56b_2n2 := "stgb.56b.2.1.2.payment-to-a-charitable-institution"
abbrev s56b_2n3 := "stgb.56b.2.1.3.charitable-services"
abbrev s56b_2n4 := "stgb.56b.2.1.4.payment-to-the-treasury"
abbrev s56b_2b := "stgb.56b.2.2.other-conditions-only-if-reparation-is-not-impeded"
abbrev s56b_3 := "stgb.56b.3.1.court-regularly-defers-conditions-after-an-offer"
abbrev s56c_1a := "stgb.56c.1.1.court-orders-directions-where-help-is-needed"
abbrev s56c_1b := "stgb.56c.1.2.no-unreasonable-demands-on-the-way-of-life"
abbrev s56c_2a := "stgb.56c.2.1.court-may-direct-in-particular"
abbrev s56c_2n1 := "stgb.56c.2.1.1.orders-on-residence-training-work-leisure-or-finances"
abbrev s56c_2n2 := "stgb.56c.2.1.2.reporting-at-fixed-times"
abbrev s56c_2n3 := "stgb.56c.2.1.3.no-contact-with-certain-persons"
abbrev s56c_2n4 := "stgb.56c.2.1.4.no-possession-of-certain-objects"
abbrev s56c_2n5 := "stgb.56c.2.1.5.meeting-maintenance-duties"
abbrev s56c_2n6 := "stgb.56c.2.1.6.therapy-direction"
abbrev s56c_3n1 := "stgb.56c.3.1.1.medical-treatment-with-an-intervention-or-withdrawal-treatment"
abbrev s56c_3n2 := "stgb.56c.3.1.2.stay-in-a-home-or-institution"
abbrev s56c_3c := "stgb.56c.3.1.these-directions-only-with-consent"
abbrev s56c_4 := "stgb.56c.4.1.court-regularly-defers-directions-after-promises"
abbrev s56d_1 := "stgb.56d.1.1.court-places-the-person-under-a-probation-officer"
abbrev s56d_2 := "stgb.56d.2.1.regularly-for-sentences-over-nine-months-below-age-27"
abbrev s56d_3a := "stgb.56d.3.1.officer-assists-and-supports"
abbrev s56d_3b := "stgb.56d.3.2.officer-monitors-and-reports"
abbrev s56d_3c := "stgb.56d.3.3.officer-reports-gross-or-persistent-breaches"
abbrev s56d_4a := "stgb.56d.4.1.officer-is-appointed-by-the-court"
abbrev s56d_4b := "stgb.56d.4.2.court-may-instruct-the-officer"
abbrev s56d_5 := "stgb.56d.5.1.full-time-or-voluntary-activity"
abbrev s56e := "stgb.56e.1.court-may-decide-change-or-lift-subsequently"
abbrev s56f_1a := "stgb.56f.1.1.court-revokes-the-suspension"
abbrev s56f_1n1 := "stgb.56f.1.1.1.new-offence-in-the-probation-period"
abbrev s56f_1n2 := "stgb.56f.1.1.2.breach-of-directions-or-evasion-of-supervision"
abbrev s56f_1n3 := "stgb.56f.1.1.3.breach-of-conditions"
abbrev s56f_1b := "stgb.56f.1.2.new-offence-before-finality-or-before-the-joint-sentence"
abbrev s56f_2a := "stgb.56f.2.1.court-refrains-from-revocation-where-less-suffices"
abbrev s56f_2n1 := "stgb.56f.2.1.1.further-conditions-or-directions-suffice"
abbrev s56f_2n2 := "stgb.56f.2.1.2.extension-of-the-probation-period-suffices"
abbrev s56f_2b := "stgb.56f.2.2.extension-by-at-most-half-of-the-first-period"
abbrev s56f_3a := "stgb.56f.3.1.performances-are-not-refunded"
abbrev s56f_3b := "stgb.56f.3.2.court-may-credit-performances-on-revocation"

structure Act where
  actor : String
  -- § 39
  termYears : Nat := 0
  termMonths : Nat := 0
  termWeeks : Nat := 0
  termDays : Nat := 0
  -- § 41
  enriched : Evidence := .unknown
  triedEnrich : Evidence := .unknown
  fineNotCumulative : Evidence := .unknown
  prisonImposed : Evidence := .unknown
  fineFitting : Evidence := .unknown
  -- § 45
  convictedFelony : Evidence := .unknown
  sentenceMonths : Nat := 0
  lawProvidesCapacities : Evidence := .unknown
  denyYears : Option Nat := none
  lostOffice : Evidence := .unknown
  holdsOffices : Evidence := .unknown
  lostElectability : Evidence := .unknown
  holdsElectoralRights : Evidence := .unknown
  lawOtherwise : Evidence := .unknown
  lawProvidesVote : Evidence := .unknown
  denyVoteYears : Option Nat := none
  -- § 45a
  judgmentFinal : Evidence := .unknown
  served : Evidence := .unknown
  barred : Evidence := .unknown
  remitted : Evidence := .unknown
  measureOrdered : Evidence := .unknown
  measureDone : Evidence := .unknown
  suspendedByProbation : Evidence := .unknown
  suspendedByPardon : Evidence := .unknown
  remittedAfterProbation : Evidence := .unknown
  measureDoneAfterProbation : Evidence := .unknown
  -- § 45b
  lostUnderSection45 : Evidence := .unknown
  lossTotalDays : Nat := 0
  lossRunDays : Nat := 0
  custodyDays : Nat := 0
  inCustodyByOrder : Evidence := .unknown
  noFurtherOffences : Evidence := .unknown
  -- § 46b
  range : Range := {}
  aggravatedMinMonths : Nat := 0
  voluntary : Evidence := .unknown
  essentialContribution : Evidence := .unknown
  related100a : Evidence := .unknown
  uncovered : Evidence := .unknown
  toAuthorityInTime : Evidence := .unknown
  knowsPlanning : Evidence := .unknown
  stillPreventable : Evidence := .unknown
  participant : Evidence := .unknown
  beyondOwn : Evidence := .unknown
  termOnly : Evidence := .unknown
  forfeitedMonths : Option Nat := none
  openingResolved : Evidence := .unknown
  openingDay : Nat := 0
  disclosureDay : Nat := 0
  consideredNr1 : Evidence := .unknown
  consideredNr2 : Evidence := .unknown
  -- § 50
  minorCaseBasis : Evidence := .unknown
  section49Ground : Evidence := .unknown
  timesCounted : Option Nat := none
  -- §§ 56b bis 56e
  suspended : Evidence := .unknown
  servesAtonement : Evidence := .unknown
  reasonableConditions : Evidence := .unknown
  damageCaused : Evidence := .unknown
  fitsPerson : Evidence := .unknown
  impedesReparation : Evidence := .unknown
  offerGiven : Evidence := .unknown
  offerAdequate : Evidence := .unknown
  offerExpected : Evidence := .unknown
  needsHelp : Evidence := .unknown
  reasonableDirections : Evidence := .unknown
  maintenanceDuty : Evidence := .unknown
  occasionPerson : Evidence := .unknown
  occasionObject : Evidence := .unknown
  therapyNeeded : Evidence := .unknown
  surgery : Evidence := .unknown
  withdrawalCure : Evidence := .unknown
  placement : Evidence := .unknown
  consent : Evidence := .unknown
  promisesGiven : Evidence := .unknown
  promisesExpected : Evidence := .unknown
  supervisionIndicated : Evidence := .unknown
  supervisionMonths : Option Nat := none
  probationMonths : Nat := 0
  suspendedMonths : Nat := 0
  ageYears : Option Nat := none
  supervised : Evidence := .unknown
  appointedByCourt : Evidence := .unknown
  grossBreach : Evidence := .unknown
  persistentBreach : Evidence := .unknown
  fullTime : Evidence := .unknown
  volunteer : Evidence := .unknown
  decision56b : Evidence := .unknown
  decision56c : Evidence := .unknown
  decision56d : Evidence := .unknown
  subsequent : Evidence := .unknown
  -- § 56f
  probationStart : Nat := 0
  probationEnd : Nat := 0
  offenceDay : Option Nat := none
  expectationFailed : Evidence := .unknown
  directionBreachGross : Evidence := .unknown
  directionBreachPersistent : Evidence := .unknown
  evadesSupervision : Evidence := .unknown
  concernReoffending : Evidence := .unknown
  conditionBreachGross : Evidence := .unknown
  conditionBreachPersistent : Evidence := .unknown
  decisionDay : Nat := 0
  finalityDay : Nat := 0
  jointSentence : Evidence := .unknown
  includedDecisionDay : Nat := 0
  jointFinalityDay : Nat := 0
  sufficesMore : Evidence := .unknown
  sufficesExtension : Evidence := .unknown
  extensionMonths : Option Nat := none
  initialProbationMonths : Nat := 0
  performed : Evidence := .unknown
  revoked : Evidence := .unknown
  performedOnConditions : Evidence := .unknown
  performedOnOffers : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-! ## § 39 -/

def Act.totalMonths (h : Act) : Nat := h.termYears * 12 + h.termMonths
def Act.units39 (h : Act) : Guard :=
  .check "Unter einem Jahr nach vollen Wochen und Monaten, sonst nach vollen Monaten und Jahren"
    (0 < h.totalMonths + h.termWeeks &&
      (if h.totalMonths < 12 then h.termDays == 0 else h.termWeeks == 0 && h.termDays == 0))

/-! ## § 41 -/

def Act.cond41 (h : Act) (s : String) : Guard := .all [
  f "Neben einer Freiheitsstrafe" h.prisonImposed s,
  .any [f "Der Täter hat sich durch die Tat bereichert" h.enriched s,
        f "Der Täter hat versucht, sich durch die Tat zu bereichern" h.triedEnrich s],
  f "Eine Geldstrafe ist sonst nicht oder nur wahlweise angedroht" h.fineNotCumulative s,
  f "Die Geldstrafe ist unter Berücksichtigung der persönlichen und wirtschaftlichen Verhältnisse angebracht" h.fineFitting s]

/-! ## §§ 45, 45a, 45b -/

def yearsInRange (y : Option Nat) : Bool := match y with | some n => 2 ≤ n && n ≤ 5 | none => false

def Act.a1_45 (h : Act) (s : String) : Guard := .all [
  f "Verurteilung wegen eines Verbrechens" h.convictedFelony s,
  .check "Freiheitsstrafe von mindestens einem Jahr" (12 ≤ h.sentenceMonths)]
def Act.a2_45 (h : Act) (s : String) : Guard := .all [
  f "Das Gesetz sieht die Aberkennung besonders vor" h.lawProvidesCapacities s,
  .check "Dauer von zwei bis zu fünf Jahren" (yearsInRange h.denyYears)]
def Act.a3_45 (h : Act) (s : String) : Guard := .all [
  f "Verlust der Fähigkeit, öffentliche Ämter zu bekleiden" h.lostOffice s,
  f "Der Verurteilte hat entsprechende Rechtsstellungen und Rechte inne" h.holdsOffices s]
def Act.a4_45 (h : Act) (s : String) : Guard := .all [
  f "Verlust der Fähigkeit, Rechte aus öffentlichen Wahlen zu erlangen" h.lostElectability s,
  f "Der Verurteilte hat entsprechende Rechtsstellungen und Rechte inne" h.holdsElectoralRights s,
  .neg (f "Das Gesetz bestimmt etwas anderes" h.lawOtherwise s)]
def Act.a5_45 (h : Act) (s : String) : Guard := .all [
  f "Das Gesetz sieht die Aberkennung des Wahl- und Stimmrechts besonders vor" h.lawProvidesVote s,
  .check "Dauer von zwei bis zu fünf Jahren" (yearsInRange h.denyVoteYears)]

def Act.a1_45a (h : Act) (s : String) : Guard := f "Das Urteil ist rechtskräftig" h.judgmentFinal s
def Act.a2s1_45a (h : Act) (s : String) : Guard := .any [
  f "Die Freiheitsstrafe ist verbüßt" h.served s, f "Die Freiheitsstrafe ist verjährt" h.barred s,
  f "Die Freiheitsstrafe ist erlassen" h.remitted s]
def Act.a2s2_45a (h : Act) (s : String) : Guard := .all [
  h.a2s1_45a s,
  f "Neben der Freiheitsstrafe ist eine freiheitsentziehende Maßregel der Besserung und Sicherung angeordnet" h.measureOrdered s,
  f "Die Maßregel ist erledigt" h.measureDone s]
def Act.a3_45a (h : Act) (s : String) : Guard := .all [
  .any [f "Vollstreckung zur Bewährung ausgesetzt" h.suspendedByProbation s,
        f "Vollstreckung im Gnadenweg ausgesetzt" h.suspendedByPardon s],
  .any [f "Nach Ablauf der Bewährungszeit ist die Strafe oder der Strafrest erlassen" h.remittedAfterProbation s,
        f "Nach Ablauf der Bewährungszeit ist die Maßregel erledigt" h.measureDoneAfterProbation s]]

def Act.creditedDays (h : Act) : Nat := h.lossRunDays - h.custodyDays
def Act.a1n1_45b (h : Act) : Guard :=
  .check "Der Verlust war, ohne Verwahrungszeit, die Hälfte der Zeit wirksam, für die er dauern sollte"
    (0 < h.lossTotalDays && h.custodyDays ≤ h.lossRunDays && h.lossTotalDays ≤ 2 * h.creditedDays)
def Act.a1n2_45b (h : Act) (s : String) : Guard :=
  f "Es ist zu erwarten, dass der Verurteilte keine vorsätzlichen Straftaten mehr begehen wird" h.noFurtherOffences s
def Act.a1_45b (h : Act) (s : String) : Guard := .all [
  f "Fähigkeit nach § 45 Abs. 1 und 2 oder Recht nach § 45 Abs. 5 verloren" h.lostUnderSection45 s,
  h.a1n1_45b, h.a1n2_45b s]
def Act.a2_45b (h : Act) (s : String) : Guard := .all [
  f "Verwahrung auf behördliche Anordnung in einer Anstalt" h.inCustodyByOrder s,
  .check "Die Verwahrungszeit liegt innerhalb der verstrichenen Zeit" (0 < h.custodyDays && h.custodyDays ≤ h.lossRunDays)]

/-! ## § 46b -/

def Act.classMin (h : Act) : Nat := max h.range.minMonths h.aggravatedMinMonths
def Act.elevated46b (h : Act) : Guard :=
  .check "Das für die Einordnung maßgebliche Mindestmaß liegt über dem gesetzlichen Mindestmaß" (statutoryMinimumMonths < h.classMin)
def Act.threat46b (h : Act) : Guard := .all [
  .check "Der Strafrahmen hält die Grenzen der §§ 38, 40 ein" h.range.valid,
  .any [h.elevated46b, .check "Lebenslange Freiheitsstrafe ist angedroht" h.range.life]]
def Act.n1_46b (h : Act) (s : String) : Guard := .all [
  f "Freiwilliges Offenbaren seines Wissens" h.voluntary s,
  f "Wesentlicher Beitrag zur Aufdeckung" h.essentialContribution s,
  f "Tat nach § 100a Abs. 2 der Strafprozessordnung im Zusammenhang mit seiner Tat" h.related100a s,
  f "Die Tat konnte aufgedeckt werden" h.uncovered s]
def Act.n2_46b (h : Act) (s : String) : Guard := .all [
  f "Freiwilliges Offenbaren seines Wissens" h.voluntary s,
  f "Rechtzeitig einer Dienststelle offenbart" h.toAuthorityInTime s,
  f "Tat nach § 100a Abs. 2 der Strafprozessordnung im Zusammenhang mit seiner Tat" h.related100a s,
  f "Der Täter weiß von der Planung" h.knowsPlanning s,
  f "Die Tat kann noch verhindert werden" h.stillPreventable s]
def Act.participantRule (h : Act) (s : String) : Guard := .any [
  .neg (f "Der Täter war an der Tat beteiligt" h.participant s),
  f "Der Beitrag erstreckt sich über den eigenen Tatbeitrag hinaus" h.beyondOwn s]
def Act.barred46b (h : Act) (s : String) : Guard := .all [
  f "Eröffnung des Hauptverfahrens gegen ihn beschlossen" h.openingResolved s,
  .check "Das Wissen wird erst nach dem Eröffnungsbeschluss offenbart" (h.openingDay < h.disclosureDay)]
def Act.open46b (h : Act) (s : String) : Guard := .any [
  .neg (f "Eröffnung des Hauptverfahrens gegen ihn beschlossen" h.openingResolved s),
  .all [f "Eröffnung des Hauptverfahrens gegen ihn beschlossen" h.openingResolved s,
    .check "Das Wissen wird nicht erst nach dem Eröffnungsbeschluss offenbart" (h.disclosureDay ≤ h.openingDay)]]
def Act.prereq46b (h : Act) (s : String) : Guard := .all [
  h.threat46b, .any [.all [h.n1_46b s, h.participantRule s], h.n2_46b s], h.open46b s]
def Act.base46b (h : Act) : Range :=
  if h.range.life then { minMonths := 120, maxMonths := 180 } else h.range
def Act.mitigate46b (h : Act) (s : String) : Guard := h.prereq46b s
def Act.forgo46b (h : Act) (s : String) : Guard := .all [
  h.prereq46b s,
  f "Die Straftat ist ausschließlich mit zeitiger Freiheitsstrafe bedroht" h.termOnly s,
  .check "Der Täter hat keine Freiheitsstrafe von mehr als drei Jahren verwirkt"
    (match h.forfeitedMonths with | some m => m ≤ 36 | none => false)]
def Act.a2n1_46b (h : Act) (s : String) : Guard := .all [h.prereq46b s,
  f "Art, Umfang, Bedeutung, Zeitpunkt, Unterstützung und Schwere der Tat berücksichtigt" h.consideredNr1 s]
def Act.a2n2_46b (h : Act) (s : String) : Guard := .all [h.prereq46b s,
  f "Verhältnis zur Schwere der Straftat und Schuld berücksichtigt" h.consideredNr2 s]

/-! ## § 50 -/

def Act.once50 (h : Act) (s : String) : Guard := .all [
  f "Der Umstand begründet allein oder mit anderen einen minder schweren Fall" h.minorCaseBasis s,
  f "Der Umstand ist zugleich ein besonderer gesetzlicher Milderungsgrund nach § 49" h.section49Ground s,
  .check "Der Umstand wird höchstens einmal berücksichtigt" (match h.timesCounted with | some n => n ≤ 1 | none => false)]

/-! ## §§ 56b bis 56e -/

def Act.sus (h : Act) (s : String) : Guard := f "Strafaussetzung zur Bewährung" h.suspended s
def Act.a1s1_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Die Auflagen dienen der Genugtuung für das begangene Unrecht" h.servesAtonement s]
def Act.a1s2_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  f "An den Verurteilten werden keine unzumutbaren Anforderungen gestellt" h.reasonableConditions s]
def Act.a2n1_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Durch die Tat ist ein Schaden verursacht worden" h.damageCaused s]
def Act.a2n2_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Der Geldbetrag ist im Hinblick auf die Tat und die Persönlichkeit des Täters angebracht" h.fitsPerson s]
def Act.a2s2_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  .neg (f "Die Erfüllung der Auflage steht einer Wiedergutmachung des Schadens entgegen" h.impedesReparation s)]
def Act.a3_56b (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Der Verurteilte erbietet sich zu Leistungen" h.offerGiven s,
  f "Die Leistungen sind angemessen" h.offerAdequate s,
  f "Die Leistungen dienen der Genugtuung für das begangene Unrecht" h.servesAtonement s,
  f "Die Erfüllung des Anerbietens ist zu erwarten" h.offerExpected s]

def Act.help (h : Act) (s : String) : Guard := .all [h.sus s, f "Der Verurteilte bedarf der Hilfe, um keine Straftaten mehr zu begehen" h.needsHelp s]
def Act.a1s2_56c (h : Act) (s : String) : Guard := .all [h.sus s,
  f "An die Lebensführung werden keine unzumutbaren Anforderungen gestellt" h.reasonableDirections s]
def Act.a2n3_56c (h : Act) (s : String) : Guard := .all [h.help s,
  f "Die Person bietet Gelegenheit oder Anreiz zu weiteren Straftaten" h.occasionPerson s]
def Act.a2n4_56c (h : Act) (s : String) : Guard := .all [h.help s,
  f "Der Gegenstand bietet Gelegenheit oder Anreiz zu weiteren Straftaten" h.occasionObject s]
def Act.a2n5_56c (h : Act) (s : String) : Guard := .all [h.help s,
  f "Es bestehen Unterhaltspflichten" h.maintenanceDuty s]
def Act.a2n6_56c (h : Act) (s : String) : Guard := .all [h.help s,
  f "Eine psychiatrische, psycho- oder sozialtherapeutische Betreuung ist angezeigt" h.therapyNeeded s]
def Act.consent56c (h : Act) (s : String) : Guard := f "Einwilligung des Verurteilten" h.consent s
def Act.a3n1_56c (h : Act) (s : String) : Guard := .all [
  .any [f "Heilbehandlung mit körperlichem Eingriff" h.surgery s, f "Entziehungskur" h.withdrawalCure s],
  h.consent56c s]
def Act.a3n2_56c (h : Act) (s : String) : Guard := .all [
  f "Aufenthalt in einem geeigneten Heim oder einer geeigneten Anstalt" h.placement s, h.consent56c s]
def Act.a4_56c (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Der Verurteilte macht Zusagen für seine künftige Lebensführung" h.promisesGiven s,
  f "Die Einhaltung der Zusagen ist zu erwarten" h.promisesExpected s]

def Act.a1_56d (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Die Unterstellung ist angezeigt, um die Person von Straftaten abzuhalten" h.supervisionIndicated s,
  .check "Die Unterstellung gilt für die Dauer oder einen Teil der Bewährungszeit"
    (match h.supervisionMonths with | some m => 0 < m && m ≤ h.probationMonths | none => false)]
def Act.a2_56d (h : Act) (s : String) : Guard := .all [h.sus s,
  .check "Freiheitsstrafe von mehr als neun Monaten" (9 < h.suspendedMonths),
  .check "Die verurteilte Person ist noch nicht 27 Jahre alt" (match h.ageYears with | some a => a < 27 | none => false)]
def Act.sup (h : Act) (s : String) : Guard := f "Unterstellung unter eine Bewährungshelferin oder einen Bewährungshelfer" h.supervised s
def Act.a3c_56d (h : Act) (s : String) : Guard := .all [h.sup s,
  .any [f "Gröblicher Verstoß" h.grossBreach s, f "Beharrlicher Verstoß" h.persistentBreach s]]
def Act.a4a_56d (h : Act) (s : String) : Guard := .all [h.sup s,
  f "Die Bewährungshelferin oder der Bewährungshelfer wird vom Gericht bestellt" h.appointedByCourt s]
def Act.a5_56d (h : Act) (s : String) : Guard := .all [h.sup s,
  .any [f "Hauptamtliche Tätigkeit" h.fullTime s, f "Ehrenamtliche Tätigkeit" h.volunteer s]]

def Act.a1_56e (h : Act) (s : String) : Guard := .all [h.sus s,
  .any [f "Entscheidung nach § 56b" h.decision56b s, f "Entscheidung nach § 56c" h.decision56c s,
        f "Entscheidung nach § 56d" h.decision56d s],
  f "Die Entscheidung wird nachträglich getroffen, geändert oder aufgehoben" h.subsequent s]

/-! ## § 56f -/

def Act.between (h : Act) (a b : Nat) : Bool := match h.offenceDay with | some d => a ≤ d && d ≤ b | none => false
def Act.n1_56f (h : Act) (s : String) : Guard := .all [h.sus s,
  .check "Die Straftat liegt in der Bewährungszeit" (h.between h.probationStart h.probationEnd),
  f "Die Erwartung, die der Strafaussetzung zugrunde lag, hat sich nicht erfüllt" h.expectationFailed s]
def Act.n2_56f (h : Act) (s : String) : Guard := .all [h.sus s,
  .any [f "Gröblicher Verstoß gegen Weisungen" h.directionBreachGross s,
        f "Beharrlicher Verstoß gegen Weisungen" h.directionBreachPersistent s,
        f "Beharrliches Entziehen der Aufsicht und Leitung" h.evadesSupervision s],
  f "Anlass zu der Besorgnis erneuter Straftaten" h.concernReoffending s]
def Act.n3_56f (h : Act) (s : String) : Guard := .all [h.sus s,
  .any [f "Gröblicher Verstoß gegen Auflagen" h.conditionBreachGross s,
        f "Beharrlicher Verstoß gegen Auflagen" h.conditionBreachPersistent s]]
def Act.ground_56f (h : Act) (s : String) : Guard := .any [h.n1_56f s, h.n2_56f s, h.n3_56f s]
def Act.a1s2_56f (h : Act) (s : String) : Guard := .all [h.sus s,
  f "Die Erwartung, die der Strafaussetzung zugrunde lag, hat sich nicht erfüllt" h.expectationFailed s,
  .any [.check "Die Tat liegt zwischen Entscheidung über die Strafaussetzung und deren Rechtskraft"
          (h.between h.decisionDay h.finalityDay),
        .all [f "Nachträgliche Gesamtstrafenbildung" h.jointSentence s,
          .check "Die Tat liegt zwischen der Entscheidung im einbezogenen Urteil und der Rechtskraft der Gesamtstrafe"
            (h.between h.includedDecisionDay h.jointFinalityDay)]]]
def Act.a2a_56f (h : Act) (s : String) : Guard := .all [h.ground_56f s,
  .any [f "Weitere Auflagen oder Weisungen reichen aus" h.sufficesMore s,
        f "Die Verlängerung der Bewährungszeit reicht aus" h.sufficesExtension s]]
def Act.a2n1_56f (h : Act) (s : String) : Guard := .all [h.ground_56f s,
  f "Weitere Auflagen oder Weisungen reichen aus" h.sufficesMore s]
def Act.a2n2_56f (h : Act) (s : String) : Guard := .all [h.ground_56f s,
  f "Die Verlängerung der Bewährungszeit reicht aus" h.sufficesExtension s]
def Act.a2b_56f (h : Act) (s : String) : Guard := .all [h.a2n2_56f s,
  .check "Die Verlängerung beträgt nicht mehr als die Hälfte der zunächst bestimmten Bewährungszeit"
    (match h.extensionMonths with | some m => 0 < h.initialProbationMonths && 2 * m ≤ h.initialProbationMonths | none => false)]
def Act.a3b_56f (h : Act) (s : String) : Guard := .all [
  f "Das Gericht widerruft die Strafaussetzung" h.revoked s,
  .any [f "Leistungen zur Erfüllung von Auflagen nach § 56b Abs. 2 Satz 1 Nr. 2 bis 4" h.performedOnConditions s,
        f "Leistungen zur Erfüllung von Anerbieten nach § 56b Abs. 3" h.performedOnOffers s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-39" s39 "Freiheitsstrafe wird nach den gesetzlichen Einheiten bemessen" h.units39,
   b "stgb-41" s41 "Kann-Vorschrift: Geldstrafe neben der Freiheitsstrafe nach Bereicherung" (h.cond41 s41),
   b "stgb-45-1" s45_1 "Verlust der Amtsfähigkeit und der Wählbarkeit für die Dauer von fünf Jahren" (h.a1_45 s45_1),
   b "stgb-45-2" s45_2 "Kann-Vorschrift: Aberkennung der Fähigkeiten für zwei bis fünf Jahre" (h.a2_45 s45_2),
   b "stgb-45-3" s45_3 "Mit der Fähigkeit gehen die entsprechenden Rechtsstellungen und Rechte verloren" (h.a3_45 s45_3),
   b "stgb-45-4" s45_4 "Mit der Wählbarkeit gehen die entsprechenden Rechtsstellungen und Rechte verloren" (h.a4_45 s45_4),
   b "stgb-45-5" s45_5 "Kann-Vorschrift: Aberkennung des Wahl- und Stimmrechts für zwei bis fünf Jahre" (h.a5_45 s45_5),
   b "stgb-45a-1" s45a_1 "Der Verlust wird mit der Rechtskraft des Urteils wirksam" (h.a1_45a s45a_1),
   b "stgb-45a-2a" s45a_2a "Die Dauer wird von dem Tag an gerechnet, an dem die Freiheitsstrafe verbüßt, verjährt oder erlassen ist" (h.a2s1_45a s45a_2a),
   b "stgb-45a-2b" s45a_2b "Bei freiheitsentziehender Maßregel läuft die Frist erst ab deren Erledigung" (h.a2s2_45a s45a_2b),
   b "stgb-45a-3" s45a_3 "Die Bewährungszeit wird in die Frist eingerechnet" (h.a3_45a s45a_3),
   b "stgb-45b-a" s45b_a "Kann-Vorschrift: Wiederverleihung verlorener Fähigkeiten und Rechte" (h.a1_45b s45b_a),
   b "stgb-45b-n1" s45b_n1 s!"Hälfte der Zeit wirksam: {h.creditedDays} von {h.lossTotalDays} Tagen angerechnet" h.a1n1_45b,
   b "stgb-45b-n2" s45b_n2 "Günstige Prognose: keine vorsätzlichen Straftaten mehr zu erwarten" (h.a1n2_45b s45b_n2),
   b "stgb-45b-2" s45b_2 s!"Verwahrungszeit von {h.custodyDays} Tagen wird nicht eingerechnet" (h.a2_45b s45b_2),
   b "stgb-46b-a" s46b_a "Anlasstat mit erhöhtem Mindestmaß oder lebenslanger Freiheitsstrafe" h.threat46b,
   b "stgb-46b-n1" s46b_n1 "Offenbaren des Wissens trägt wesentlich zur Aufdeckung bei" (h.n1_46b s46b_n1),
   b "stgb-46b-n2" s46b_n2 "Rechtzeitiges Offenbaren ermöglicht die Verhinderung einer Tat" (h.n2_46b s46b_n2),
   b "stgb-46b-m" s46b_m s!"Kann-Vorschrift: Milderung nach § 49 Abs. 1 ({(mandatory h.base46b).text})" (h.mitigate46b s46b_m),
   b "stgb-46b-c" s46b_c s!"Für die Einordnung maßgebliches Mindestmaß: {h.classMin} Monate" (.all [h.elevated46b, .check "Der Strafrahmen hält die Grenzen der §§ 38, 40 ein" h.range.valid]),
   b "stgb-46b-p" s46b_p "Der Aufklärungsbeitrag reicht über den eigenen Tatbeitrag hinaus" (h.participantRule s46b_p),
   b "stgb-46b-d" s46b_d "Kann-Vorschrift: Absehen von Strafe statt Milderung" (h.forgo46b s46b_d),
   b "stgb-46b-2a" s46b_2a "Die Entscheidung nach Absatz 1 steht an" (h.prereq46b s46b_2a),
   b "stgb-46b-2n1" s46b_2n1 "Art, Umfang, Zeitpunkt und Bedeutung der Offenbarung sind zu berücksichtigen" (h.a2n1_46b s46b_2n1),
   b "stgb-46b-2n2" s46b_2n2 "Das Verhältnis zur Schwere der Straftat und Schuld ist zu berücksichtigen" (h.a2n2_46b s46b_2n2),
   b "stgb-46b-3" s46b_3 "Milderung und Absehen von Strafe sind ausgeschlossen" (h.barred46b s46b_3),
   b "stgb-50" s50 "Der Umstand wird nur einmal berücksichtigt" (h.once50 s50),
   b "stgb-56b-1a" s56b_1a "Kann-Vorschrift: Auflagen zur Genugtuung" (h.a1s1_56b s56b_1a),
   b "stgb-56b-1b" s56b_1b "Keine unzumutbaren Anforderungen an den Verurteilten" (h.a1s2_56b s56b_1b),
   b "stgb-56b-2a" s56b_2a "Kann-Vorschrift: Auflage der Wiedergutmachung, Zahlung oder Leistung" (h.sus s56b_2a),
   b "stgb-56b-2n1" s56b_2n1 "Kann-Vorschrift: Schaden nach Kräften wiedergutmachen" (h.a2n1_56b s56b_2n1),
   b "stgb-56b-2n2" s56b_2n2 "Kann-Vorschrift: Geldbetrag zugunsten einer gemeinnützigen Einrichtung" (h.a2n2_56b s56b_2n2),
   b "stgb-56b-2n3" s56b_2n3 "Kann-Vorschrift: gemeinnützige Leistungen" (h.sus s56b_2n3),
   b "stgb-56b-2n4" s56b_2n4 "Kann-Vorschrift: Geldbetrag zugunsten der Staatskasse" (h.sus s56b_2n4),
   b "stgb-56b-2b" s56b_2b "Auflagen nach Nr. 2 bis 4 nur, soweit die Wiedergutmachung nicht entgegensteht" (h.a2s2_56b s56b_2b),
   b "stgb-56b-3" s56b_3 "Regelfall: vorläufiges Absehen von Auflagen" (h.a3_56b s56b_3),
   b "stgb-56c-1a" s56c_1a "Das Gericht erteilt Weisungen für die Dauer der Bewährungszeit" (h.help s56c_1a),
   b "stgb-56c-1b" s56c_1b "Keine unzumutbaren Anforderungen an die Lebensführung" (h.a1s2_56c s56c_1b),
   b "stgb-56c-2a" s56c_2a "Kann-Vorschrift: namentlich genannte Weisungen" (h.help s56c_2a),
   b "stgb-56c-2n1" s56c_2n1 "Kann-Vorschrift: Anordnungen zu Aufenthalt, Ausbildung, Arbeit, Freizeit oder Finanzen" (h.help s56c_2n1),
   b "stgb-56c-2n2" s56c_2n2 "Kann-Vorschrift: Meldepflicht" (h.help s56c_2n2),
   b "stgb-56c-2n3" s56c_2n3 "Kann-Vorschrift: Kontaktverbot" (h.a2n3_56c s56c_2n3),
   b "stgb-56c-2n4" s56c_2n4 "Kann-Vorschrift: Besitzverbot" (h.a2n4_56c s56c_2n4),
   b "stgb-56c-2n5" s56c_2n5 "Kann-Vorschrift: Unterhaltspflichten erfüllen" (h.a2n5_56c s56c_2n5),
   b "stgb-56c-2n6" s56c_2n6 "Kann-Vorschrift: Therapieweisung" (h.a2n6_56c s56c_2n6),
   b "stgb-56c-3n1" s56c_3n1 "Heilbehandlung oder Entziehungskur nur mit Einwilligung" (h.a3n1_56c s56c_3n1),
   b "stgb-56c-3n2" s56c_3n2 "Aufenthalt in einem Heim oder einer Anstalt nur mit Einwilligung" (h.a3n2_56c s56c_3n2),
   b "stgb-56c-3c" s56c_3c "Die Weisung darf nur mit Einwilligung des Verurteilten erteilt werden" (h.consent56c s56c_3c),
   b "stgb-56c-4" s56c_4 "Regelfall: vorläufiges Absehen von Weisungen" (h.a4_56c s56c_4),
   b "stgb-56d-1" s56d_1 "Unterstellung unter eine Bewährungshelferin oder einen Bewährungshelfer" (h.a1_56d s56d_1),
   b "stgb-56d-2" s56d_2 "Regelfall: Unterstellung bei Freiheitsstrafe über neun Monaten und Alter unter 27 Jahren" (h.a2_56d s56d_2),
   b "stgb-56d-3a" s56d_3a "Die Bewährungshilfe steht helfend und betreuend zur Seite" (h.sup s56d_3a),
   b "stgb-56d-3b" s56d_3b "Die Bewährungshilfe überwacht im Einvernehmen mit dem Gericht und berichtet" (h.sup s56d_3b),
   b "stgb-56d-3c" s56d_3c "Gröbliche oder beharrliche Verstöße werden dem Gericht mitgeteilt" (h.a3c_56d s56d_3c),
   b "stgb-56d-4a" s56d_4a "Das Gericht bestellt die Bewährungshilfe" (h.a4a_56d s56d_4a),
   b "stgb-56d-4b" s56d_4b "Das Gericht kann der Bewährungshilfe Anweisungen erteilen" (h.sup s56d_4b),
   b "stgb-56d-5" s56d_5 "Die Tätigkeit wird haupt- oder ehrenamtlich ausgeübt" (h.a5_56d s56d_5),
   b "stgb-56e" s56e "Kann-Vorschrift: nachträgliche Entscheidungen zu Auflagen, Weisungen und Bewährungshilfe" (h.a1_56e s56e),
   b "stgb-56f-1a" s56f_1a "Widerruf der Strafaussetzung" (h.ground_56f s56f_1a),
   b "stgb-56f-1n1" s56f_1n1 "Widerrufsgrund: Straftat in der Bewährungszeit" (h.n1_56f s56f_1n1),
   b "stgb-56f-1n2" s56f_1n2 "Widerrufsgrund: Verstoß gegen Weisungen oder Entziehen der Aufsicht" (h.n2_56f s56f_1n2),
   b "stgb-56f-1n3" s56f_1n3 "Widerrufsgrund: Verstoß gegen Auflagen" (h.n3_56f s56f_1n3),
   b "stgb-56f-1b" s56f_1b "Widerrufsgrund Nr. 1 gilt auch für Taten vor der Rechtskraft" (h.a1s2_56f s56f_1b),
   b "stgb-56f-2a" s56f_2a "Absehen vom Widerruf, wenn weniger genügt" (h.a2a_56f s56f_2a),
   b "stgb-56f-2n1" s56f_2n1 "Absehen vom Widerruf: weitere Auflagen oder Weisungen" (h.a2n1_56f s56f_2n1),
   b "stgb-56f-2n2" s56f_2n2 "Absehen vom Widerruf: Verlängerung der Bewährungszeit" (h.a2n2_56f s56f_2n2),
   b "stgb-56f-2b" s56f_2b "Verlängerung um höchstens die Hälfte der zunächst bestimmten Bewährungszeit" (h.a2b_56f s56f_2b),
   b "stgb-56f-3a" s56f_3a "Erbrachte Leistungen werden nicht erstattet" (f "Leistungen zur Erfüllung von Auflagen, Anerbieten, Weisungen oder Zusagen erbracht" h.performed s56f_3a),
   b "stgb-56f-3b" s56f_3b "Kann-Vorschrift: Anrechnung erbrachter Leistungen auf die Strafe" (h.a3b_56f s56f_3b)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Dauer unter einem Jahr: drei Monate und zwei Wochen. -/
def units : Act := { base with termMonths := 3, termWeeks := 2 }
/-- Bereicherung und Freiheitsstrafe, Geldstrafe sonst nicht angedroht. -/
def enrich : Act := { base with enriched := .yes, triedEnrich := .no, fineNotCumulative := .yes, prisonImposed := .yes, fineFitting := .yes }
/-- Verbrechen mit 18 Monaten, Aberkennung für drei und vier Jahre. -/
def loss : Act := { base with convictedFelony := .yes, sentenceMonths := 18, lawProvidesCapacities := .yes, denyYears := some 3, lostOffice := .yes, holdsOffices := .yes, lostElectability := .yes, holdsElectoralRights := .yes, lawOtherwise := .no, lawProvidesVote := .yes, denyVoteYears := some 4 }
/-- Eintritt und Berechnung des Verlustes. -/
def timing : Act := { base with judgmentFinal := .yes, served := .yes, barred := .no, remitted := .no, measureOrdered := .yes, measureDone := .yes, suspendedByProbation := .yes, suspendedByPardon := .no, remittedAfterProbation := .yes, measureDoneAfterProbation := .no }
/-- 1000 Tage Verlust, 700 verstrichen, davon 100 in Verwahrung: 600 angerechnet. -/
def restore : Act := { base with lostUnderSection45 := .yes, lossTotalDays := 1000, lossRunDays := 700, custodyDays := 100, inCustodyByOrder := .yes, noFurtherOffences := .yes }
/-- Aufklärungshilfe bei einer Straftat mit Mindestmaß von fünf Jahren. -/
def cooperate : Act := { base with range := { minMonths := 60, maxMonths := 180 }, voluntary := .yes, essentialContribution := .yes, related100a := .yes, uncovered := .yes, toAuthorityInTime := .yes, knowsPlanning := .yes, stillPreventable := .yes, participant := .no, beyondOwn := .no, termOnly := .yes, forfeitedMonths := some 24, openingResolved := .no, consideredNr1 := .yes, consideredNr2 := .yes }
/-- Ein Umstand, nur einmal berücksichtigt. -/
def once : Act := { base with minorCaseBasis := .yes, section49Ground := .yes, timesCounted := some 1 }
/-- Strafaussetzung mit Auflagen, Weisungen und Bewährungshilfe. -/
def probation : Act := { base with suspended := .yes, servesAtonement := .yes, reasonableConditions := .yes, damageCaused := .yes, fitsPerson := .yes, impedesReparation := .no, offerGiven := .yes, offerAdequate := .yes, offerExpected := .yes, needsHelp := .yes, reasonableDirections := .yes, maintenanceDuty := .yes, occasionPerson := .yes, occasionObject := .yes, therapyNeeded := .yes, surgery := .yes, withdrawalCure := .no, placement := .yes, consent := .yes, promisesGiven := .yes, promisesExpected := .yes, supervisionIndicated := .yes, supervisionMonths := some 24, probationMonths := 36, suspendedMonths := 12, ageYears := some 24, supervised := .yes, appointedByCourt := .yes, grossBreach := .yes, persistentBreach := .no, fullTime := .no, volunteer := .yes, decision56b := .no, decision56c := .yes, decision56d := .no, subsequent := .yes }
/-- Widerruf der Strafaussetzung, Bewährungszeit 100 bis 1000, Tat an Tag 500. -/
def revocation : Act := { probation with probationStart := 100, probationEnd := 1000, offenceDay := some 500, expectationFailed := .yes, directionBreachGross := .yes, directionBreachPersistent := .no, evadesSupervision := .no, concernReoffending := .yes, conditionBreachGross := .yes, conditionBreachPersistent := .no, decisionDay := 50, finalityDay := 600, jointSentence := .no, sufficesMore := .yes, sufficesExtension := .yes, extensionMonths := some 12, initialProbationMonths := 36, performed := .yes, revoked := .yes, performedOnConditions := .yes, performedOnOffers := .no }

theorem bemessung_geldstrafe_and_single_consideration_need_the_units_the_enrichment_and_the_single_use :
    units.units39.established ∧
    ({ units with termDays := 3 } : Act).units39.established == false ∧
    ({ base with termYears := 2, termMonths := 6 } : Act).units39.established ∧
    ({ base with termYears := 2, termMonths := 6, termWeeks := 1 } : Act).units39.established == false ∧
    base.units39.established == false ∧
    (enrich.cond41 s41).established ∧
    (({ enrich with enriched := .no, triedEnrich := .yes } : Act).cond41 s41).established ∧
    (({ enrich with enriched := .no } : Act).cond41 s41).established == false ∧
    (({ enrich with prisonImposed := .no } : Act).cond41 s41).established == false ∧
    (({ enrich with fineNotCumulative := .no } : Act).cond41 s41).established == false ∧
    (({ enrich with fineFitting := .unknown } : Act).cond41 s41).established == false ∧
    (once.once50 s50).established ∧
    (({ once with timesCounted := some 2 } : Act).once50 s50).established == false ∧
    (({ once with timesCounted := none } : Act).once50 s50).established == false ∧
    (({ once with minorCaseBasis := .no } : Act).once50 s50).established == false ∧
    (({ once with section49Ground := .no } : Act).once50 s50).established == false := by
  decide +kernel

theorem aberkennung_needs_the_felony_the_year_limits_and_the_statutory_basis :
    (loss.a1_45 s45_1).established ∧
    (({ loss with sentenceMonths := 12 } : Act).a1_45 s45_1).established ∧
    (({ loss with sentenceMonths := 11 } : Act).a1_45 s45_1).established == false ∧
    (({ loss with convictedFelony := .unknown } : Act).a1_45 s45_1).established == false ∧
    (loss.a2_45 s45_2).established ∧
    (({ loss with denyYears := some 2 } : Act).a2_45 s45_2).established ∧
    (({ loss with denyYears := some 5 } : Act).a2_45 s45_2).established ∧
    (({ loss with denyYears := some 1 } : Act).a2_45 s45_2).established == false ∧
    (({ loss with denyYears := some 6 } : Act).a2_45 s45_2).established == false ∧
    (({ loss with lawProvidesCapacities := .no } : Act).a2_45 s45_2).established == false ∧
    (loss.a3_45 s45_3).established ∧
    (({ loss with holdsOffices := .no } : Act).a3_45 s45_3).established == false ∧
    (loss.a4_45 s45_4).established ∧
    (({ loss with lawOtherwise := .yes } : Act).a4_45 s45_4).established == false ∧
    (({ loss with lawOtherwise := .unknown } : Act).a4_45 s45_4).established == false ∧
    (loss.a5_45 s45_5).established ∧
    (({ loss with denyVoteYears := some 6 } : Act).a5_45 s45_5).established == false ∧
    (({ loss with lawProvidesVote := .no } : Act).a5_45 s45_5).established == false ∧
    (timing.a1_45a s45a_1).established ∧
    (({ timing with judgmentFinal := .no } : Act).a1_45a s45a_1).established == false ∧
    (timing.a2s1_45a s45a_2a).established ∧
    (({ timing with served := .no, remitted := .yes } : Act).a2s1_45a s45a_2a).established ∧
    (({ timing with served := .no } : Act).a2s1_45a s45a_2a).established == false ∧
    (timing.a2s2_45a s45a_2b).established ∧
    (({ timing with measureOrdered := .no } : Act).a2s2_45a s45a_2b).established == false ∧
    (({ timing with measureDone := .no } : Act).a2s2_45a s45a_2b).established == false ∧
    (timing.a3_45a s45a_3).established ∧
    (({ timing with suspendedByProbation := .no } : Act).a3_45a s45a_3).established == false ∧
    (({ timing with remittedAfterProbation := .no } : Act).a3_45a s45a_3).established == false := by
  decide +kernel

theorem wiederverleihung_needs_half_the_period_without_custody_and_a_good_prognosis :
    (restore.a1_45b s45b_a).established ∧
    (({ restore with lossRunDays := 600 } : Act).a1_45b s45b_a).established ∧
    (({ restore with lossRunDays := 599 } : Act).a1_45b s45b_a).established == false ∧
    (({ restore with custodyDays := 400 } : Act).a1_45b s45b_a).established == false ∧
    (({ restore with custodyDays := 800 } : Act).a1_45b s45b_a).established == false ∧
    (({ restore with lossTotalDays := 0 } : Act).a1_45b s45b_a).established == false ∧
    (({ restore with noFurtherOffences := .no } : Act).a1_45b s45b_a).established == false ∧
    (({ restore with lostUnderSection45 := .no } : Act).a1_45b s45b_a).established == false ∧
    (restore.a2_45b s45b_2).established ∧
    (({ restore with custodyDays := 0 } : Act).a2_45b s45b_2).established == false ∧
    (({ restore with inCustodyByOrder := .no } : Act).a2_45b s45b_2).established == false := by
  decide +kernel

theorem aufklaerungshilfe_needs_a_raised_minimum_a_disclosure_and_no_opened_main_proceedings :
    cooperate.threat46b.established ∧
    ({ cooperate with range := {} } : Act).threat46b.established == false ∧
    ({ cooperate with range := {}, aggravatedMinMonths := 24 } : Act).threat46b.established ∧
    ({ cooperate with range := { life := true } } : Act).threat46b.established ∧
    ({ cooperate with range := { minMonths := 60, maxMonths := 300 } } : Act).threat46b.established == false ∧
    (cooperate.prereq46b s46b_m).established ∧
    (({ cooperate with uncovered := .no } : Act).prereq46b s46b_m).established ∧
    (({ cooperate with uncovered := .no, stillPreventable := .no } : Act).prereq46b s46b_m).established == false ∧
    (({ cooperate with voluntary := .no } : Act).prereq46b s46b_m).established == false ∧
    (({ cooperate with participant := .yes } : Act).prereq46b s46b_m).established ∧
    (({ cooperate with participant := .yes, toAuthorityInTime := .no } : Act).prereq46b s46b_m).established == false ∧
    (({ cooperate with participant := .yes, beyondOwn := .yes, toAuthorityInTime := .no } : Act).prereq46b s46b_m).established ∧
    (({ cooperate with participant := .unknown } : Act).participantRule s46b_p).established == false ∧
    (({ cooperate with openingResolved := .yes, openingDay := 10, disclosureDay := 20 } : Act).barred46b s46b_3).established ∧
    (({ cooperate with openingResolved := .yes, openingDay := 10, disclosureDay := 20 } : Act).prereq46b s46b_m).established == false ∧
    (({ cooperate with openingResolved := .yes, openingDay := 20, disclosureDay := 10 } : Act).prereq46b s46b_m).established ∧
    (({ cooperate with openingResolved := .unknown } : Act).prereq46b s46b_m).established == false ∧
    (cooperate.barred46b s46b_3).established == false ∧
    (cooperate.forgo46b s46b_d).established ∧
    (({ cooperate with forfeitedMonths := some 36 } : Act).forgo46b s46b_d).established ∧
    (({ cooperate with forfeitedMonths := some 37 } : Act).forgo46b s46b_d).established == false ∧
    (({ cooperate with forfeitedMonths := none } : Act).forgo46b s46b_d).established == false ∧
    (({ cooperate with termOnly := .no } : Act).forgo46b s46b_d).established == false ∧
    (cooperate.a2n1_46b s46b_2n1).established ∧
    (({ cooperate with consideredNr1 := .no } : Act).a2n1_46b s46b_2n1).established == false ∧
    (({ cooperate with consideredNr2 := .unknown } : Act).a2n2_46b s46b_2n2).established == false ∧
    mandatory cooperate.base46b == ({ minMonths := 24, maxMonths := 135 } : Range) ∧
    mandatory ({ cooperate with range := { life := true } } : Act).base46b == ({ minMonths := 24, maxMonths := 135 } : Range) := by
  decide +kernel

theorem auflagen_weisungen_and_bewaehrungshilfe_need_the_suspension_and_their_own_conditions :
    (probation.a1s1_56b s56b_1a).established ∧
    (({ probation with suspended := .no } : Act).a1s1_56b s56b_1a).established == false ∧
    (({ probation with suspended := .unknown } : Act).a1s1_56b s56b_1a).established == false ∧
    (({ probation with servesAtonement := .no } : Act).a1s1_56b s56b_1a).established == false ∧
    (probation.a2n1_56b s56b_2n1).established ∧
    (({ probation with damageCaused := .no } : Act).a2n1_56b s56b_2n1).established == false ∧
    (({ probation with fitsPerson := .no } : Act).a2n2_56b s56b_2n2).established == false ∧
    (probation.a2s2_56b s56b_2b).established ∧
    (({ probation with impedesReparation := .yes } : Act).a2s2_56b s56b_2b).established == false ∧
    (({ probation with impedesReparation := .unknown } : Act).a2s2_56b s56b_2b).established == false ∧
    (probation.a3_56b s56b_3).established ∧
    (({ probation with offerExpected := .no } : Act).a3_56b s56b_3).established == false ∧
    (({ probation with offerAdequate := .no } : Act).a3_56b s56b_3).established == false ∧
    (({ probation with offerGiven := .no } : Act).a3_56b s56b_3).established == false ∧
    (probation.help s56c_1a).established ∧
    (({ probation with needsHelp := .no } : Act).help s56c_1a).established == false ∧
    (probation.a2n3_56c s56c_2n3).established ∧
    (({ probation with occasionPerson := .no } : Act).a2n3_56c s56c_2n3).established == false ∧
    (({ probation with occasionObject := .no } : Act).a2n4_56c s56c_2n4).established == false ∧
    (({ probation with maintenanceDuty := .no } : Act).a2n5_56c s56c_2n5).established == false ∧
    (({ probation with therapyNeeded := .no } : Act).a2n6_56c s56c_2n6).established == false ∧
    (probation.a3n1_56c s56c_3n1).established ∧
    (({ probation with surgery := .no, withdrawalCure := .yes } : Act).a3n1_56c s56c_3n1).established ∧
    (({ probation with surgery := .no } : Act).a3n1_56c s56c_3n1).established == false ∧
    (({ probation with consent := .no } : Act).a3n1_56c s56c_3n1).established == false ∧
    (({ probation with consent := .no } : Act).a3n2_56c s56c_3n2).established == false ∧
    (({ probation with placement := .no } : Act).a3n2_56c s56c_3n2).established == false ∧
    (probation.a4_56c s56c_4).established ∧
    (({ probation with promisesExpected := .no } : Act).a4_56c s56c_4).established == false ∧
    (probation.a1_56d s56d_1).established ∧
    (({ probation with supervisionMonths := some 36 } : Act).a1_56d s56d_1).established ∧
    (({ probation with supervisionMonths := some 37 } : Act).a1_56d s56d_1).established == false ∧
    (({ probation with supervisionMonths := some 0 } : Act).a1_56d s56d_1).established == false ∧
    (({ probation with supervisionMonths := none } : Act).a1_56d s56d_1).established == false ∧
    (({ probation with supervisionIndicated := .no } : Act).a1_56d s56d_1).established == false ∧
    (({ probation with suspendedMonths := 10 } : Act).a2_56d s56d_2).established ∧
    (({ probation with suspendedMonths := 9 } : Act).a2_56d s56d_2).established == false ∧
    (({ probation with ageYears := some 26 } : Act).a2_56d s56d_2).established ∧
    (({ probation with ageYears := some 27 } : Act).a2_56d s56d_2).established == false ∧
    (({ probation with ageYears := none } : Act).a2_56d s56d_2).established == false ∧
    (probation.a3c_56d s56d_3c).established ∧
    (({ probation with grossBreach := .no, persistentBreach := .yes } : Act).a3c_56d s56d_3c).established ∧
    (({ probation with grossBreach := .no } : Act).a3c_56d s56d_3c).established == false ∧
    (({ probation with supervised := .no } : Act).a3c_56d s56d_3c).established == false ∧
    (({ probation with appointedByCourt := .no } : Act).a4a_56d s56d_4a).established == false ∧
    (probation.a5_56d s56d_5).established ∧
    (({ probation with volunteer := .no } : Act).a5_56d s56d_5).established == false ∧
    (probation.a1_56e s56e).established ∧
    (({ probation with decision56c := .no } : Act).a1_56e s56e).established == false ∧
    (({ probation with subsequent := .no } : Act).a1_56e s56e).established == false := by
  decide +kernel

theorem widerruf_needs_a_ground_in_the_probation_period_and_the_extension_stays_within_half :
    (revocation.n1_56f s56f_1n1).established ∧
    (({ revocation with offenceDay := some 100 } : Act).n1_56f s56f_1n1).established ∧
    (({ revocation with offenceDay := some 99 } : Act).n1_56f s56f_1n1).established == false ∧
    (({ revocation with offenceDay := some 1001 } : Act).n1_56f s56f_1n1).established == false ∧
    (({ revocation with offenceDay := none } : Act).n1_56f s56f_1n1).established == false ∧
    (({ revocation with expectationFailed := .no } : Act).n1_56f s56f_1n1).established == false ∧
    (revocation.n2_56f s56f_1n2).established ∧
    (({ revocation with directionBreachGross := .no, evadesSupervision := .yes } : Act).n2_56f s56f_1n2).established ∧
    (({ revocation with directionBreachGross := .no } : Act).n2_56f s56f_1n2).established == false ∧
    (({ revocation with concernReoffending := .no } : Act).n2_56f s56f_1n2).established == false ∧
    (revocation.n3_56f s56f_1n3).established ∧
    (({ revocation with conditionBreachGross := .no } : Act).n3_56f s56f_1n3).established == false ∧
    (revocation.ground_56f s56f_1a).established ∧
    (({ revocation with offenceDay := none, directionBreachGross := .no, conditionBreachGross := .no } : Act).ground_56f s56f_1a).established == false ∧
    (({ revocation with offenceDay := some 80 } : Act).a1s2_56f s56f_1b).established ∧
    (({ revocation with offenceDay := some 80 } : Act).n1_56f s56f_1n1).established == false ∧
    (({ revocation with offenceDay := some 700 } : Act).a1s2_56f s56f_1b).established == false ∧
    (({ revocation with offenceDay := some 700, jointSentence := .yes, includedDecisionDay := 650, jointFinalityDay := 800 } : Act).a1s2_56f s56f_1b).established ∧
    (({ revocation with offenceDay := some 700, jointSentence := .yes, includedDecisionDay := 750, jointFinalityDay := 800 } : Act).a1s2_56f s56f_1b).established == false ∧
    (({ revocation with expectationFailed := .no } : Act).a1s2_56f s56f_1b).established == false ∧
    (revocation.a2a_56f s56f_2a).established ∧
    (({ revocation with sufficesMore := .no, sufficesExtension := .no } : Act).a2a_56f s56f_2a).established == false ∧
    (revocation.a2b_56f s56f_2b).established ∧
    (({ revocation with extensionMonths := some 18 } : Act).a2b_56f s56f_2b).established ∧
    (({ revocation with extensionMonths := some 19 } : Act).a2b_56f s56f_2b).established == false ∧
    (({ revocation with extensionMonths := none } : Act).a2b_56f s56f_2b).established == false ∧
    (({ revocation with initialProbationMonths := 0 } : Act).a2b_56f s56f_2b).established == false ∧
    (({ revocation with sufficesExtension := .no } : Act).a2b_56f s56f_2b).established == false ∧
    (revocation.a3b_56f s56f_3b).established ∧
    (({ revocation with revoked := .no } : Act).a3b_56f s56f_3b).established == false ∧
    (({ revocation with performedOnConditions := .no, performedOnOffers := .yes } : Act).a3b_56f s56f_3b).established ∧
    (({ revocation with performedOnConditions := .no } : Act).a3b_56f s56f_3b).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Die tatsächlichen Voraussetzungen, Prognosen, Ermessenserwägungen, Einwilligungen und Zeitpunkte sind festgestellt; Strafrahmen, Fristen und Höchstmaße werden nachgerechnet."]⟩
def cases : List PackageCase := [
  demo "39-short-term" "Drei Monate und zwei Wochen werden nach Wochen und Monaten bemessen." units,
  demo "39-long-term" "Zwei Jahre und sechs Monate werden nach Monaten und Jahren bemessen." ({ base with termYears := 2, termMonths := 6 } : Act),
  demo "39-days" "Drei Tage über die vollen Wochen hinaus sind nicht zulässig." ({ units with termDays := 3 } : Act),
  demo "39-weeks-over-a-year" "Wochen sind bei einer Strafe über einem Jahr nicht zulässig." ({ base with termYears := 2, termMonths := 6, termWeeks := 1 } : Act),
  demo "41-enrichment" "Der Täter hat sich bereichert; Geldstrafe neben Freiheitsstrafe." enrich,
  demo "41-attempt" "Der Täter hat versucht, sich zu bereichern." ({ enrich with enriched := .no, triedEnrich := .yes } : Act),
  demo "41-no-prison" "Es wird keine Freiheitsstrafe verhängt." ({ enrich with prisonImposed := .no } : Act),
  demo "41-fine-cumulative" "Die Geldstrafe ist ohnehin neben der Freiheitsstrafe angedroht." ({ enrich with fineNotCumulative := .no } : Act),
  demo "41-no-enrichment" "Der Täter hat sich nicht bereichert." ({ enrich with enriched := .no } : Act),
  demo "45-felony" "Verbrechen mit 18 Monaten Freiheitsstrafe." loss,
  demo "45-short-sentence" "Freiheitsstrafe von elf Monaten genügt nicht." ({ loss with sentenceMonths := 11 } : Act),
  demo "45-denial-too-long" "Aberkennung für sechs Jahre überschreitet die Grenze." ({ loss with denyYears := some 6, denyVoteYears := some 1 } : Act),
  demo "45-law-otherwise" "Das Gesetz bestimmt für die Wahlrechte etwas anderes." ({ loss with lawOtherwise := .yes, lawProvidesCapacities := .no } : Act),
  demo "45a-timing" "Rechtskraft, Verbüßung, Maßregel und Bewährungszeit." timing,
  demo "45a-not-final" "Das Urteil ist nicht rechtskräftig." ({ timing with judgmentFinal := .no } : Act),
  demo "45a-remitted" "Die Strafe ist erlassen." ({ timing with served := .no, remitted := .yes } : Act),
  demo "45a-no-measure" "Es ist keine Maßregel angeordnet." ({ timing with measureOrdered := .no } : Act),
  demo "45a-not-suspended" "Die Vollstreckung war nicht ausgesetzt." ({ timing with suspendedByProbation := .no } : Act),
  demo "45b-restoration" "Hälfte der Zeit ohne Verwahrung abgelaufen, günstige Prognose." restore,
  demo "45b-too-early" "Die Hälfte der Zeit ist noch nicht abgelaufen." ({ restore with lossRunDays := 599 } : Act),
  demo "45b-custody-not-counted" "Die Verwahrungszeit wird nicht mitgezählt." ({ restore with custodyDays := 400 } : Act),
  demo "45b-bad-prognosis" "Weitere vorsätzliche Straftaten sind zu erwarten." ({ restore with noFurtherOffences := .no } : Act),
  demo "46b-disclosure" "Aufklärungshilfe führt zur Aufdeckung einer Tat." cooperate,
  demo "46b-prevention" "Rechtzeitiges Offenbaren verhindert eine Tat." ({ cooperate with uncovered := .no } : Act),
  demo "46b-participant-beyond" "Der Beteiligte geht über den eigenen Tatbeitrag hinaus." ({ cooperate with participant := .yes, beyondOwn := .yes } : Act),
  demo "46b-participant-not-beyond" "Der Beteiligte bleibt bei seinem eigenen Tatbeitrag." ({ cooperate with participant := .yes, toAuthorityInTime := .no } : Act),
  demo "46b-life" "Allein angedrohte lebenslange Freiheitsstrafe wird durch zehn Jahre ersetzt." ({ cooperate with range := { life := true } } : Act),
  demo "46b-aggravated-minimum" "Die Schärfung für besonders schwere Fälle erhöht das Mindestmaß." ({ cooperate with range := {}, aggravatedMinMonths := 24 } : Act),
  demo "46b-low-minimum" "Das Mindestmaß ist nicht erhöht." ({ cooperate with range := {} } : Act),
  demo "46b-after-opening" "Das Wissen wird erst nach Eröffnung des Hauptverfahrens offenbart." ({ cooperate with openingResolved := .yes, openingDay := 10, disclosureDay := 20 } : Act),
  demo "46b-before-opening" "Das Wissen wird vor Eröffnung des Hauptverfahrens offenbart." ({ cooperate with openingResolved := .yes, openingDay := 20, disclosureDay := 10 } : Act),
  demo "46b-long-sentence" "Der Täter hat mehr als drei Jahre verwirkt." ({ cooperate with forfeitedMonths := some 48 } : Act),
  demo "46b-not-voluntary" "Der Täter handelt nicht freiwillig." ({ cooperate with voluntary := .no } : Act),
  demo "50-once" "Der Umstand wird einmal berücksichtigt." once,
  demo "50-twice" "Der Umstand wird doppelt berücksichtigt." ({ once with timesCounted := some 2 } : Act),
  demo "56-probation" "Auflagen, Weisungen, Bewährungshilfe und nachträgliche Entscheidung." probation,
  demo "56-no-suspension" "Die Strafe wird nicht ausgesetzt." ({ probation with suspended := .no } : Act),
  demo "56b-reparation-impeded" "Die Auflage steht der Wiedergutmachung entgegen." ({ probation with impedesReparation := .yes } : Act),
  demo "56b-offer-not-expected" "Die Erfüllung des Anerbietens ist nicht zu erwarten." ({ probation with offerExpected := .no } : Act),
  demo "56c-no-help-needed" "Der Verurteilte bedarf keiner Hilfe." ({ probation with needsHelp := .no } : Act),
  demo "56c-no-consent" "Die Einwilligung fehlt." ({ probation with consent := .no } : Act),
  demo "56c-withdrawal" "Entziehungskur mit Einwilligung." ({ probation with surgery := .no, withdrawalCure := .yes } : Act),
  demo "56d-too-old" "Die verurteilte Person ist 27 Jahre alt." ({ probation with ageYears := some 27 } : Act),
  demo "56d-short-sentence" "Die ausgesetzte Strafe beträgt neun Monate." ({ probation with suspendedMonths := 9 } : Act),
  demo "56d-too-long" "Die Unterstellung überschreitet die Bewährungszeit." ({ probation with supervisionMonths := some 40 } : Act),
  demo "56d-persistent-breach" "Beharrlicher Verstoß wird mitgeteilt." ({ probation with grossBreach := .no, persistentBreach := .yes } : Act),
  demo "56d-no-supervision" "Es besteht keine Unterstellung." ({ probation with supervised := .no } : Act),
  demo "56e-not-subsequent" "Die Entscheidung ist nicht nachträglich." ({ probation with subsequent := .no } : Act),
  demo "56f-revocation" "Straftat in der Bewährungszeit, Verstöße, Absehen vom Widerruf." revocation,
  demo "56f-before-probation" "Die Tat liegt vor der Rechtskraft der Aussetzung." ({ revocation with offenceDay := some 80 } : Act),
  demo "56f-joint-sentence" "Die Tat liegt vor der Rechtskraft der Gesamtstrafe." ({ revocation with offenceDay := some 700, jointSentence := .yes, includedDecisionDay := 650, jointFinalityDay := 800 } : Act),
  demo "56f-evasion" "Der Verurteilte entzieht sich beharrlich der Aufsicht." ({ revocation with directionBreachGross := .no, evadesSupervision := .yes } : Act),
  demo "56f-no-ground" "Kein Widerrufsgrund." ({ revocation with offenceDay := none, directionBreachGross := .no, conditionBreachGross := .no } : Act),
  demo "56f-extension-too-long" "Die Verlängerung überschreitet die Hälfte der Bewährungszeit." ({ revocation with extensionMonths := some 19 } : Act),
  demo "56f-credit-offers" "Anrechnung von Leistungen auf Anerbieten." ({ revocation with performedOnConditions := .no, performedOnOffers := .yes } : Act),
  demo "56f-not-revoked" "Die Aussetzung wird nicht widerrufen." ({ revocation with revoked := .no } : Act)
]

end Examples

def package : Package := ⟨"consequences-two",
  "Bemessung, Nebenstrafen, Aufklärungshilfe, Auflagen, Weisungen und Widerruf der Strafaussetzung nach §§ 39 bis 56f StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ConsequencesTwo
