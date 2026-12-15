import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ConsequencesFive

open BGB (Branch Package PackageCase)

abbrev s56g_1s1 := "stgb.56g.1.1.court-remits-the-sentence-after-the-probation-period-unless-it-revokes"
abbrev s56g_1s2 := "stgb.56g.1.2.section-56f-paragraph-3-sentence-1-applies-to-the-remission"
abbrev s56g_2s1 := "stgb.56g.2.1.court-may-revoke-the-remission-after-six-months-for-an-intentional-offence"
abbrev s56g_2s2 := "stgb.56g.2.2.revocation-only-within-one-year-and-six-months"
abbrev s56g_2s3 := "stgb.56g.2.3.section-56f-paragraph-1-sentence-2-and-paragraph-3-apply-accordingly"
abbrev s57b_s1 := "stgb.57b.1.life-aggregate-sentence-severity-of-guilt-assessed-jointly"
abbrev s58_1s1 := "stgb.58.1.1.aggregate-sentence-is-decisive-for-the-suspension"
abbrev s58_2s1 := "stgb.58.2.1.minimum-of-the-new-probation-period-is-reduced-but-not-below-one-year"
abbrev s58_2s2 := "stgb.58.2.2.section-56f-paragraph-3-applies-if-the-aggregate-sentence-is-not-suspended"
abbrev s59a_1s1 := "stgb.59a.1.1.court-fixes-the-length-of-the-probation-period-of-the-warning"
abbrev s59a_1s2 := "stgb.59a.1.2.probation-period-of-the-warning-between-one-and-two-years"
abbrev s59a_2s1 := "stgb.59a.2.1.court-may-direct-the-warned-person-in-the-listed-ways"
abbrev s59a_2s1n1 := "stgb.59a.2.1.1.direction-to-seek-reconciliation-or-make-good-the-damage"
abbrev s59a_2s1n2 := "stgb.59a.2.1.2.direction-to-meet-maintenance-obligations"
abbrev s59a_2s1n3 := "stgb.59a.2.1.3.direction-to-pay-a-sum-to-a-charity-or-the-treasury"
abbrev s59a_2s1n4 := "stgb.59a.2.1.4.direction-to-perform-community-service"
abbrev s59a_2s1n5 := "stgb.59a.2.1.5.direction-to-undergo-outpatient-treatment-or-therapy"
abbrev s59a_2s1n6 := "stgb.59a.2.1.6.direction-to-attend-a-social-training-course"
abbrev s59a_2s1n7 := "stgb.59a.2.1.7.direction-to-attend-traffic-instruction"
abbrev s59a_2s2 := "stgb.59a.2.2.court-may-give-further-directions-if-the-warned-person-needs-the-help"
abbrev s59a_2s3 := "stgb.59a.2.3.no-unreasonable-demands-and-no-disproportion-to-the-offence"
abbrev s59a_2s4 := "stgb.59a.2.4.sections-56c-paragraphs-3-and-4-and-56e-apply-accordingly"
abbrev s59b_1s1 := "stgb.59b.1.1.section-56f-applies-to-the-conviction-to-the-reserved-sentence"
abbrev s59b_2s1 := "stgb.59b.2.1.court-finds-that-the-warning-suffices-after-the-probation-period"
abbrev s59c_1s1 := "stgb.59c.1.1.sections-53-to-55-apply-accordingly-to-several-offences"
abbrev s59c_2s1 := "stgb.59c.2.1.aggregate-sentence-rules-apply-after-a-later-conviction"
abbrev s66b_s1 := "stgb.66b.1.court-may-subsequently-order-preventive-detention-after-a-declaration-of-completion"
abbrev s66b_s1n1 := "stgb.66b.1.1.previous-order-for-several-listed-offences-or-an-earlier-sentence-or-placement"
abbrev s66b_s1n2 := "stgb.66b.1.2.overall-assessment-shows-a-high-probability-of-serious-offences"
abbrev s66b_s2 := "stgb.66b.2.the-same-applies-if-a-sentence-still-has-to-be-served"
abbrev s67a_1s1 := "stgb.67a.1.1.court-may-transfer-between-hospital-and-addiction-treatment"
abbrev s67a_2s1 := "stgb.67a.2.1.court-may-also-transfer-a-person-in-preventive-detention"
abbrev s67a_2s2 := "stgb.67a.2.2.transfer-also-possible-from-prison-if-treatment-is-indicated"
abbrev s67a_3s1 := "stgb.67a.3.1.court-may-change-or-revoke-a-transfer-decision-if-resocialisation-is-better-served"
abbrev s67a_3s2 := "stgb.67a.3.2.court-may-revoke-a-transfer-under-paragraph-2-if-no-success-can-be-achieved"
abbrev s67a_4s1 := "stgb.67a.4.1.time-limits-follow-the-placement-ordered-in-the-judgment"
abbrev s67a_4s2 := "stgb.67a.4.2.court-reviews-at-least-yearly-before-the-placement-begins"
abbrev s67b_1s1 := "stgb.67b.1.1.court-suspends-the-placement-at-the-same-time-if-special-circumstances-justify-it"
abbrev s67b_1s2 := "stgb.67b.1.2.no-suspension-if-an-unsuspended-sentence-is-still-to-be-served"
abbrev s67b_2s1 := "stgb.67b.2.1.supervision-of-conduct-begins-with-the-suspension"
abbrev s67c_1s1 := "stgb.67c.1.1.court-suspends-the-placement-after-the-review-before-the-end-of-the-sentence"
abbrev s67c_1s1n1 := "stgb.67c.1.1.1.the-purpose-of-the-measure-no-longer-requires-the-placement"
abbrev s67c_1s1n2 := "stgb.67c.1.1.2.preventive-detention-would-be-disproportionate-because-care-was-not-offered"
abbrev s67c_1s2 := "stgb.67c.1.2.no-review-if-the-order-was-made-less-than-a-year-before-the-end"
abbrev s67c_2s1 := "stgb.67c.2.1.placement-may-only-be-enforced-if-the-court-orders-it-after-three-years"
abbrev s67c_2s2 := "stgb.67c.2.2.time-of-custody-by-official-order-is-not-counted"
abbrev s67c_2s3 := "stgb.67c.2.3.court-orders-enforcement-if-the-purpose-still-requires-the-placement"
abbrev s67c_2s4 := "stgb.67c.2.4.court-suspends-if-special-circumstances-justify-the-expectation"
abbrev s67c_2s5 := "stgb.67c.2.5.court-declares-the-measure-completed-if-the-purpose-is-achieved"
abbrev s67e_1s1 := "stgb.67e.1.1.court-may-review-the-placement-at-any-time"
abbrev s67e_1s2 := "stgb.67e.1.2.court-must-review-before-the-time-limits-expire"
abbrev s67e_2s1 := "stgb.67e.2.1.time-limits-six-months-one-year-one-year-and-nine-months-after-ten-years"
abbrev s67e_3s1 := "stgb.67e.3.1.court-may-shorten-the-time-limits"
abbrev s67e_3s2 := "stgb.67e.3.2.court-may-fix-periods-during-which-a-motion-is-inadmissible"
abbrev s67e_4s1 := "stgb.67e.4.1.time-limits-run-from-the-start-of-the-placement"
abbrev s67e_4s2 := "stgb.67e.4.2.time-limits-restart-with-the-refusal"
abbrev s67f_s1 := "stgb.67f.1.earlier-order-of-addiction-treatment-is-completed"
abbrev s67g_1s1 := "stgb.67g.1.1.court-revokes-the-suspension-if-the-listed-grounds-exist"
abbrev s67g_1s1n1 := "stgb.67g.1.1.1.revocation-ground-offence-during-supervision"
abbrev s67g_1s1n2 := "stgb.67g.1.1.2.revocation-ground-gross-or-persistent-breach-of-directions"
abbrev s67g_1s1n3 := "stgb.67g.1.1.3.revocation-ground-persistent-evasion-of-supervision"
abbrev s67g_1s2 := "stgb.67g.1.2.ground-arising-before-the-start-of-supervision-counts-too"
abbrev s67g_2s1 := "stgb.67g.2.1.court-revokes-if-offences-are-to-be-expected-from-the-condition"
abbrev s67g_3s1 := "stgb.67g.3.1.court-revokes-if-later-known-circumstances-would-have-refused-the-suspension"
abbrev s67g_4s1 := "stgb.67g.4.1.placement-before-and-after-revocation-within-the-statutory-maximum"
abbrev s67g_5s1 := "stgb.67g.5.1.measure-is-completed-with-the-end-of-supervision-without-revocation"
abbrev s67g_6s1 := "stgb.67g.6.1.performances-to-meet-directions-are-not-refunded"
abbrev s67h_1s1 := "stgb.67h.1.1.court-may-reinstate-the-suspended-placement-for-up-to-three-months"
abbrev s67h_1s2 := "stgb.67h.1.2.measure-may-be-repeated-or-extended-up-to-six-months-in-total"
abbrev s67h_1s3 := "stgb.67h.1.3.section-67g-paragraph-4-applies-accordingly"
abbrev s67h_2s1 := "stgb.67h.2.1.court-ends-the-measure-early-if-its-purpose-is-achieved"

structure Act where
  actor : String
  -- § 56g
  suspended : Evidence := .unknown
  revoked : Evidence := .unknown
  probationMonths : Nat := 0
  elapsedMonths : Nat := 0
  remitted : Evidence := .unknown
  performances : Evidence := .unknown
  inProbation : Evidence := .unknown
  intentional : Evidence := .unknown
  convicted : Evidence := .unknown
  sentenceMonths : Nat := 0
  remRevoked : Evidence := .unknown
  sinceExpiryMonths : Nat := 0
  sinceFinalMonths : Nat := 0
  -- § 57b
  lifeAggregate : Evidence := .unknown
  severityAssessed : Evidence := .unknown
  jointAssessment : Evidence := .unknown
  -- § 58
  offences : Nat := 0
  aggregateMonths : Nat := 0
  decisiveMonths : Nat := 0
  case55 : Evidence := .unknown
  earlierSuspended : Evidence := .unknown
  aggSuspended : Evidence := .unknown
  normalMin : Nat := 0
  expiredProbation : Nat := 0
  reducedMin : Nat := 0
  -- §§ 59a bis 59c
  warned : Evidence := .unknown
  warnMonths : Nat := 0
  i1 : Evidence := .unknown
  i2 : Evidence := .unknown
  i3 : Evidence := .unknown
  i4 : Evidence := .unknown
  i5 : Evidence := .unknown
  i6 : Evidence := .unknown
  i7 : Evidence := .unknown
  otherDirection : Evidence := .unknown
  needsHelp : Evidence := .unknown
  unreasonable : Evidence := .unknown
  disproportionate : Evidence := .unknown
  ref56 : Evidence := .unknown
  reservedConviction : Evidence := .unknown
  warnElapsed : Nat := 0
  laterConviction : Evidence := .unknown
  beforeWarning : Evidence := .unknown
  -- § 66b
  erledigt : Evidence := .unknown
  stateAbsent : Evidence := .unknown
  catalogOffences : Nat := 0
  priorOffences : Nat := 0
  priorSentenceMonths : Nat := 0
  priorPlacement : Evidence := .unknown
  prognosis : Evidence := .unknown
  sentenceRemaining : Evidence := .unknown
  -- § 67a
  p63 : Evidence := .unknown
  p64 : Evidence := .unknown
  resocBetter : Evidence := .unknown
  svOrdered : Evidence := .unknown
  svReserved : Evidence := .unknown
  inPrison : Evidence := .unknown
  treatmentIndicated : Evidence := .unknown
  decisionExists : Evidence := .unknown
  transfer2 : Evidence := .unknown
  laterBetter : Evidence := .unknown
  noSuccess : Evidence := .unknown
  appliedReviewMonths : Nat := 0
  judgmentReviewMonths : Nat := 0
  sinceCheckMonths : Nat := 0
  notStarted : Evidence := .unknown
  -- § 67b
  specialCircumstances : Evidence := .unknown
  simultaneous : Evidence := .unknown
  sentenceSuspended : Evidence := .unknown
  suspensionOrdered : Evidence := .unknown
  -- § 67c
  sentenceFirst : Evidence := .unknown
  reviewDue : Evidence := .unknown
  purposeNotRequired : Evidence := .unknown
  careMissing : Evidence := .unknown
  firstInstance : Evidence := .unknown
  svMonthsBeforeEnd : Nat := 0
  sinceOrderFinal : Nat := 0
  custodyMonths : Nat := 0
  countedMonths : Nat := 0
  started : Evidence := .unknown
  case67c1 : Evidence := .unknown
  case67b : Evidence := .unknown
  purposeRequires : Evidence := .unknown
  purposeAchieved : Evidence := .unknown
  -- § 67e
  ongoing : Evidence := .unknown
  kindCode : Nat := 0
  executedYears : Nat := 0
  deadlineMonths : Nat := 0
  reviewAtMonths : Nat := 0
  setMonths : Nat := 0
  blockMonths : Nat := 0
  deadlineStartDay : Nat := 0
  placementStartDay : Nat := 0
  refused : Evidence := .unknown
  refusalDay : Nat := 0
  restartDay : Nat := 0
  -- § 67f
  newAddiction : Evidence := .unknown
  earlierAddiction : Evidence := .unknown
  -- § 67g
  supSusp : Evidence := .unknown
  crime : Evidence := .unknown
  grossViolation : Evidence := .unknown
  persistentViolation : Evidence := .unknown
  evades : Evidence := .unknown
  crimeBetween : Evidence := .unknown
  futureCrimes : Evidence := .unknown
  laterKnown : Evidence := .unknown
  beforeMonths : Nat := 0
  afterMonths : Nat := 0
  maxMonths : Nat := 0
  revokedMeasure : Evidence := .unknown
  supervisionEnded : Evidence := .unknown
  refunded : Evidence := .unknown
  -- § 67h
  duringSupervision : Evidence := .unknown
  deterioration : Evidence := .unknown
  relapse : Evidence := .unknown
  necessary : Evidence := .unknown
  measureMonths : Nat := 0
  totalMonths : Nat := 0
  repeated : Evidence := .unknown
  measurePurpose : Evidence := .unknown
  measureElapsed : Nat := 0
  measureOrdered : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-! ## §§ 56g, 57b, 58 -/

def Act.fin56g (h : Act) (s : String) : Guard := .all [
  f "Die Strafaussetzung zur Bewährung ist angeordnet" h.suspended s,
  .neg (f "Das Gericht widerruft die Strafaussetzung" h.revoked s),
  .check "Die Bewährungszeit ist abgelaufen" (h.probationMonths ≤ h.elapsedMonths)]
def Act.p56g_1s1 (h : Act) (s : String) : Guard := h.fin56g s
def Act.p56g_1s2 (h : Act) (s : String) : Guard := .all [h.fin56g s,
  f "Der Verurteilte hat Leistungen zur Erfüllung von Auflagen oder Weisungen erbracht" h.performances s]
def Act.rev56g (h : Act) (s : String) : Guard := .all [
  f "Die Strafe ist nach Ablauf der Bewährungszeit erlassen" h.remitted s,
  f "Die Straftat ist in der Bewährungszeit begangen" h.inProbation s,
  f "Die Straftat ist vorsätzlich" h.intentional s,
  f "Der Verurteilte wird wegen der Straftat verurteilt" h.convicted s,
  .check "Die Freiheitsstrafe beträgt mindestens sechs Monate" (6 ≤ h.sentenceMonths)]
def Act.p56g_2s1 (h : Act) (s : String) : Guard := h.rev56g s
def Act.p56g_2s2 (h : Act) (s : String) : Guard := .all [
  f "Der Straferlass wird widerrufen" h.remRevoked s,
  .check "Seit Ablauf der Bewährungszeit ist höchstens ein Jahr vergangen" (h.sinceExpiryMonths ≤ 12),
  .check "Seit der Rechtskraft der Verurteilung sind höchstens sechs Monate vergangen" (h.sinceFinalMonths ≤ 6)]
def Act.p56g_2s3 (h : Act) (s : String) : Guard := .all [h.rev56g s,
  f "Der Straferlass wird widerrufen" h.remRevoked s]

def Act.p57b_s1 (h : Act) (s : String) : Guard := .all [
  f "Auf lebenslange Freiheitsstrafe ist als Gesamtstrafe erkannt" h.lifeAggregate s,
  f "Die besondere Schwere der Schuld wird festgestellt" h.severityAssessed s,
  f "Die einzelnen Straftaten werden zusammenfassend gewürdigt" h.jointAssessment s]

def Act.p58_1s1 (h : Act) (s : String) : Guard := .all [
  .check "Mehrere Straftaten sind begangen" (2 ≤ h.offences),
  f "Es geht um die Strafaussetzung nach § 56" h.suspended s,
  .check "Maßgebend ist die Höhe der Gesamtstrafe" (h.decisiveMonths == h.aggregateMonths)]
def Act.base58 (h : Act) (s : String) : Guard := .all [
  f "Es liegt ein Fall des § 55 Abs. 1 vor" h.case55 s,
  f "Die Vollstreckung der früheren Freiheitsstrafe ist ganz oder für den Strafrest zur Bewährung ausgesetzt" h.earlierSuspended s]
def Act.p58_2s1 (h : Act) (s : String) : Guard := .all [h.base58 s,
  f "Auch die Gesamtstrafe wird zur Bewährung ausgesetzt" h.aggSuspended s,
  .check "Das Mindestmaß verkürzt sich um die abgelaufene Bewährungszeit, nicht unter ein Jahr (12 Monate)"
    (h.reducedMin == max 12 (h.normalMin - h.expiredProbation))]
def Act.p58_2s2 (h : Act) (s : String) : Guard := .all [h.base58 s,
  .neg (f "Die Gesamtstrafe wird zur Bewährung ausgesetzt" h.aggSuspended s)]

/-! ## §§ 59a, 59b, 59c -/

def Act.anyDirection (h : Act) (s : String) : Guard := .any [
  f "Ausgleich mit dem Verletzten oder Schadenswiedergutmachung" h.i1 s, f "Unterhaltspflichten" h.i2 s,
  f "Geldbetrag zugunsten einer gemeinnützigen Einrichtung oder der Staatskasse" h.i3 s,
  f "Gemeinnützige Leistungen" h.i4 s, f "Therapieweisung" h.i5 s, f "Sozialer Trainingskurs" h.i6 s,
  f "Verkehrsunterricht" h.i7 s]
def Act.p59a_1s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  .check "Die Dauer der Bewährungszeit ist bestimmt" (0 < h.warnMonths)]
def Act.p59a_1s2 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  .check "Die Bewährungszeit beträgt mindestens ein Jahr" (12 ≤ h.warnMonths),
  .check "Die Bewährungszeit beträgt höchstens zwei Jahre" (h.warnMonths ≤ 24)]
def Act.p59a_2s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s, h.anyDirection s]
def Act.w59a (h : Act) (e : Evidence) (label s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s, f label e s]
def Act.p59a_2s1n1 (h : Act) (s : String) : Guard := h.w59a h.i1 "Der Verwarnte soll sich um Ausgleich oder Wiedergutmachung bemühen" s
def Act.p59a_2s1n2 (h : Act) (s : String) : Guard := h.w59a h.i2 "Der Verwarnte soll seinen Unterhaltspflichten nachkommen" s
def Act.p59a_2s1n3 (h : Act) (s : String) : Guard := h.w59a h.i3 "Der Verwarnte soll einen Geldbetrag zahlen" s
def Act.p59a_2s1n4 (h : Act) (s : String) : Guard := h.w59a h.i4 "Der Verwarnte soll gemeinnützige Leistungen erbringen" s
def Act.p59a_2s1n5 (h : Act) (s : String) : Guard := h.w59a h.i5 "Der Verwarnte soll sich einer ambulanten Behandlung unterziehen" s
def Act.p59a_2s1n6 (h : Act) (s : String) : Guard := h.w59a h.i6 "Der Verwarnte soll an einem sozialen Trainingskurs teilnehmen" s
def Act.p59a_2s1n7 (h : Act) (s : String) : Guard := h.w59a h.i7 "Der Verwarnte soll an einem Verkehrsunterricht teilnehmen" s
def Act.p59a_2s2 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  f "Der Verwarnte bedarf weiterer Weisungen, um keine Straftaten mehr zu begehen" h.needsHelp s,
  f "Es wird eine weitere Weisung erteilt" h.otherDirection s]
def Act.p59a_2s3 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  .any [h.anyDirection s, f "Es wird eine weitere Weisung erteilt" h.otherDirection s],
  .neg (f "An die Lebensführung werden unzumutbare Anforderungen gestellt" h.unreasonable s),
  .neg (f "Die Auflage oder Weisung steht zur Bedeutung der Tat außer Verhältnis" h.disproportionate s)]
def Act.p59a_2s4 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  .any [h.anyDirection s, f "Es wird eine weitere Weisung erteilt" h.otherDirection s],
  f "§ 56c Abs. 3 und 4 oder § 56e kommen in Betracht" h.ref56 s]

def Act.p59b_1s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  f "Der Verwarnte wird zu der vorbehaltenen Strafe verurteilt" h.reservedConviction s]
def Act.p59b_2s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  .neg (f "Der Verwarnte wird zu der vorbehaltenen Strafe verurteilt" h.reservedConviction s),
  .check "Die Bewährungszeit ist abgelaufen" (h.warnMonths ≤ h.warnElapsed)]

def Act.p59c_1s1 (h : Act) (s : String) : Guard := .all [
  .check "Mehrere Straftaten sind begangen" (2 ≤ h.offences),
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s]
def Act.p59c_2s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht verwarnt mit Strafvorbehalt" h.warned s,
  f "Der Verwarnte wird nachträglich zu Strafe verurteilt" h.laterConviction s,
  f "Die Straftat ist vor der Verwarnung begangen" h.beforeWarning s]

/-! ## §§ 66b, 67a, 67b -/

def Act.base66b (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung nach § 63 ist nach § 67d Abs. 6 für erledigt erklärt" h.erledigt s,
  f "Der die Schuldfähigkeit ausschließende oder vermindernde Zustand hat bei der Erledigungsentscheidung nicht bestanden" h.stateAbsent s]
def Act.n66b1 (h : Act) (s : String) : Guard := .any [
  .check "Die Unterbringung nach § 63 ist wegen mehrerer Katalogtaten angeordnet" (2 ≤ h.catalogOffences),
  .all [.check "Der Betroffene hat vor der Tat Katalogtaten begangen" (1 ≤ h.priorOffences),
    .any [.check "Er ist zu mindestens drei Jahren (36 Monaten) Freiheitsstrafe verurteilt worden" (36 ≤ h.priorSentenceMonths),
      f "Er ist schon in einem psychiatrischen Krankenhaus untergebracht worden" h.priorPlacement s]]]
def Act.n66b2 (h : Act) (s : String) : Guard :=
  f "Die Gesamtwürdigung ergibt mit hoher Wahrscheinlichkeit erhebliche Straftaten mit schwerer Schädigung der Opfer" h.prognosis s
def Act.p66b_s1 (h : Act) (s : String) : Guard := .all [h.base66b s, h.n66b1 s, h.n66b2 s]
def Act.p66b_s1n1 (h : Act) (s : String) : Guard := .all [h.base66b s, h.n66b1 s]
def Act.p66b_s1n2 (h : Act) (s : String) : Guard := .all [h.base66b s, h.n66b2 s]
def Act.p66b_s2 (h : Act) (s : String) : Guard := .all [h.p66b_s1 s,
  f "Im Anschluss ist noch eine daneben angeordnete Freiheitsstrafe zu vollstrecken" h.sentenceRemaining s]

def Act.either67a (h : Act) (s : String) : Guard :=
  .any [f "Unterbringung in einem psychiatrischen Krankenhaus" h.p63 s, f "Unterbringung in einer Entziehungsanstalt" h.p64 s]
def Act.p67a_1s1 (h : Act) (s : String) : Guard := .all [h.either67a s,
  f "Die Resozialisierung wird durch den Vollzug der anderen Maßregel besser gefördert" h.resocBetter s]
def Act.p67a_2s1 (h : Act) (s : String) : Guard := .all [
  f "Gegen die Person ist Sicherungsverwahrung angeordnet" h.svOrdered s,
  f "Die Resozialisierung wird durch den Vollzug der Maßregel besser gefördert" h.resocBetter s]
def Act.p67a_2s2 (h : Act) (s : String) : Guard := .all [
  f "Die Voraussetzungen des Absatzes 1 liegen vor" h.resocBetter s,
  f "Die Person befindet sich noch im Strafvollzug" h.inPrison s,
  .any [f "Die Sicherungsverwahrung ist angeordnet" h.svOrdered s, f "Die Sicherungsverwahrung ist vorbehalten" h.svReserved s],
  f "Die Überweisung ist zur Heilbehandlung oder Entziehungskur angezeigt" h.treatmentIndicated s]
def Act.p67a_3s1 (h : Act) (s : String) : Guard := .all [
  f "Es besteht eine Entscheidung nach Absatz 1 oder 2" h.decisionExists s,
  f "Es ergibt sich nachträglich, dass die Resozialisierung besser gefördert werden kann" h.laterBetter s]
def Act.p67a_3s2 (h : Act) (s : String) : Guard := .all [
  f "Es besteht eine Entscheidung nach Absatz 2" h.transfer2 s,
  f "Es ergibt sich nachträglich, dass mit dem Vollzug kein Erfolg erzielt werden kann" h.noSuccess s]
def Act.p67a_4s1 (h : Act) (s : String) : Guard := .all [
  f "Es besteht eine Überweisungsentscheidung" h.decisionExists s,
  .check "Die angewandte Frist entspricht der Frist der im Urteil angeordneten Unterbringung" (h.appliedReviewMonths == h.judgmentReviewMonths)]
def Act.p67a_4s2 (h : Act) (s : String) : Guard := .all [
  f "Es liegt ein Fall des Absatzes 2 Satz 2 vor" h.transfer2 s,
  f "Die Person befindet sich noch im Strafvollzug" h.inPrison s,
  f "Die Vollstreckung der Unterbringung hat noch nicht begonnen" h.notStarted s,
  .check "Die letzte Prüfung liegt höchstens ein Jahr zurück" (h.sinceCheckMonths ≤ 12)]

def Act.p67b_1s1 (h : Act) (s : String) : Guard := .all [h.either67a s,
  f "Besondere Umstände rechtfertigen die Erwartung, dass der Zweck der Maßregel auch durch die Aussetzung erreicht werden kann" h.specialCircumstances s]
def Act.p67b_1s2 (h : Act) (s : String) : Guard := .all [h.either67a s,
  f "Der Täter hat noch Freiheitsstrafe zu verbüßen" h.sentenceRemaining s,
  f "Die Freiheitsstrafe ist gleichzeitig mit der Maßregel verhängt" h.simultaneous s,
  .neg (f "Die Freiheitsstrafe ist zur Bewährung ausgesetzt" h.sentenceSuspended s)]
def Act.p67b_2s1 (h : Act) (s : String) : Guard :=
  f "Die Vollstreckung der Unterbringung ist zur Bewährung ausgesetzt" h.suspensionOrdered s

/-! ## § 67c -/

def Act.base67c (h : Act) (s : String) : Guard := .all [
  f "Eine Freiheitsstrafe wird vor einer wegen derselben Tat angeordneten Unterbringung vollzogen" h.sentenceFirst s,
  f "Die Prüfung vor dem Ende des Vollzugs der Strafe ist erforderlich" h.reviewDue s]
def Act.n67c1 (h : Act) (s : String) : Guard :=
  f "Der Zweck der Maßregel erfordert die Unterbringung nicht mehr" h.purposeNotRequired s
def Act.n67c2 (h : Act) (s : String) : Guard := .all [
  f "Es ist Sicherungsverwahrung angeordnet" h.svOrdered s,
  f "Dem Täter ist ausreichende Betreuung nicht angeboten worden" h.careMissing s]
def Act.p67c_1s1 (h : Act) (s : String) : Guard := .all [h.base67c s, .any [h.n67c1 s, h.n67c2 s]]
def Act.p67c_1s1n1 (h : Act) (s : String) : Guard := .all [h.base67c s, h.n67c1 s]
def Act.p67c_1s1n2 (h : Act) (s : String) : Guard := .all [h.base67c s, h.n67c2 s]
def Act.p67c_1s2 (h : Act) (s : String) : Guard := .all [h.base67c s,
  f "Es ist Sicherungsverwahrung angeordnet" h.svOrdered s,
  f "Die Anordnung ist im ersten Rechtszug ergangen" h.firstInstance s,
  .check "Die Anordnung liegt weniger als ein Jahr (12 Monate) vor dem Ende des Vollzugs" (h.svMonthsBeforeEnd < 12)]
def Act.open67c2 (h : Act) (s : String) : Guard := .all [
  .check "Seit Rechtskraft sind ohne behördliche Verwahrung drei Jahre (36 Monate) vergangen" (36 ≤ h.sinceOrderFinal - h.custodyMonths),
  .neg (f "Der Vollzug der Unterbringung hat begonnen" h.started s),
  .neg (f "Es liegt ein Fall des Absatzes 1 vor" h.case67c1 s),
  .neg (f "Es liegt ein Fall des § 67b vor" h.case67b s)]
def Act.p67c_2s1 (h : Act) (s : String) : Guard := h.open67c2 s
def Act.p67c_2s2 (h : Act) (s : String) : Guard := .all [
  .check "Es liegt eine behördliche Verwahrung vor" (0 < h.custodyMonths),
  .check "Die Frist ist um die Verwahrungszeit gekürzt gezählt" (h.countedMonths == h.sinceOrderFinal - h.custodyMonths)]
def Act.p67c_2s3 (h : Act) (s : String) : Guard := .all [h.open67c2 s,
  f "Der Zweck der Maßregel erfordert die Unterbringung noch" h.purposeRequires s]
def Act.p67c_2s4 (h : Act) (s : String) : Guard := .all [h.open67c2 s,
  .neg (f "Der Zweck der Maßregel ist erreicht" h.purposeAchieved s),
  f "Besondere Umstände rechtfertigen die Erwartung, dass der Zweck auch durch die Aussetzung erreicht werden kann" h.specialCircumstances s]
def Act.p67c_2s5 (h : Act) (s : String) : Guard := .all [h.open67c2 s,
  f "Der Zweck der Maßregel ist erreicht" h.purposeAchieved s]

/-! ## §§ 67e, 67f -/

def Act.expectedDeadline (h : Act) : Nat :=
  if 10 ≤ h.executedYears then 9 else if h.kindCode == 1 then 6 else 12
def Act.p67e_1s1 (h : Act) (s : String) : Guard :=
  f "Die Unterbringung wird vollstreckt" h.ongoing s
def Act.p67e_1s2 (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung wird vollstreckt" h.ongoing s,
  .check "Die Prüfung erfolgt vor Ablauf der Frist" (h.reviewAtMonths ≤ h.deadlineMonths)]
def Act.p67e_2s1 (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung wird vollstreckt" h.ongoing s,
  .check "Die Art der Unterbringung ist bestimmt (1 Entziehungsanstalt, 2 psychiatrisches Krankenhaus, 3 Sicherungsverwahrung)" (1 ≤ h.kindCode && h.kindCode ≤ 3),
  .check "Die Frist entspricht der gesetzlichen Frist (sechs, zwölf, zwölf, nach zehn Jahren neun Monate)" (h.deadlineMonths == h.expectedDeadline)]
def Act.p67e_3s1 (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung wird vollstreckt" h.ongoing s,
  .check "Die gekürzte Frist ist kürzer als die gesetzliche Frist" (h.setMonths < h.deadlineMonths)]
def Act.p67e_3s2 (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung wird vollstreckt" h.ongoing s,
  .check "Die Sperrfrist für Anträge liegt im Rahmen der gesetzlichen Frist" (h.blockMonths ≤ h.deadlineMonths)]
def Act.p67e_4s1 (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung wird vollstreckt" h.ongoing s,
  .check "Die Frist läuft vom Beginn der Unterbringung an" (h.deadlineStartDay == h.placementStartDay)]
def Act.p67e_4s2 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht lehnt die Aussetzung oder Erledigungserklärung ab" h.refused s,
  .check "Die Frist beginnt mit der Entscheidung von neuem" (h.restartDay == h.refusalDay)]

def Act.p67f_s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht ordnet die Unterbringung in einer Entziehungsanstalt an" h.newAddiction s,
  f "Es besteht eine frühere Anordnung der Maßregel" h.earlierAddiction s]

/-! ## §§ 67g, 67h -/

def Act.base67g (h : Act) (s : String) : Guard := .all [
  f "Die Aussetzung einer Unterbringung besteht" h.supSusp s,
  f "Es ergibt sich daraus, dass der Zweck der Maßregel die Unterbringung erfordert" h.purposeRequires s]
def Act.p67g_1s1 (h : Act) (s : String) : Guard := .all [h.base67g s,
  .any [f "Die Person begeht während der Führungsaufsicht eine rechtswidrige Tat" h.crime s,
        f "Die Person verstößt gegen Weisungen gröblich" h.grossViolation s,
        f "Die Person verstößt gegen Weisungen beharrlich" h.persistentViolation s,
        f "Die Person entzieht sich der Aufsicht und Leitung beharrlich" h.evades s]]
def Act.p67g_1s1n1 (h : Act) (s : String) : Guard := .all [h.base67g s,
  f "Die Person begeht während der Führungsaufsicht eine rechtswidrige Tat" h.crime s]
def Act.p67g_1s1n2 (h : Act) (s : String) : Guard := .all [h.base67g s,
  .any [f "Die Person verstößt gegen Weisungen nach § 68b gröblich" h.grossViolation s,
        f "Die Person verstößt gegen Weisungen nach § 68b beharrlich" h.persistentViolation s]]
def Act.p67g_1s1n3 (h : Act) (s : String) : Guard := .all [h.base67g s,
  f "Die Person entzieht sich der Aufsicht und Leitung beharrlich" h.evades s]
def Act.p67g_1s2 (h : Act) (s : String) : Guard := .all [h.base67g s,
  f "Der Widerrufsgrund ist zwischen der Aussetzungsentscheidung und dem Beginn der Führungsaufsicht entstanden" h.crimeBetween s]
def Act.p67g_2s1 (h : Act) (s : String) : Guard := .all [h.base67g s, h.either67a s,
  f "Von der Person sind infolge ihres Zustands rechtswidrige Taten zu erwarten" h.futureCrimes s]
def Act.p67g_3s1 (h : Act) (s : String) : Guard := .all [h.base67g s,
  f "Dem Gericht werden Umstände bekannt, die zur Versagung der Aussetzung geführt hätten" h.laterKnown s]
def Act.p67g_4s1 (h : Act) (s : String) : Guard := .all [
  f "Das Gericht widerruft die Aussetzung" h.revokedMeasure s,
  .check "Die Dauer vor und nach dem Widerruf übersteigt die Höchstfrist nicht" (h.beforeMonths + h.afterMonths ≤ h.maxMonths)]
def Act.p67g_5s1 (h : Act) (s : String) : Guard := .all [
  f "Die Aussetzung der Unterbringung besteht" h.supSusp s,
  .neg (f "Das Gericht widerruft die Aussetzung" h.revokedMeasure s),
  f "Die Führungsaufsicht ist beendet" h.supervisionEnded s]
def Act.p67g_6s1 (h : Act) (s : String) : Guard := .all [
  f "Die Person hat Leistungen zur Erfüllung von Weisungen erbracht" h.performances s,
  .neg (f "Die Leistungen werden erstattet" h.refunded s)]

def Act.base67h (h : Act) (s : String) : Guard := .all [
  f "Die Unterbringung nach § 63 oder § 64 ist ausgesetzt" h.supSusp s,
  f "Die Führungsaufsicht dauert an" h.duringSupervision s,
  h.either67a s,
  .any [f "Der Zustand hat sich akut verschlechtert" h.deterioration s, f "Es ist ein Rückfall in das Suchtverhalten eingetreten" h.relapse s],
  f "Die Maßnahme ist erforderlich, um einen Widerruf nach § 67g zu vermeiden" h.necessary s]
def Act.p67h_1s1 (h : Act) (s : String) : Guard := .all [h.base67h s,
  .check "Die Maßnahme dauert höchstens drei Monate" (h.measureMonths ≤ 3)]
def Act.p67h_1s2 (h : Act) (s : String) : Guard := .all [h.base67h s,
  f "Die Maßnahme wird erneut angeordnet oder verlängert" h.repeated s,
  .check "Die Dauer der Maßnahme beträgt insgesamt höchstens sechs Monate" (h.totalMonths ≤ 6)]
def Act.p67h_1s3 (h : Act) (s : String) : Guard := .all [h.base67h s,
  .check "Die Dauer der Unterbringung vor und nach dem Widerruf übersteigt die Höchstfrist nicht" (h.beforeMonths + h.afterMonths ≤ h.maxMonths)]
def Act.p67h_2s1 (h : Act) (s : String) : Guard := .all [
  f "Die Maßnahme nach Absatz 1 ist angeordnet" h.measureOrdered s,
  f "Der Zweck der Maßnahme ist erreicht" h.measurePurpose s,
  .check "Die gesetzte Frist ist noch nicht abgelaufen" (h.measureElapsed < h.measureMonths)]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-56g-1s1" s56g_1s1 "Das Gericht erlässt die Strafe" (h.p56g_1s1 s56g_1s1),
   b "stgb-56g-1s2" s56g_1s2 "§ 56f Abs. 3 Satz 1 ist anzuwenden" (h.p56g_1s2 s56g_1s2),
   b "stgb-56g-2s1" s56g_2s1 "Das Gericht darf den Straferlass widerrufen" (h.p56g_2s1 s56g_2s1),
   b "stgb-56g-2s2" s56g_2s2 "Der Widerruf ist fristgerecht zulässig" (h.p56g_2s2 s56g_2s2),
   b "stgb-56g-2s3" s56g_2s3 "§ 56f Abs. 1 Satz 2 und Abs. 3 gelten entsprechend" (h.p56g_2s3 s56g_2s3),
   b "stgb-57b-s1" s57b_s1 "Die einzelnen Straftaten werden zusammenfassend gewürdigt" (h.p57b_s1 s57b_s1),
   b "stgb-58-1s1" s58_1s1 "Die Höhe der Gesamtstrafe ist für die Aussetzung maßgebend" (h.p58_1s1 s58_1s1),
   b "stgb-58-2s1" s58_2s1 "Das Mindestmaß der neuen Bewährungszeit verkürzt sich" (h.p58_2s1 s58_2s1),
   b "stgb-58-2s2" s58_2s2 "§ 56f Abs. 3 gilt entsprechend" (h.p58_2s2 s58_2s2),
   b "stgb-59a-1s1" s59a_1s1 "Das Gericht bestimmt die Dauer der Bewährungszeit" (h.p59a_1s1 s59a_1s1),
   b "stgb-59a-1s2" s59a_1s2 "Die Bewährungszeit liegt zwischen einem und zwei Jahren" (h.p59a_1s2 s59a_1s2),
   b "stgb-59a-2s1" s59a_2s1 "Das Gericht darf den Verwarnten anweisen" (h.p59a_2s1 s59a_2s1),
   b "stgb-59a-2s1n1" s59a_2s1n1 "Anweisung zu Ausgleich oder Wiedergutmachung" (h.p59a_2s1n1 s59a_2s1n1),
   b "stgb-59a-2s1n2" s59a_2s1n2 "Anweisung zur Erfüllung der Unterhaltspflichten" (h.p59a_2s1n2 s59a_2s1n2),
   b "stgb-59a-2s1n3" s59a_2s1n3 "Anweisung zur Zahlung eines Geldbetrags" (h.p59a_2s1n3 s59a_2s1n3),
   b "stgb-59a-2s1n4" s59a_2s1n4 "Anweisung zu gemeinnützigen Leistungen" (h.p59a_2s1n4 s59a_2s1n4),
   b "stgb-59a-2s1n5" s59a_2s1n5 "Anweisung zu ambulanter Heilbehandlung oder Therapie" (h.p59a_2s1n5 s59a_2s1n5),
   b "stgb-59a-2s1n6" s59a_2s1n6 "Anweisung zur Teilnahme an einem sozialen Trainingskurs" (h.p59a_2s1n6 s59a_2s1n6),
   b "stgb-59a-2s1n7" s59a_2s1n7 "Anweisung zur Teilnahme an einem Verkehrsunterricht" (h.p59a_2s1n7 s59a_2s1n7),
   b "stgb-59a-2s2" s59a_2s2 "Das Gericht darf weitere Weisungen erteilen" (h.p59a_2s2 s59a_2s2),
   b "stgb-59a-2s3" s59a_2s3 "Die Auflagen und Weisungen sind zumutbar und verhältnismäßig" (h.p59a_2s3 s59a_2s3),
   b "stgb-59a-2s4" s59a_2s4 "§ 56c Abs. 3 und 4 und § 56e gelten entsprechend" (h.p59a_2s4 s59a_2s4),
   b "stgb-59b-1s1" s59b_1s1 "§ 56f gilt entsprechend" (h.p59b_1s1 s59b_1s1),
   b "stgb-59b-2s1" s59b_2s1 "Das Gericht stellt fest, dass es bei der Verwarnung sein Bewenden hat" (h.p59b_2s1 s59b_2s1),
   b "stgb-59c-1s1" s59c_1s1 "Die §§ 53 bis 55 sind entsprechend anzuwenden" (h.p59c_1s1 s59c_1s1),
   b "stgb-59c-2s1" s59c_2s1 "Die Vorschriften über die Gesamtstrafe sind anzuwenden" (h.p59c_2s1 s59c_2s1),
   b "stgb-66b-s1" s66b_s1 "Das Gericht darf die Sicherungsverwahrung nachträglich anordnen" (h.p66b_s1 s66b_s1),
   b "stgb-66b-s1n1" s66b_s1n1 "Die Vorverurteilungs- oder Anordnungsvoraussetzung liegt vor" (h.p66b_s1n1 s66b_s1n1),
   b "stgb-66b-s1n2" s66b_s1n2 "Die Gefährlichkeitsprognose liegt vor" (h.p66b_s1n2 s66b_s1n2),
   b "stgb-66b-s2" s66b_s2 "Die nachträgliche Anordnung ist auch bei restlicher Freiheitsstrafe zulässig" (h.p66b_s2 s66b_s2),
   b "stgb-67a-1s1" s67a_1s1 "Das Gericht darf in den Vollzug der anderen Maßregel überweisen" (h.p67a_1s1 s67a_1s1),
   b "stgb-67a-2s1" s67a_2s1 "Das Gericht darf auch eine Person in Sicherungsverwahrung überweisen" (h.p67a_2s1 s67a_2s1),
   b "stgb-67a-2s2" s67a_2s2 "Die Überweisung ist auch aus dem Strafvollzug möglich" (h.p67a_2s2 s67a_2s2),
   b "stgb-67a-3s1" s67a_3s1 "Das Gericht darf die Überweisung ändern oder aufheben" (h.p67a_3s1 s67a_3s1),
   b "stgb-67a-3s2" s67a_3s2 "Das Gericht darf die Überweisung nach Absatz 2 aufheben" (h.p67a_3s2 s67a_3s2),
   b "stgb-67a-4s1" s67a_4s1 "Die Fristen richten sich nach der im Urteil angeordneten Unterbringung" (h.p67a_4s1 s67a_4s1),
   b "stgb-67a-4s2" s67a_4s2 "Das Gericht prüft spätestens vor Ablauf eines Jahres" (h.p67a_4s2 s67a_4s2),
   b "stgb-67b-1s1" s67b_1s1 "Das Gericht setzt die Vollstreckung zugleich zur Bewährung aus" (h.p67b_1s1 s67b_1s1),
   b "stgb-67b-1s2" s67b_1s2 "Die Aussetzung unterbleibt" (h.p67b_1s2 s67b_1s2),
   b "stgb-67b-2s1" s67b_2s1 "Führungsaufsicht tritt ein" (h.p67b_2s1 s67b_2s1),
   b "stgb-67c-1s1" s67c_1s1 "Das Gericht setzt die Vollstreckung der Unterbringung zur Bewährung aus" (h.p67c_1s1 s67c_1s1),
   b "stgb-67c-1s1n1" s67c_1s1n1 "Der Zweck der Maßregel erfordert die Unterbringung nicht mehr" (h.p67c_1s1n1 s67c_1s1n1),
   b "stgb-67c-1s1n2" s67c_1s1n2 "Die Sicherungsverwahrung wäre unverhältnismäßig" (h.p67c_1s1n2 s67c_1s1n2),
   b "stgb-67c-1s2" s67c_1s2 "Die Prüfung nach Satz 1 Nummer 1 entfällt" (h.p67c_1s2 s67c_1s2),
   b "stgb-67c-2s1" s67c_2s1 "Die Unterbringung darf nur noch auf Anordnung vollzogen werden" (h.p67c_2s1 s67c_2s1),
   b "stgb-67c-2s2" s67c_2s2 "Die Zeit der behördlichen Verwahrung wird nicht eingerechnet" (h.p67c_2s2 s67c_2s2),
   b "stgb-67c-2s3" s67c_2s3 "Das Gericht ordnet den Vollzug an" (h.p67c_2s3 s67c_2s3),
   b "stgb-67c-2s4" s67c_2s4 "Das Gericht setzt die Vollstreckung zur Bewährung aus" (h.p67c_2s4 s67c_2s4),
   b "stgb-67c-2s5" s67c_2s5 "Das Gericht erklärt die Maßregel für erledigt" (h.p67c_2s5 s67c_2s5),
   b "stgb-67e-1s1" s67e_1s1 "Das Gericht darf die Unterbringung jederzeit prüfen" (h.p67e_1s1 s67e_1s1),
   b "stgb-67e-1s2" s67e_1s2 "Das Gericht muss vor Fristablauf prüfen" (h.p67e_1s2 s67e_1s2),
   b "stgb-67e-2s1" s67e_2s1 "Die gesetzliche Prüfungsfrist ist bestimmt" (h.p67e_2s1 s67e_2s1),
   b "stgb-67e-3s1" s67e_3s1 "Das Gericht darf die Fristen kürzen" (h.p67e_3s1 s67e_3s1),
   b "stgb-67e-3s2" s67e_3s2 "Das Gericht darf Sperrfristen für Anträge festsetzen" (h.p67e_3s2 s67e_3s2),
   b "stgb-67e-4s1" s67e_4s1 "Die Fristen laufen vom Beginn der Unterbringung an" (h.p67e_4s1 s67e_4s1),
   b "stgb-67e-4s2" s67e_4s2 "Die Fristen beginnen von neuem" (h.p67e_4s2 s67e_4s2),
   b "stgb-67f-s1" s67f_s1 "Die frühere Anordnung ist erledigt" (h.p67f_s1 s67f_s1),
   b "stgb-67g-1s1" s67g_1s1 "Das Gericht widerruft die Aussetzung der Unterbringung" (h.p67g_1s1 s67g_1s1),
   b "stgb-67g-1s1n1" s67g_1s1n1 "Widerrufsgrund: rechtswidrige Tat während der Führungsaufsicht" (h.p67g_1s1n1 s67g_1s1n1),
   b "stgb-67g-1s1n2" s67g_1s1n2 "Widerrufsgrund: gröblicher oder beharrlicher Weisungsverstoß" (h.p67g_1s1n2 s67g_1s1n2),
   b "stgb-67g-1s1n3" s67g_1s1n3 "Widerrufsgrund: beharrliches Entziehen der Aufsicht" (h.p67g_1s1n3 s67g_1s1n3),
   b "stgb-67g-1s2" s67g_1s2 "Der früher entstandene Widerrufsgrund genügt" (h.p67g_1s2 s67g_1s2),
   b "stgb-67g-2s1" s67g_2s1 "Das Gericht widerruft wegen zu erwartender Taten" (h.p67g_2s1 s67g_2s1),
   b "stgb-67g-3s1" s67g_3s1 "Das Gericht widerruft wegen nachträglich bekannter Umstände" (h.p67g_3s1 s67g_3s1),
   b "stgb-67g-4s1" s67g_4s1 "Die Gesamtdauer übersteigt die Höchstfrist nicht" (h.p67g_4s1 s67g_4s1),
   b "stgb-67g-5s1" s67g_5s1 "Die Maßregel ist erledigt" (h.p67g_5s1 s67g_5s1),
   b "stgb-67g-6s1" s67g_6s1 "Die Leistungen werden nicht erstattet" (h.p67g_6s1 s67g_6s1),
   b "stgb-67h-1s1" s67h_1s1 "Das Gericht darf die Unterbringung für höchstens drei Monate wieder in Vollzug setzen" (h.p67h_1s1 s67h_1s1),
   b "stgb-67h-1s2" s67h_1s2 "Das Gericht darf die Maßnahme erneut anordnen oder verlängern" (h.p67h_1s2 s67h_1s2),
   b "stgb-67h-1s3" s67h_1s3 "§ 67g Abs. 4 gilt entsprechend" (h.p67h_1s3 s67h_1s3),
   b "stgb-67h-2s1" s67h_2s1 "Das Gericht hebt die Maßnahme auf" (h.p67h_2s1 s67h_2s1)]

namespace Examples

/-- Alle Tatsachen festgestellt, alle Fristen, Zeiträume und Beträge eingehalten. -/
def full : Act := {
  actor := "Anna Meier",
  suspended := .yes, revoked := .no, probationMonths := 36, elapsedMonths := 36, remitted := .yes, performances := .yes,
  inProbation := .yes, intentional := .yes, convicted := .yes, sentenceMonths := 6, remRevoked := .yes,
  sinceExpiryMonths := 10, sinceFinalMonths := 4,
  lifeAggregate := .yes, severityAssessed := .yes, jointAssessment := .yes,
  offences := 2, aggregateMonths := 24, decisiveMonths := 24, case55 := .yes, earlierSuspended := .yes, aggSuspended := .yes,
  normalMin := 24, expiredProbation := 8, reducedMin := 16,
  warned := .yes, warnMonths := 18, i1 := .yes, i2 := .yes, i3 := .yes, i4 := .yes, i5 := .yes, i6 := .yes, i7 := .yes,
  otherDirection := .yes, needsHelp := .yes, unreasonable := .no, disproportionate := .no, ref56 := .yes,
  reservedConviction := .yes, warnElapsed := 18, laterConviction := .yes, beforeWarning := .yes,
  erledigt := .yes, stateAbsent := .yes, catalogOffences := 2, priorOffences := 1, priorSentenceMonths := 36,
  priorPlacement := .yes, prognosis := .yes, sentenceRemaining := .yes,
  p63 := .yes, p64 := .yes, resocBetter := .yes, svOrdered := .yes, svReserved := .yes, inPrison := .yes,
  treatmentIndicated := .yes, decisionExists := .yes, transfer2 := .yes, laterBetter := .yes, noSuccess := .yes,
  appliedReviewMonths := 12, judgmentReviewMonths := 12, sinceCheckMonths := 12, notStarted := .yes,
  specialCircumstances := .yes, simultaneous := .yes, sentenceSuspended := .no, suspensionOrdered := .yes,
  sentenceFirst := .yes, reviewDue := .yes, purposeNotRequired := .yes, careMissing := .yes, firstInstance := .yes,
  svMonthsBeforeEnd := 6, sinceOrderFinal := 40, custodyMonths := 2, countedMonths := 38, started := .no,
  case67c1 := .no, case67b := .no, purposeRequires := .yes, purposeAchieved := .no,
  ongoing := .yes, kindCode := 1, executedYears := 3, deadlineMonths := 6, reviewAtMonths := 5, setMonths := 4,
  blockMonths := 3, deadlineStartDay := 100, placementStartDay := 100, refused := .yes, refusalDay := 400, restartDay := 400,
  newAddiction := .yes, earlierAddiction := .yes,
  supSusp := .yes, crime := .yes, grossViolation := .yes, persistentViolation := .yes, evades := .yes,
  crimeBetween := .yes, futureCrimes := .yes, laterKnown := .yes, beforeMonths := 12, afterMonths := 6, maxMonths := 24,
  revokedMeasure := .yes, supervisionEnded := .yes, refunded := .no,
  duringSupervision := .yes, deterioration := .yes, relapse := .yes, necessary := .yes, measureMonths := 3,
  totalMonths := 6, repeated := .yes, measurePurpose := .yes, measureElapsed := 2, measureOrdered := .yes }

theorem erlass_and_gesamtstrafe_need_the_probation_and_the_deadlines :
    (full.p56g_1s1 s56g_1s1).established ∧
    (({ full with revoked := .yes } : Act).p56g_1s1 s56g_1s1).established == false ∧
    (({ full with elapsedMonths := 35 } : Act).p56g_1s1 s56g_1s1).established == false ∧
    (({ full with suspended := .unknown } : Act).p56g_1s1 s56g_1s1).established == false ∧
    (full.p56g_1s2 s56g_1s2).established ∧
    (({ full with performances := .no } : Act).p56g_1s2 s56g_1s2).established == false ∧
    (({ full with revoked := .yes } : Act).p56g_1s2 s56g_1s2).established == false ∧
    (full.p56g_2s1 s56g_2s1).established ∧
    (({ full with sentenceMonths := 5 } : Act).p56g_2s1 s56g_2s1).established == false ∧
    (({ full with intentional := .no } : Act).p56g_2s1 s56g_2s1).established == false ∧
    (({ full with inProbation := .unknown } : Act).p56g_2s1 s56g_2s1).established == false ∧
    (({ full with remitted := .no } : Act).p56g_2s1 s56g_2s1).established == false ∧
    (full.p56g_2s2 s56g_2s2).established ∧
    (({ full with sinceExpiryMonths := 13 } : Act).p56g_2s2 s56g_2s2).established == false ∧
    (({ full with sinceFinalMonths := 7 } : Act).p56g_2s2 s56g_2s2).established == false ∧
    (({ full with sinceExpiryMonths := 12, sinceFinalMonths := 6 } : Act).p56g_2s2 s56g_2s2).established ∧
    (({ full with remRevoked := .no } : Act).p56g_2s2 s56g_2s2).established == false ∧
    (full.p56g_2s3 s56g_2s3).established ∧
    (({ full with convicted := .no } : Act).p56g_2s3 s56g_2s3).established == false ∧
    (({ full with remRevoked := .unknown } : Act).p56g_2s3 s56g_2s3).established == false ∧
    (full.p57b_s1 s57b_s1).established ∧
    (({ full with jointAssessment := .no } : Act).p57b_s1 s57b_s1).established == false ∧
    (({ full with lifeAggregate := .no } : Act).p57b_s1 s57b_s1).established == false ∧
    (({ full with severityAssessed := .unknown } : Act).p57b_s1 s57b_s1).established == false ∧
    (full.p58_1s1 s58_1s1).established ∧
    (({ full with offences := 1 } : Act).p58_1s1 s58_1s1).established == false ∧
    (({ full with decisiveMonths := 12 } : Act).p58_1s1 s58_1s1).established == false ∧
    (full.p58_2s1 s58_2s1).established ∧
    (({ full with reducedMin := 24 } : Act).p58_2s1 s58_2s1).established == false ∧
    (({ full with expiredProbation := 20, reducedMin := 12 } : Act).p58_2s1 s58_2s1).established ∧
    (({ full with aggSuspended := .no } : Act).p58_2s1 s58_2s1).established == false ∧
    (({ full with case55 := .no } : Act).p58_2s1 s58_2s1).established == false ∧
    (({ full with aggSuspended := .no } : Act).p58_2s2 s58_2s2).established ∧
    (full.p58_2s2 s58_2s2).established == false ∧
    (({ full with earlierSuspended := .no, aggSuspended := .no } : Act).p58_2s2 s58_2s2).established == false := by
  decide +kernel

theorem verwarnung_needs_the_probation_period_and_the_directions :
    (full.p59a_1s1 s59a_1s1).established ∧
    (({ full with warnMonths := 0 } : Act).p59a_1s1 s59a_1s1).established == false ∧
    (({ full with warned := .unknown } : Act).p59a_1s1 s59a_1s1).established == false ∧
    (full.p59a_1s2 s59a_1s2).established ∧
    (({ full with warnMonths := 25 } : Act).p59a_1s2 s59a_1s2).established == false ∧
    (({ full with warnMonths := 11 } : Act).p59a_1s2 s59a_1s2).established == false ∧
    (({ full with warnMonths := 24 } : Act).p59a_1s2 s59a_1s2).established ∧
    (({ full with warnMonths := 12 } : Act).p59a_1s2 s59a_1s2).established ∧
    (full.p59a_2s1 s59a_2s1).established ∧
    (({ full with i1 := .no, i2 := .no, i3 := .no, i4 := .no, i5 := .no, i6 := .no, i7 := .no } : Act).p59a_2s1 s59a_2s1).established == false ∧
    (({ full with i1 := .no, i2 := .no, i3 := .no, i4 := .no, i5 := .no, i6 := .no } : Act).p59a_2s1 s59a_2s1).established ∧
    (full.p59a_2s1n1 s59a_2s1n1).established ∧
    (({ full with i1 := .no } : Act).p59a_2s1n1 s59a_2s1n1).established == false ∧
    (full.p59a_2s1n2 s59a_2s1n2).established ∧
    (({ full with i2 := .no } : Act).p59a_2s1n2 s59a_2s1n2).established == false ∧
    (full.p59a_2s1n3 s59a_2s1n3).established ∧
    (({ full with i3 := .no } : Act).p59a_2s1n3 s59a_2s1n3).established == false ∧
    (full.p59a_2s1n4 s59a_2s1n4).established ∧
    (({ full with i4 := .no } : Act).p59a_2s1n4 s59a_2s1n4).established == false ∧
    (full.p59a_2s1n5 s59a_2s1n5).established ∧
    (({ full with i5 := .no } : Act).p59a_2s1n5 s59a_2s1n5).established == false ∧
    (full.p59a_2s1n6 s59a_2s1n6).established ∧
    (({ full with i6 := .no } : Act).p59a_2s1n6 s59a_2s1n6).established == false ∧
    (full.p59a_2s1n7 s59a_2s1n7).established ∧
    (({ full with i7 := .no } : Act).p59a_2s1n7 s59a_2s1n7).established == false ∧
    (({ full with warned := .no } : Act).p59a_2s1n1 s59a_2s1n1).established == false ∧
    (full.p59a_2s2 s59a_2s2).established ∧
    (({ full with needsHelp := .no } : Act).p59a_2s2 s59a_2s2).established == false ∧
    (({ full with otherDirection := .unknown } : Act).p59a_2s2 s59a_2s2).established == false ∧
    (full.p59a_2s3 s59a_2s3).established ∧
    (({ full with unreasonable := .yes } : Act).p59a_2s3 s59a_2s3).established == false ∧
    (({ full with disproportionate := .yes } : Act).p59a_2s3 s59a_2s3).established == false ∧
    (({ full with disproportionate := .unknown } : Act).p59a_2s3 s59a_2s3).established == false ∧
    (({ full with i1 := .no, i2 := .no, i3 := .no, i4 := .no, i5 := .no, i6 := .no, i7 := .no, otherDirection := .no } : Act).p59a_2s3 s59a_2s3).established == false ∧
    (full.p59a_2s4 s59a_2s4).established ∧
    (({ full with ref56 := .no } : Act).p59a_2s4 s59a_2s4).established == false ∧
    (full.p59b_1s1 s59b_1s1).established ∧
    (({ full with reservedConviction := .no } : Act).p59b_1s1 s59b_1s1).established == false ∧
    (({ full with reservedConviction := .no } : Act).p59b_2s1 s59b_2s1).established ∧
    (full.p59b_2s1 s59b_2s1).established == false ∧
    (({ full with reservedConviction := .no, warnElapsed := 17 } : Act).p59b_2s1 s59b_2s1).established == false ∧
    (full.p59c_1s1 s59c_1s1).established ∧
    (({ full with offences := 1 } : Act).p59c_1s1 s59c_1s1).established == false ∧
    (full.p59c_2s1 s59c_2s1).established ∧
    (({ full with beforeWarning := .no } : Act).p59c_2s1 s59c_2s1).established == false ∧
    (({ full with laterConviction := .unknown } : Act).p59c_2s1 s59c_2s1).established == false := by
  decide +kernel

theorem nachtraegliche_sicherungsverwahrung_and_ueberweisung_need_their_premises :
    (full.p66b_s1 s66b_s1).established ∧
    (({ full with prognosis := .no } : Act).p66b_s1 s66b_s1).established == false ∧
    (({ full with erledigt := .no } : Act).p66b_s1 s66b_s1).established == false ∧
    (({ full with catalogOffences := 1 } : Act).p66b_s1 s66b_s1).established ∧
    (({ full with catalogOffences := 1, priorOffences := 0 } : Act).p66b_s1 s66b_s1).established == false ∧
    (full.p66b_s1n1 s66b_s1n1).established ∧
    (({ full with catalogOffences := 1, priorSentenceMonths := 35, priorPlacement := .no } : Act).p66b_s1n1 s66b_s1n1).established == false ∧
    (({ full with catalogOffences := 1, priorSentenceMonths := 35 } : Act).p66b_s1n1 s66b_s1n1).established ∧
    (({ full with stateAbsent := .no } : Act).p66b_s1n1 s66b_s1n1).established == false ∧
    (full.p66b_s1n2 s66b_s1n2).established ∧
    (({ full with prognosis := .unknown } : Act).p66b_s1n2 s66b_s1n2).established == false ∧
    (({ full with prognosis := .no } : Act).p66b_s1n2 s66b_s1n2).established == false ∧
    (full.p66b_s2 s66b_s2).established ∧
    (({ full with sentenceRemaining := .no } : Act).p66b_s2 s66b_s2).established == false ∧
    (({ full with prognosis := .no } : Act).p66b_s2 s66b_s2).established == false ∧
    (full.p67a_1s1 s67a_1s1).established ∧
    (({ full with p63 := .no, p64 := .no } : Act).p67a_1s1 s67a_1s1).established == false ∧
    (({ full with p63 := .no } : Act).p67a_1s1 s67a_1s1).established ∧
    (({ full with resocBetter := .no } : Act).p67a_1s1 s67a_1s1).established == false ∧
    (full.p67a_2s1 s67a_2s1).established ∧
    (({ full with svOrdered := .no } : Act).p67a_2s1 s67a_2s1).established == false ∧
    (({ full with resocBetter := .unknown } : Act).p67a_2s1 s67a_2s1).established == false ∧
    (full.p67a_2s2 s67a_2s2).established ∧
    (({ full with inPrison := .no } : Act).p67a_2s2 s67a_2s2).established == false ∧
    (({ full with svOrdered := .no, svReserved := .no } : Act).p67a_2s2 s67a_2s2).established == false ∧
    (({ full with svOrdered := .no } : Act).p67a_2s2 s67a_2s2).established ∧
    (({ full with treatmentIndicated := .no } : Act).p67a_2s2 s67a_2s2).established == false ∧
    (full.p67a_3s1 s67a_3s1).established ∧
    (({ full with laterBetter := .no } : Act).p67a_3s1 s67a_3s1).established == false ∧
    (({ full with decisionExists := .no } : Act).p67a_3s1 s67a_3s1).established == false ∧
    (full.p67a_3s2 s67a_3s2).established ∧
    (({ full with noSuccess := .no } : Act).p67a_3s2 s67a_3s2).established == false ∧
    (({ full with transfer2 := .no } : Act).p67a_3s2 s67a_3s2).established == false ∧
    (full.p67a_4s1 s67a_4s1).established ∧
    (({ full with appliedReviewMonths := 6 } : Act).p67a_4s1 s67a_4s1).established == false ∧
    (({ full with decisionExists := .no } : Act).p67a_4s1 s67a_4s1).established == false ∧
    (full.p67a_4s2 s67a_4s2).established ∧
    (({ full with sinceCheckMonths := 13 } : Act).p67a_4s2 s67a_4s2).established == false ∧
    (({ full with notStarted := .no } : Act).p67a_4s2 s67a_4s2).established == false ∧
    (({ full with transfer2 := .no } : Act).p67a_4s2 s67a_4s2).established == false ∧
    (full.p67b_1s1 s67b_1s1).established ∧
    (({ full with specialCircumstances := .no } : Act).p67b_1s1 s67b_1s1).established == false ∧
    (({ full with p63 := .no, p64 := .no } : Act).p67b_1s1 s67b_1s1).established == false ∧
    (full.p67b_1s2 s67b_1s2).established ∧
    (({ full with sentenceSuspended := .yes } : Act).p67b_1s2 s67b_1s2).established == false ∧
    (({ full with simultaneous := .no } : Act).p67b_1s2 s67b_1s2).established == false ∧
    (({ full with sentenceRemaining := .no } : Act).p67b_1s2 s67b_1s2).established == false ∧
    (full.p67b_2s1 s67b_2s1).established ∧
    (({ full with suspensionOrdered := .no } : Act).p67b_2s1 s67b_2s1).established == false := by
  decide +kernel

theorem aussetzung_vor_vollzug_needs_the_review_and_the_three_years :
    (full.p67c_1s1 s67c_1s1).established ∧
    (({ full with purposeNotRequired := .no } : Act).p67c_1s1 s67c_1s1).established ∧
    (({ full with purposeNotRequired := .no, careMissing := .no } : Act).p67c_1s1 s67c_1s1).established == false ∧
    (({ full with sentenceFirst := .no } : Act).p67c_1s1 s67c_1s1).established == false ∧
    (({ full with reviewDue := .unknown } : Act).p67c_1s1 s67c_1s1).established == false ∧
    (full.p67c_1s1n1 s67c_1s1n1).established ∧
    (({ full with purposeNotRequired := .no } : Act).p67c_1s1n1 s67c_1s1n1).established == false ∧
    (full.p67c_1s1n2 s67c_1s1n2).established ∧
    (({ full with svOrdered := .no } : Act).p67c_1s1n2 s67c_1s1n2).established == false ∧
    (({ full with careMissing := .no } : Act).p67c_1s1n2 s67c_1s1n2).established == false ∧
    (full.p67c_1s2 s67c_1s2).established ∧
    (({ full with svMonthsBeforeEnd := 12 } : Act).p67c_1s2 s67c_1s2).established == false ∧
    (({ full with svMonthsBeforeEnd := 11 } : Act).p67c_1s2 s67c_1s2).established ∧
    (({ full with firstInstance := .no } : Act).p67c_1s2 s67c_1s2).established == false ∧
    (full.p67c_2s1 s67c_2s1).established ∧
    (({ full with sinceOrderFinal := 37 } : Act).p67c_2s1 s67c_2s1).established == false ∧
    (({ full with sinceOrderFinal := 38 } : Act).p67c_2s1 s67c_2s1).established ∧
    (({ full with started := .yes } : Act).p67c_2s1 s67c_2s1).established == false ∧
    (({ full with case67c1 := .yes } : Act).p67c_2s1 s67c_2s1).established == false ∧
    (({ full with case67b := .yes } : Act).p67c_2s1 s67c_2s1).established == false ∧
    (({ full with case67b := .unknown } : Act).p67c_2s1 s67c_2s1).established == false ∧
    (full.p67c_2s2 s67c_2s2).established ∧
    (({ full with countedMonths := 40 } : Act).p67c_2s2 s67c_2s2).established == false ∧
    (({ full with custodyMonths := 0 } : Act).p67c_2s2 s67c_2s2).established == false ∧
    (full.p67c_2s3 s67c_2s3).established ∧
    (({ full with purposeRequires := .no } : Act).p67c_2s3 s67c_2s3).established == false ∧
    (full.p67c_2s4 s67c_2s4).established ∧
    (({ full with purposeAchieved := .yes } : Act).p67c_2s4 s67c_2s4).established == false ∧
    (({ full with specialCircumstances := .no } : Act).p67c_2s4 s67c_2s4).established == false ∧
    (({ full with purposeAchieved := .unknown } : Act).p67c_2s4 s67c_2s4).established == false ∧
    (({ full with purposeAchieved := .yes } : Act).p67c_2s5 s67c_2s5).established ∧
    (full.p67c_2s5 s67c_2s5).established == false ∧
    (({ full with purposeAchieved := .yes, started := .yes } : Act).p67c_2s5 s67c_2s5).established == false := by
  decide +kernel

theorem pruefungsfristen_need_the_deadline_per_unterbringung :
    (full.p67e_1s1 s67e_1s1).established ∧
    (({ full with ongoing := .no } : Act).p67e_1s1 s67e_1s1).established == false ∧
    (full.p67e_1s2 s67e_1s2).established ∧
    (({ full with reviewAtMonths := 7 } : Act).p67e_1s2 s67e_1s2).established == false ∧
    (({ full with reviewAtMonths := 6 } : Act).p67e_1s2 s67e_1s2).established ∧
    (full.p67e_2s1 s67e_2s1).established ∧
    (({ full with deadlineMonths := 12 } : Act).p67e_2s1 s67e_2s1).established == false ∧
    (({ full with kindCode := 2, deadlineMonths := 12 } : Act).p67e_2s1 s67e_2s1).established ∧
    (({ full with kindCode := 3, deadlineMonths := 12 } : Act).p67e_2s1 s67e_2s1).established ∧
    (({ full with executedYears := 10, deadlineMonths := 9 } : Act).p67e_2s1 s67e_2s1).established ∧
    (({ full with executedYears := 10 } : Act).p67e_2s1 s67e_2s1).established == false ∧
    (({ full with kindCode := 4 } : Act).p67e_2s1 s67e_2s1).established == false ∧
    (full.p67e_3s1 s67e_3s1).established ∧
    (({ full with setMonths := 6 } : Act).p67e_3s1 s67e_3s1).established == false ∧
    (({ full with ongoing := .unknown } : Act).p67e_3s1 s67e_3s1).established == false ∧
    (full.p67e_3s2 s67e_3s2).established ∧
    (({ full with blockMonths := 7 } : Act).p67e_3s2 s67e_3s2).established == false ∧
    (full.p67e_4s1 s67e_4s1).established ∧
    (({ full with deadlineStartDay := 101 } : Act).p67e_4s1 s67e_4s1).established == false ∧
    (full.p67e_4s2 s67e_4s2).established ∧
    (({ full with restartDay := 399 } : Act).p67e_4s2 s67e_4s2).established == false ∧
    (({ full with refused := .no } : Act).p67e_4s2 s67e_4s2).established == false ∧
    (full.p67f_s1 s67f_s1).established ∧
    (({ full with earlierAddiction := .no } : Act).p67f_s1 s67f_s1).established == false ∧
    (({ full with newAddiction := .no } : Act).p67f_s1 s67f_s1).established == false := by
  decide +kernel

theorem widerruf_and_krisenintervention_need_the_grounds_and_the_limits :
    (full.p67g_1s1 s67g_1s1).established ∧
    (({ full with crime := .no, grossViolation := .no, persistentViolation := .no, evades := .no } : Act).p67g_1s1 s67g_1s1).established == false ∧
    (({ full with crime := .no, grossViolation := .no, persistentViolation := .no } : Act).p67g_1s1 s67g_1s1).established ∧
    (({ full with purposeRequires := .no } : Act).p67g_1s1 s67g_1s1).established == false ∧
    (({ full with supSusp := .no } : Act).p67g_1s1 s67g_1s1).established == false ∧
    (full.p67g_1s1n1 s67g_1s1n1).established ∧
    (({ full with crime := .no } : Act).p67g_1s1n1 s67g_1s1n1).established == false ∧
    (({ full with purposeRequires := .unknown } : Act).p67g_1s1n1 s67g_1s1n1).established == false ∧
    (full.p67g_1s1n2 s67g_1s1n2).established ∧
    (({ full with grossViolation := .no } : Act).p67g_1s1n2 s67g_1s1n2).established ∧
    (({ full with grossViolation := .no, persistentViolation := .no } : Act).p67g_1s1n2 s67g_1s1n2).established == false ∧
    (full.p67g_1s1n3 s67g_1s1n3).established ∧
    (({ full with evades := .no } : Act).p67g_1s1n3 s67g_1s1n3).established == false ∧
    (full.p67g_1s2 s67g_1s2).established ∧
    (({ full with crimeBetween := .no } : Act).p67g_1s2 s67g_1s2).established == false ∧
    (full.p67g_2s1 s67g_2s1).established ∧
    (({ full with futureCrimes := .no } : Act).p67g_2s1 s67g_2s1).established == false ∧
    (({ full with p63 := .no, p64 := .no } : Act).p67g_2s1 s67g_2s1).established == false ∧
    (({ full with p63 := .no } : Act).p67g_2s1 s67g_2s1).established ∧
    (full.p67g_3s1 s67g_3s1).established ∧
    (({ full with laterKnown := .no } : Act).p67g_3s1 s67g_3s1).established == false ∧
    (full.p67g_4s1 s67g_4s1).established ∧
    (({ full with afterMonths := 13 } : Act).p67g_4s1 s67g_4s1).established == false ∧
    (({ full with afterMonths := 12 } : Act).p67g_4s1 s67g_4s1).established ∧
    (({ full with revokedMeasure := .no } : Act).p67g_4s1 s67g_4s1).established == false ∧
    (({ full with revokedMeasure := .no } : Act).p67g_5s1 s67g_5s1).established ∧
    (full.p67g_5s1 s67g_5s1).established == false ∧
    (({ full with revokedMeasure := .no, supervisionEnded := .no } : Act).p67g_5s1 s67g_5s1).established == false ∧
    (full.p67g_6s1 s67g_6s1).established ∧
    (({ full with refunded := .yes } : Act).p67g_6s1 s67g_6s1).established == false ∧
    (({ full with performances := .no } : Act).p67g_6s1 s67g_6s1).established == false ∧
    (full.p67h_1s1 s67h_1s1).established ∧
    (({ full with measureMonths := 4 } : Act).p67h_1s1 s67h_1s1).established == false ∧
    (({ full with necessary := .no } : Act).p67h_1s1 s67h_1s1).established == false ∧
    (({ full with deterioration := .no } : Act).p67h_1s1 s67h_1s1).established ∧
    (({ full with deterioration := .no, relapse := .no } : Act).p67h_1s1 s67h_1s1).established == false ∧
    (({ full with p63 := .no, p64 := .no } : Act).p67h_1s1 s67h_1s1).established == false ∧
    (full.p67h_1s2 s67h_1s2).established ∧
    (({ full with totalMonths := 7 } : Act).p67h_1s2 s67h_1s2).established == false ∧
    (({ full with repeated := .no } : Act).p67h_1s2 s67h_1s2).established == false ∧
    (full.p67h_1s3 s67h_1s3).established ∧
    (({ full with afterMonths := 13 } : Act).p67h_1s3 s67h_1s3).established == false ∧
    (full.p67h_2s1 s67h_2s1).established ∧
    (({ full with measureElapsed := 3 } : Act).p67h_2s1 s67h_2s1).established == false ∧
    (({ full with measurePurpose := .no } : Act).p67h_2s1 s67h_2s1).established == false ∧
    (({ full with measureOrdered := .no } : Act).p67h_2s1 s67h_2s1).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Die tatsächlichen Voraussetzungen, Prognosen, Ermessenserwägungen und Zeitpunkte sind festgestellt; Fristen und Zeiträume werden nachgerechnet."]⟩
def cases : List PackageCase := [
  demo "56g-expired" "Die Bewährungszeit ist abgelaufen; der Straferlass ist rechtzeitig widerrufen." full,
  demo "56g-revoked" "Die Strafaussetzung ist widerrufen worden." ({ full with revoked := .yes } : Act),
  demo "56g-short-sentence" "Verurteilung zu nur fünf Monaten Freiheitsstrafe." ({ full with sentenceMonths := 5 } : Act),
  demo "56g-late-expiry" "Mehr als ein Jahr nach Ablauf der Bewährungszeit." ({ full with sinceExpiryMonths := 13 } : Act),
  demo "56g-late-final" "Mehr als sechs Monate nach Rechtskraft der Verurteilung." ({ full with sinceFinalMonths := 7 } : Act),
  demo "57b-no-joint" "Die Taten werden nicht zusammenfassend gewürdigt." ({ full with jointAssessment := .no } : Act),
  demo "58-single" "Nur eine Straftat." ({ full with offences := 1 } : Act),
  demo "58-aggregate-not-suspended" "Die Gesamtstrafe wird nicht zur Bewährung ausgesetzt." ({ full with aggSuspended := .no } : Act),
  demo "58-minimum-floor" "Die abgelaufene Bewährungszeit von 20 Monaten kürzt das Mindestmaß nur bis auf ein Jahr." ({ full with expiredProbation := 20, reducedMin := 12 } : Act),
  demo "59a-too-long" "Bewährungszeit von 25 Monaten." ({ full with warnMonths := 25 } : Act),
  demo "59a-too-short" "Bewährungszeit von 11 Monaten." ({ full with warnMonths := 11 } : Act),
  demo "59a-disproportionate" "Die Weisung steht zur Tat außer Verhältnis." ({ full with disproportionate := .yes } : Act),
  demo "59a-no-direction" "Keine Weisung ist vorgesehen." ({ full with i1 := .no, i2 := .no, i3 := .no, i4 := .no, i5 := .no, i6 := .no, i7 := .no, otherDirection := .no } : Act),
  demo "59b-no-conviction" "Keine Verurteilung zur vorbehaltenen Strafe; die Bewährungszeit ist abgelaufen." ({ full with reservedConviction := .no } : Act),
  demo "59b-not-expired" "Keine Verurteilung, aber die Bewährungszeit läuft noch." ({ full with reservedConviction := .no, warnElapsed := 17 } : Act),
  demo "59c-single" "Nur eine Straftat." ({ full with offences := 1 } : Act),
  demo "59c-after-warning" "Die Straftat ist nach der Verwarnung begangen." ({ full with beforeWarning := .no } : Act),
  demo "66b-no-prognosis" "Die Gefährlichkeitsprognose fehlt." ({ full with prognosis := .no } : Act),
  demo "66b-previous-placement" "Nur eine Katalogtat; früher schon untergebracht." ({ full with catalogOffences := 1, priorSentenceMonths := 35 } : Act),
  demo "66b-no-prior" "Nur eine Katalogtat; keine frühere Verurteilung oder Unterbringung." ({ full with catalogOffences := 1, priorSentenceMonths := 35, priorPlacement := .no } : Act),
  demo "66b-no-remaining-sentence" "Keine daneben angeordnete Freiheitsstrafe mehr zu vollstrecken." ({ full with sentenceRemaining := .no } : Act),
  demo "67a-no-benefit" "Die Resozialisierung wird nicht besser gefördert." ({ full with resocBetter := .no } : Act),
  demo "67a-only-addiction" "Nur Entziehungsanstalt angeordnet." ({ full with p63 := .no } : Act),
  demo "67a-no-prison" "Die Person ist nicht mehr im Strafvollzug." ({ full with inPrison := .no } : Act),
  demo "67a-late-check" "Die letzte Prüfung liegt dreizehn Monate zurück." ({ full with sinceCheckMonths := 13 } : Act),
  demo "67b-sentence-suspended" "Die gleichzeitig verhängte Freiheitsstrafe ist zur Bewährung ausgesetzt." ({ full with sentenceSuspended := .yes } : Act),
  demo "67b-no-special" "Keine besonderen Umstände." ({ full with specialCircumstances := .no } : Act),
  demo "67c-no-review" "Die Prüfung ist nicht erforderlich." ({ full with reviewDue := .no } : Act),
  demo "67c-care-only" "Der Zweck erfordert die Unterbringung noch; Betreuung war nicht angeboten." ({ full with purposeNotRequired := .no } : Act),
  demo "67c-recent-order" "Die Anordnung liegt zwölf Monate vor dem Ende." ({ full with svMonthsBeforeEnd := 12 } : Act),
  demo "67c-under-three-years" "Nach Abzug der Verwahrung erst 35 Monate." ({ full with sinceOrderFinal := 37 } : Act),
  demo "67c-purpose-achieved" "Der Zweck der Maßregel ist erreicht." ({ full with purposeAchieved := .yes } : Act),
  demo "67c-already-started" "Der Vollzug hat bereits begonnen." ({ full with started := .yes } : Act),
  demo "67e-late-review" "Die Prüfung erfolgt nach sieben Monaten." ({ full with reviewAtMonths := 7 } : Act),
  demo "67e-psychiatric-hospital" "Psychiatrisches Krankenhaus mit einer Frist von zwölf Monaten." ({ full with kindCode := 2, deadlineMonths := 12 } : Act),
  demo "67e-ten-years" "Nach zehn Jahren Vollzug beträgt die Frist neun Monate." ({ full with executedYears := 10, deadlineMonths := 9 } : Act),
  demo "67e-wrong-deadline" "Die angewandte Frist weicht von der gesetzlichen ab." ({ full with deadlineMonths := 12 } : Act),
  demo "67e-no-shortening" "Die festgesetzte Frist ist nicht kürzer." ({ full with setMonths := 6 } : Act),
  demo "67e-long-block" "Die Sperrfrist übersteigt die gesetzliche Frist." ({ full with blockMonths := 7 } : Act),
  demo "67e-no-restart" "Die Frist beginnt nicht am Tag der Entscheidung." ({ full with restartDay := 399 } : Act),
  demo "67f-no-earlier-order" "Es gibt keine frühere Anordnung." ({ full with earlierAddiction := .no } : Act),
  demo "67g-no-ground" "Kein Widerrufsgrund nach Absatz 1." ({ full with crime := .no, grossViolation := .no, persistentViolation := .no, evades := .no } : Act),
  demo "67g-evasion-only" "Nur beharrliches Entziehen." ({ full with crime := .no, grossViolation := .no, persistentViolation := .no } : Act),
  demo "67g-no-purpose" "Der Zweck erfordert die Unterbringung nicht." ({ full with purposeRequires := .no } : Act),
  demo "67g-over-maximum" "Die Gesamtdauer übersteigt die Höchstfrist." ({ full with afterMonths := 13 } : Act),
  demo "67g-not-revoked" "Die Aussetzung wird nicht widerrufen." ({ full with revokedMeasure := .no } : Act),
  demo "67g-refunded" "Leistungen werden erstattet." ({ full with refunded := .yes } : Act),
  demo "67h-four-months" "Die Maßnahme dauert vier Monate." ({ full with measureMonths := 4 } : Act),
  demo "67h-not-necessary" "Die Maßnahme ist nicht erforderlich." ({ full with necessary := .no } : Act),
  demo "67h-over-six-months" "Insgesamt sieben Monate." ({ full with totalMonths := 7 } : Act),
  demo "67h-after-deadline" "Die gesetzte Frist ist abgelaufen." ({ full with measureElapsed := 3 } : Act)
]

end Examples

def package : Package := ⟨"consequences-five",
  "Strafaussetzung, Verwarnung mit Strafvorbehalt und Maßregeln: §§ 56g, 57b, 58, 59a bis 59c, 66b, 67a bis 67c und 67e bis 67h StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ConsequencesFive
