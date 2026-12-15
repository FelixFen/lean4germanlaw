import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ConsequencesThree

open BGB (Branch Package PackageCase)

abbrev s66c_1 := "stgb.66c.1.1.institutions-must-meet-the-care-the-housing-and-the-release-requirements"
abbrev s66c_n1 := "stgb.66c.1.1.1.care-based-on-examination-and-plan-aimed-at-release"
abbrev s66c_n2 := "stgb.66c.1.1.2.accommodation-burdening-little-and-separate-from-prison"
abbrev s66c_n3 := "stgb.66c.1.1.3.opening-measures-release-preparation-and-aftercare"
abbrev s66c_2 := "stgb.66c.2.1.care-already-in-prison-for-those-ordered-or-reserved"
abbrev s68_1 := "stgb.68.1.1.court-may-order-supervision-beside-a-prison-term-of-six-months"
abbrev s68_2 := "stgb.68.2.1.supervision-by-law-remains-untouched"
abbrev s68a_1 := "stgb.68a.1.1.supervisory-office-and-court-appointed-probation-officer"
abbrev s68a_2 := "stgb.68a.2.1.officer-and-office-support-in-agreement"
abbrev s68a_3 := "stgb.68a.3.1.office-monitors-conduct-and-directions-with-the-court"
abbrev s68a_4 := "stgb.68a.4.1.court-decides-without-agreement-on-help-and-care"
abbrev s68a_5 := "stgb.68a.5.1.court-may-instruct-office-and-officer"
abbrev s68a_6 := "stgb.68a.6.1.office-hears-the-officer-before-an-application-under-section-145a"
abbrev s68a_7a := "stgb.68a.7.1.forensic-outpatient-clinic-supports-after-a-therapy-direction"
abbrev s68a_7b := "stgb.68a.7.2.paragraphs-three-and-six-apply-to-the-clinic"
abbrev s68a_8a := "stgb.68a.8.1.secrets-are-disclosed-to-each-other-to-help-the-person"
abbrev s68a_8b := "stgb.68a.8.2.clinic-staff-disclose-to-office-and-court-where-the-listed-reasons-apply"
abbrev s68a_8n1 := "stgb.68a.8.2.1.disclosure-is-needed-to-monitor-the-direction-or-treatment"
abbrev s68a_8n2 := "stgb.68a.8.2.2.conduct-makes-measures-necessary"
abbrev s68a_8n3 := "stgb.68a.8.2.3.disclosure-averts-a-serious-present-danger-to-third-parties"
abbrev s68a_8c := "stgb.68a.8.3.disclosed-facts-may-only-be-used-for-the-named-purposes"
abbrev s68b_1 := "stgb.68b.1.1.court-may-instruct-for-the-supervision-period-or-less"
abbrev s68b_1n1 := "stgb.68b.1.1.1.not-to-leave-the-residence-without-permission"
abbrev s68b_1n2 := "stgb.68b.1.1.2.not-to-stay-at-places-offering-occasion-for-offences"
abbrev s68b_1n3 := "stgb.68b.1.1.3.no-contact-with-persons-offering-occasion-for-offences"
abbrev s68b_1n4 := "stgb.68b.1.1.4.not-to-pursue-activities-open-to-abuse"
abbrev s68b_1n5 := "stgb.68b.1.1.5.not-to-possess-objects-offering-occasion-for-offences"
abbrev s68b_1n6 := "stgb.68b.1.1.6.not-to-keep-or-drive-vehicles-open-to-abuse"
abbrev s68b_1n7 := "stgb.68b.1.1.7.to-report-at-fixed-times"
abbrev s68b_1n8 := "stgb.68b.1.1.8.to-report-every-change-of-residence-or-workplace"
abbrev s68b_1n9 := "stgb.68b.1.1.9.to-register-with-the-employment-agency-when-unemployed"
abbrev s68b_1n10 := "stgb.68b.1.1.10.no-intoxicants-where-facts-show-a-link-to-offences"
abbrev s68b_1n11 := "stgb.68b.1.1.11.to-present-oneself-to-a-doctor-psychotherapist-or-clinic"
abbrev s68b_1n12 := "stgb.68b.1.1.12.to-carry-the-electronic-monitoring-device"
abbrev s68b_1s2 := "stgb.68b.1.2.the-direction-must-specify-the-conduct-exactly"
abbrev s68b_1s3 := "stgb.68b.1.3.monitoring-direction-only-if-the-four-conditions-are-met"
abbrev s68b_1s3n1 := "stgb.68b.1.3.1.supervision-follows-full-service-of-three-years-or-a-completed-measure"
abbrev s68b_1s3n2 := "stgb.68b.1.3.2.the-sentence-or-order-concerned-offences-of-the-listed-kind"
abbrev s68b_1s3n3 := "stgb.68b.1.3.3.danger-of-further-offences-of-the-listed-kind"
abbrev s68b_1s3n4 := "stgb.68b.1.3.4.the-direction-appears-necessary-to-deter-through-data-use"
abbrev s68b_1s4 := "stgb.68b.1.4.conditions-hold-whether-or-not-the-supervision-has-ended"
abbrev s68b_1s5 := "stgb.68b.1.5.two-years-suffice-for-offences-of-the-first-or-seventh-chapter"
abbrev s68b_2s1 := "stgb.68b.2.1.court-may-give-further-directions-for-the-supervision-period-or-less"
abbrev s68b_2s2 := "stgb.68b.2.2.court-may-direct-psychiatric-or-therapeutic-treatment"
abbrev s68b_2s3 := "stgb.68b.2.3.care-and-treatment-may-be-given-by-a-forensic-outpatient-clinic"
abbrev s68b_2s4 := "stgb.68b.2.4.section-56c-paragraph-3-applies-also-to-controls-with-bodily-intervention"
abbrev s68b_3 := "stgb.68b.3.1.no-unreasonable-demands-on-the-way-of-life"
abbrev s68b_4 := "stgb.68b.4.1.earlier-directions-must-be-included-when-a-new-supervision-ends-the-old-one"
abbrev s68b_5 := "stgb.68b.5.1.section-68a-paragraph-8-applies-where-no-clinic-is-involved"
abbrev s68d_1 := "stgb.68d.1.1.court-may-decide-change-or-lift-subsequently"
abbrev s68d_2a := "stgb.68d.2.1.review-of-the-monitoring-direction-within-two-years"
abbrev s68d_2b := "stgb.68d.2.2.section-67e-paragraphs-3-and-4-apply-to-the-period"
abbrev s68e_1 := "stgb.68e.1.1.supervision-ends-unless-unlimited-or-after-a-suspended-measure"
abbrev s68e_1n1 := "stgb.68e.1.1.1.it-ends-when-a-measure-involving-detention-begins"
abbrev s68e_1n2 := "stgb.68e.1.1.2.it-ends-when-a-prison-term-with-a-measure-begins"
abbrev s68e_1n3 := "stgb.68e.1.1.3.it-ends-when-a-new-supervision-begins"
abbrev s68e_1s2 := "stgb.68e.1.2.otherwise-it-rests-during-enforcement"
abbrev s68e_1s3 := "stgb.68e.1.3.court-orders-lapse-of-supervision-after-a-suspended-measure"
abbrev s68e_1s4 := "stgb.68e.1.4.court-orders-lapse-of-the-new-supervision-if-the-existing-one-suffices"
abbrev s68e_2s1 := "stgb.68e.2.1.court-lifts-the-supervision-on-a-favourable-prognosis"
abbrev s68e_2s2 := "stgb.68e.2.2.lifting-only-after-the-statutory-minimum-period"
abbrev s68e_2s3 := "stgb.68e.2.3.court-may-bar-applications-for-up-to-six-months"
abbrev s68e_3s1 := "stgb.68e.3.1.court-reviews-unlimited-supervision-whether-lifting-is-called-for"
abbrev s68e_3n1 := "stgb.68e.3.1.1.at-the-latest-when-the-maximum-period-has-passed"
abbrev s68e_3n2 := "stgb.68e.3.1.2.before-two-years-have-passed-after-an-extension"
abbrev s68e_3s2 := "stgb.68e.3.2.after-a-refusal-the-court-decides-anew-within-two-years"
abbrev s68f_1s1 := "stgb.68f.1.1.supervision-arises-on-release-after-full-service-of-a-long-sentence"
abbrev s68f_1s2 := "stgb.68f.1.2.not-if-a-detaining-measure-follows"
abbrev s68f_2 := "stgb.68f.2.1.court-orders-that-the-supervision-lapses-on-a-favourable-prognosis"
abbrev s68g_1s1 := "stgb.68g.1.1.only-sections-68a-and-68b-govern-supervision-and-directions"
abbrev s68g_1s2 := "stgb.68g.1.2.supervision-does-not-end-before-the-probation-period"
abbrev s68g_2s1 := "stgb.68g.2.1.court-may-let-the-supervision-rest-during-probation"
abbrev s68g_2s2 := "stgb.68g.2.2.probation-time-then-does-not-count-towards-the-supervision"
abbrev s68g_3s1 := "stgb.68g.3.1.remission-or-discharge-ends-the-supervision-for-the-same-offence"
abbrev s68g_3s2 := "stgb.68g.3.2.not-if-the-supervision-is-unlimited"
abbrev s69b_1s1 := "stgb.69b.1.1.withdrawal-removes-the-right-to-use-the-foreign-licence-at-home"
abbrev s69b_1s2 := "stgb.69b.1.2.the-right-to-drive-at-home-lapses-on-finality"
abbrev s69b_1s3 := "stgb.69b.1.3.no-use-of-the-foreign-licence-and-no-new-licence-during-the-block"
abbrev s69b_2s1 := "stgb.69b.2.1.eu-or-eea-licence-of-a-resident-is-seized-and-returned"
abbrev s69b_2s2 := "stgb.69b.2.2.other-foreign-licences-are-endorsed"
abbrev s70_1s1 := "stgb.70.1.1.court-may-ban-the-occupation-for-one-to-five-years"
abbrev s70_1s2 := "stgb.70.1.2.ban-for-life-if-the-maximum-period-does-not-suffice"
abbrev s70_2s1 := "stgb.70.2.1.the-minimum-shortens-by-the-time-of-the-provisional-ban"
abbrev s70_2s2 := "stgb.70.2.2.not-below-three-months"
abbrev s70_3 := "stgb.70.3.1.no-exercise-for-another-or-through-a-dependent-person"
abbrev s70_4s1 := "stgb.70.4.1.the-ban-takes-effect-on-finality"
abbrev s70_4s2 := "stgb.70.4.2.provisional-ban-after-the-pronouncement-counts"
abbrev s70_4s3 := "stgb.70.4.3.time-in-custody-does-not-count"
abbrev s70a_1 := "stgb.70a.1.1.court-may-suspend-the-ban-on-probation"
abbrev s70a_2s1 := "stgb.70a.2.1.suspension-only-after-the-ban-has-lasted-a-year"
abbrev s70a_2s2 := "stgb.70a.2.2.provisional-ban-counts-within-section-70-paragraph-4"
abbrev s70a_2s3 := "stgb.70a.2.3.custody-does-not-count-towards-the-year"
abbrev s70a_3s1 := "stgb.70a.3.1.sections-56a-and-56c-to-56e-apply-accordingly"
abbrev s70a_3s2 := "stgb.70a.3.2.probation-period-extends-by-the-time-of-enforcement"
abbrev s70b_1s1 := "stgb.70b.1.1.court-revokes-the-suspension-on-a-listed-ground"
abbrev s70b_1n1 := "stgb.70b.1.1.1.an-offence-in-the-probation-period-abusing-the-occupation"
abbrev s70b_1n2 := "stgb.70b.1.1.2.gross-or-persistent-breach-of-a-direction"
abbrev s70b_1n3 := "stgb.70b.1.1.3.persistently-evading-supervision-and-guidance"
abbrev s70b_1t := "stgb.70b.1.1.it-follows-that-the-purpose-of-the-ban-requires-its-continued-application"
abbrev s70b_2 := "stgb.70b.2.1.revocation-on-circumstances-that-would-have-led-to-refusal"
abbrev s70b_3 := "stgb.70b.3.1.the-time-of-suspension-does-not-count-towards-the-ban-period"
abbrev s70b_4 := "stgb.70b.4.1.performances-are-not-refunded"
abbrev s70b_5 := "stgb.70b.5.1.after-probation-the-court-declares-the-ban-discharged"

structure Act where
  actor : String
  -- § 66c
  svHousing : Evidence := .unknown
  examAndPlan : Evidence := .unknown
  offersCare : Evidence := .unknown
  careSuited : Evidence := .unknown
  careAims : Evidence := .unknown
  burdenLeast : Evidence := .unknown
  adapted : Evidence := .unknown
  securityObstacle : Evidence := .unknown
  separated : Evidence := .unknown
  treatmentElse : Evidence := .unknown
  opening : Evidence := .unknown
  compelling : Evidence := .unknown
  aftercare : Evidence := .unknown
  ordJudgment : Evidence := .unknown
  ordReserved : Evidence := .unknown
  ordSubsequent : Evidence := .unknown
  reservedInJudgment : Evidence := .unknown
  -- § 68
  lawProvides : Evidence := .unknown
  fixedTerm : Evidence := .unknown
  sentenceMonths : Nat := 0
  dangerOffences : Evidence := .unknown
  byLaw : Evidence := .unknown
  -- § 68a
  underFA : Evidence := .unknown
  officerAppointed : Evidence := .unknown
  agreed : Evidence := .unknown
  oversightWithCourt : Evidence := .unknown
  officerSupports : Evidence := .unknown
  application145a : Evidence := .unknown
  officerHeard : Evidence := .unknown
  instr68b2 : Evidence := .unknown
  secret : Evidence := .unknown
  necessaryToHelp : Evidence := .unknown
  staff203 : Evidence := .unknown
  need1 : Evidence := .unknown
  need2 : Evidence := .unknown
  need3 : Evidence := .unknown
  usedOnlyForPurposes : Evidence := .unknown
  -- § 68b
  instrMonths : Option Nat := none
  faMonths : Nat := 0
  placeOffers : Evidence := .unknown
  personOffers : Evidence := .unknown
  activityAbuse : Evidence := .unknown
  objectOffers : Evidence := .unknown
  vehicleAbuse : Evidence := .unknown
  intoxFacts : Evidence := .unknown
  controlsNoIntervention : Evidence := .unknown
  behaviourSpecified : Evidence := .unknown
  fullyServed : Evidence := .unknown
  servedMonths : Nat := 0
  measureDone : Evidence := .unknown
  sect1or7 : Evidence := .unknown
  kind66 : Evidence := .unknown
  t129a : Evidence := .unknown
  dangerKind66 : Evidence := .unknown
  deterrence : Evidence := .unknown
  therapyInstr : Evidence := .unknown
  ambulance : Evidence := .unknown
  treatmentIntervention : Evidence := .unknown
  controlsIntervention : Evidence := .unknown
  placement : Evidence := .unknown
  consent : Evidence := .unknown
  reasonableDemands : Evidence := .unknown
  newFA : Evidence := .unknown
  prevEnded : Evidence := .unknown
  prevIncluded : Evidence := .unknown
  care11 : Evidence := .unknown
  treat2 : Evidence := .unknown
  -- § 68d
  listedDecision : Evidence := .unknown
  subsequent : Evidence := .unknown
  instr12 : Evidence := .unknown
  reviewMonths : Option Nat := none
  periodMonths : Option Nat := none
  periodFromStart : Evidence := .unknown
  -- § 68e
  unlimitedFA : Evidence := .unknown
  afterSusp : Evidence := .unknown
  startMeasure : Evidence := .unknown
  startPrisonMeasure : Evidence := .unknown
  enforcement : Evidence := .unknown
  notNeeded : Evidence := .unknown
  existingUnlimitedOrSusp : Evidence := .unknown
  prognosisFree : Evidence := .unknown
  elapsedMonths : Nat := 0
  minMonths : Nat := 0
  blockMonths : Option Nat := none
  case68c2s1 : Evidence := .unknown
  case68c3 : Evidence := .unknown
  refused : Evidence := .unknown
  -- § 68f
  intentional : Evidence := .unknown
  kind181b : Evidence := .unknown
  released : Evidence := .unknown
  measureFollows : Evidence := .unknown
  -- § 68g
  suspSentence : Evidence := .unknown
  suspRemainder : Evidence := .unknown
  suspBan : Evidence := .unknown
  sameOffence : Evidence := .unknown
  restOrdered : Evidence := .unknown
  countedMonths : Option Nat := none
  remitted : Evidence := .unknown
  remittedRest : Evidence := .unknown
  banDone : Evidence := .unknown
  faEndDay : Nat := 0
  probationEndDay : Nat := 0
  todayDay : Nat := 0
  -- § 69b
  foreignLicence : Evidence := .unknown
  noGermanLicence : Evidence := .unknown
  withdrawn : Evidence := .unknown
  judgmentFinal : Evidence := .unknown
  blockStartDay : Nat := 0
  blockEndDay : Nat := 0
  euLicence : Evidence := .unknown
  residenceInland : Evidence := .unknown
  -- § 70
  unlawfulAct : Evidence := .unknown
  abuseProfession : Evidence := .unknown
  grossDutyBreach : Evidence := .unknown
  convicted : Evidence := .unknown
  schuldunfaehig : Evidence := .unknown
  dangerBan : Evidence := .unknown
  banMonths : Nat := 0
  maxNotEnough : Evidence := .unknown
  provisional : Evidence := .unknown
  provMonths : Nat := 0
  banInForce : Evidence := .unknown
  exercisesForOther : Evidence := .unknown
  exercisesThroughDependent : Evidence := .unknown
  provStartDay : Nat := 0
  provEndDay : Nat := 0
  pronouncementDay : Nat := 0
  custody : Evidence := .unknown
  custodyDays : Nat := 0
  -- § 70a
  banOrdered : Evidence := .unknown
  noLongerDanger : Evidence := .unknown
  runMonths : Nat := 0
  provCreditedMonths : Nat := 0
  custodyMonths : Nat := 0
  suspendedBan : Evidence := .unknown
  probationMonths : Nat := 0
  enforcedForOffence : Evidence := .unknown
  enforcedMonths : Nat := 0
  extendedProbationMonths : Nat := 0
  -- § 70b
  offenceInProbation : Evidence := .unknown
  instrBreachGross : Evidence := .unknown
  instrBreachPersistent : Evidence := .unknown
  evadesSupervision : Evidence := .unknown
  purposeRequires : Evidence := .unknown
  knownCircumstances : Evidence := .unknown
  wouldHaveRefused : Evidence := .unknown
  revoked : Evidence := .unknown
  suspensionMonths : Nat := 0
  creditedSuspension : Option Nat := none
  performed : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def optBetween (lo hi : Nat) (v : Option Nat) : Bool := match v with | some n => lo ≤ n && n ≤ hi | none => false

/-! ## § 66c -/

def Act.sv (h : Act) (s : String) : Guard := f "Der Täter ist in der Sicherungsverwahrung untergebracht" h.svHousing s
def Act.n1_66c (h : Act) (s : String) : Guard := .all [h.sv s,
  f "Eine umfassende Behandlungsuntersuchung und ein regelmäßig fortzuschreibender Vollzugsplan liegen zugrunde" h.examAndPlan s,
  f "Die Einrichtung bietet dem Untergebrachten eine Betreuung an" h.offersCare s,
  f "Die Betreuung ist individuell, intensiv und geeignet, die Mitwirkungsbereitschaft zu wecken (Buchstabe a)" h.careSuited s,
  f "Die Betreuung hat zum Ziel, die Gefährlichkeit so zu mindern, dass die Aussetzung oder Erledigung möglichst bald möglich wird (Buchstabe b)" h.careAims s]
def Act.n2_66c (h : Act) (s : String) : Guard := .all [h.sv s,
  f "Die Unterbringung belastet so wenig wie möglich und entspricht den Erfordernissen der Betreuung (Buchstabe a)" h.burdenLeast s,
  .any [f "Die Unterbringung ist den allgemeinen Lebensverhältnissen angepasst" h.adapted s,
        f "Sicherheitsbelange stehen der Anpassung entgegen" h.securityObstacle s],
  .any [f "Die Unterbringung erfolgt vom Strafvollzug getrennt in besonderen Gebäuden oder Abteilungen (Buchstabe b)" h.separated s,
        f "Die Behandlung erfordert ausnahmsweise etwas anderes" h.treatmentElse s]]
def Act.n3_66c (h : Act) (s : String) : Guard := .all [h.sv s,
  .any [f "Vollzugsöffnende Maßnahmen werden gewährt und Entlassungsvorbereitungen getroffen (Buchstabe a)" h.opening s,
        f "Zwingende Gründe stehen entgegen" h.compelling s],
  f "In enger Zusammenarbeit mit Trägern wird eine nachsorgende Betreuung in Freiheit ermöglicht (Buchstabe b)" h.aftercare s]
def Act.a1_66c (h : Act) (s : String) : Guard := .all [h.n1_66c s, h.n2_66c s, h.n3_66c s]
def Act.a2_66c (h : Act) (s : String) : Guard := .any [
  f "Die Unterbringung ist im Urteil angeordnet (§ 66)" h.ordJudgment s,
  f "Die Unterbringung ist nach Vorbehalt angeordnet (§ 66a Abs. 3)" h.ordReserved s,
  f "Die Unterbringung ist nachträglich angeordnet (§ 66b)" h.ordSubsequent s,
  f "Die Anordnung ist im Urteil vorbehalten (§ 66a Abs. 1 und 2)" h.reservedInJudgment s]

/-! ## § 68 -/

def Act.a1_68 (h : Act) (s : String) : Guard := .all [
  f "Das Gesetz sieht bei der Straftat Führungsaufsicht besonders vor" h.lawProvides s,
  f "Zeitige Freiheitsstrafe ist verwirkt" h.fixedTerm s,
  .check "Die Freiheitsstrafe beträgt mindestens sechs Monate" (6 ≤ h.sentenceMonths),
  f "Es besteht die Gefahr weiterer Straftaten" h.dangerOffences s]
def Act.a2_68 (h : Act) (s : String) : Guard :=
  f "Führungsaufsicht ist kraft Gesetzes eingetreten (§§ 67b, 67c, 67d Abs. 2 bis 6, § 68f)" h.byLaw s

/-! ## § 68a -/

def Act.under (h : Act) (s : String) : Guard := f "Die verurteilte Person steht unter Führungsaufsicht" h.underFA s
def Act.a1_68a (h : Act) (s : String) : Guard := .all [h.under s,
  f "Das Gericht bestellt für die Dauer der Führungsaufsicht eine Bewährungshelferin oder einen Bewährungshelfer" h.officerAppointed s]
def Act.a2_68a (h : Act) (s : String) : Guard := .all [h.under s, f "Bewährungshilfe und Aufsichtsstelle handeln im Einvernehmen" h.agreed s]
def Act.a3_68a (h : Act) (s : String) : Guard := .all [h.under s,
  f "Die Aufsichtsstelle überwacht im Einvernehmen mit dem Gericht" h.oversightWithCourt s,
  f "Die Bewährungshilfe unterstützt die Überwachung" h.officerSupports s]
def Act.a4_68a (h : Act) (s : String) : Guard := .all [h.under s,
  .neg (f "Zwischen Aufsichtsstelle und Bewährungshilfe besteht Einvernehmen in Fragen der Hilfe und Betreuung" h.agreed s)]
def Act.a6_68a (h : Act) (s : String) : Guard := .all [h.under s,
  f "Ein Antrag nach § 145a Satz 2 wird gestellt" h.application145a s,
  f "Die Aufsichtsstelle hat die Bewährungshilfe gehört" h.officerHeard s]
def Act.a7_68a (h : Act) (s : String) : Guard := .all [h.under s,
  f "Eine Weisung nach § 68b Abs. 2 Satz 2 und 3 ist erteilt" h.instr68b2 s]
def Act.a7s1_68a (h : Act) (s : String) : Guard := .all [h.a7_68a s,
  f "Die forensische Ambulanz handelt im Einvernehmen mit Bewährungshilfe und Aufsichtsstelle" h.agreed s]
def Act.a8s1_68a (h : Act) (s : String) : Guard := .all [h.under s,
  f "Fremde Geheimnisse sind anvertraut oder bekannt geworden" h.secret s,
  f "Die Offenbarung ist notwendig, um der verurteilten Person zu helfen, nicht wieder straffällig zu werden" h.necessaryToHelp s]
def Act.staff (h : Act) (s : String) : Guard := .all [h.under s,
  f "Mitarbeiter der forensischen Ambulanz nach § 203 Abs. 1 Nr. 1, 2 oder 6" h.staff203 s]
def Act.n1_68a (h : Act) (s : String) : Guard := .all [h.staff s,
  f "Die Offenbarung ist notwendig, um die Vorstellungsweisung oder die Behandlungsteilnahme zu überwachen" h.need1 s]
def Act.n2_68a (h : Act) (s : String) : Guard := .all [h.staff s,
  f "Verhalten oder Zustand lassen Maßnahmen nach § 67g, § 67h oder § 68c Abs. 2 oder 3 erforderlich erscheinen" h.need2 s]
def Act.n3_68a (h : Act) (s : String) : Guard := .all [h.staff s,
  f "Die Offenbarung ist zur Abwehr einer erheblichen gegenwärtigen Gefahr für Dritte erforderlich" h.need3 s]
def Act.a8s2_68a (h : Act) (s : String) : Guard := .all [h.staff s, .any [
  f "Offenbarung zur Überwachung (Nr. 1)" h.need1 s, f "Maßnahmen erforderlich (Nr. 2)" h.need2 s, f "Gefahr für Dritte (Nr. 3)" h.need3 s]]
def Act.a8s3_68a (h : Act) (s : String) : Guard := .all [h.staff s,
  .any [f "Maßnahmen erforderlich (Nr. 2)" h.need2 s, f "Gefahr für Dritte (Nr. 3)" h.need3 s],
  f "Die offenbarten Tatsachen werden nur zu den genannten Zwecken verwendet" h.usedOnlyForPurposes s]

/-! ## § 68b -/

def Act.durationOk (h : Act) : Guard :=
  .check "Die Weisung gilt für die Dauer der Führungsaufsicht oder eine kürzere Zeit"
    (match h.instrMonths with | some m => 0 < m && m ≤ h.faMonths | none => false)
def Act.base68b (h : Act) (s : String) : Guard := .all [h.under s, h.durationOk]
def Act.n2_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Die Orte bieten Gelegenheit oder Anreiz zu weiteren Straftaten" h.placeOffers s]
def Act.n3_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Die Personen bieten Gelegenheit oder Anreiz zu weiteren Straftaten" h.personOffers s]
def Act.n4_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Die Tätigkeiten kann die Person nach den Umständen zu Straftaten missbrauchen" h.activityAbuse s]
def Act.n5_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Die Gegenstände bieten Gelegenheit oder Anreiz zu weiteren Straftaten" h.objectOffers s]
def Act.n6_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Die Fahrzeuge kann die Person nach den Umständen zu Straftaten missbrauchen" h.vehicleAbuse s]
def Act.n10_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Aufgrund bestimmter Tatsachen bestehen Gründe für die Annahme, dass der Konsum zu weiteren Straftaten beitragen wird" h.intoxFacts s,
  f "Die Kontrollen sind nicht mit einem körperlichen Eingriff verbunden" h.controlsNoIntervention s]
def Act.twoYear68b (h : Act) (s : String) : Guard := .all [
  f "Freiheits- oder Gesamtfreiheitsstrafe ist vollständig vollstreckt" h.fullyServed s,
  .check "Die Strafe beträgt mindestens zwei Jahre" (24 ≤ h.servedMonths),
  f "Die Straftaten fallen unter den Ersten oder Siebenten Abschnitt des Besonderen Teils" h.sect1or7 s]
def Act.n1_68b3 (h : Act) (s : String) : Guard := .any [
  .all [f "Freiheits- oder Gesamtfreiheitsstrafe ist vollständig vollstreckt" h.fullyServed s,
        .check "Die Strafe beträgt mindestens drei Jahre" (36 ≤ h.servedMonths)],
  h.twoYear68b s,
  f "Die Führungsaufsicht ist auf Grund einer erledigten Maßregel eingetreten" h.measureDone s]
def Act.n2_68b3 (h : Act) (s : String) : Guard := .any [
  f "Straftat der in § 66 Abs. 3 Satz 1 genannten Art" h.kind66 s,
  f "Straftat nach § 129a Abs. 5 Satz 2, auch in Verbindung mit § 129b Abs. 1" h.t129a s]
def Act.n3_68b3 (h : Act) (s : String) : Guard :=
  f "Es besteht die Gefahr weiterer Straftaten der in § 66 Abs. 3 Satz 1 genannten Art" h.dangerKind66 s
def Act.n4_68b3 (h : Act) (s : String) : Guard :=
  f "Die Weisung erscheint erforderlich, um von weiteren Straftaten dieser Art abzuhalten" h.deterrence s
def Act.a1s3_68b (h : Act) (s : String) : Guard := .all [h.n1_68b3 s, h.n2_68b3 s, h.n3_68b3 s, h.n4_68b3 s]
def Act.n12_68b (h : Act) (s : String) : Guard := .all [h.base68b s, h.a1s3_68b s]
def Act.a1s2_68b (h : Act) (s : String) : Guard := .all [h.base68b s,
  f "Das verbotene oder verlangte Verhalten ist genau bestimmt" h.behaviourSpecified s]
def Act.a1s4_68b (h : Act) (s : String) : Guard := .all [h.n1_68b3 s, h.n2_68b3 s]
def Act.a1s5_68b (h : Act) (s : String) : Guard := .any [h.twoYear68b s,
  f "Straftat nach § 129a Abs. 5 Satz 2, auch in Verbindung mit § 129b Abs. 1" h.t129a s]
def Act.a2s3_68b (h : Act) (s : String) : Guard := .all [h.under s,
  f "Eine Therapieweisung ist erteilt" h.therapyInstr s,
  f "Die Betreuung erfolgt durch eine forensische Ambulanz" h.ambulance s]
def Act.a2s4_68b (h : Act) (s : String) : Guard := .all [h.under s,
  .any [f "Heilbehandlung mit körperlichem Eingriff oder Entziehungskur" h.treatmentIntervention s,
        f "Alkohol- oder Suchtmittelkontrollen mit körperlichen Eingriffen" h.controlsIntervention s,
        f "Aufenthalt in einem geeigneten Heim oder einer geeigneten Anstalt" h.placement s],
  f "Einwilligung des Verurteilten" h.consent s]
def Act.a3_68b (h : Act) (s : String) : Guard := .all [h.under s,
  f "An die Lebensführung werden keine unzumutbaren Anforderungen gestellt" h.reasonableDemands s]
def Act.a4_68b (h : Act) (s : String) : Guard := .all [
  f "Mit Eintritt einer neuen Führungsaufsicht endet eine bestehende nach § 68e Abs. 1 Satz 1 Nr. 3" h.newFA s,
  f "Die bisherige Führungsaufsicht endet" h.prevEnded s]
def Act.a5_68b (h : Act) (s : String) : Guard := .all [h.under s,
  .any [f "Betreuung in den Fällen des Absatzes 1 Nr. 11" h.care11 s, f "Behandlung in den Fällen des Absatzes 2" h.treat2 s],
  .neg (f "Die Betreuung oder Behandlung erfolgt durch eine forensische Ambulanz" h.ambulance s)]

/-! ## §§ 68d, 68e -/

def Act.a1_68d (h : Act) (s : String) : Guard := .all [h.under s,
  f "Die Entscheidung gehört zu den in § 68d Abs. 1 genannten" h.listedDecision s,
  f "Die Entscheidung wird nachträglich getroffen, geändert oder aufgehoben" h.subsequent s]
def Act.base12 (h : Act) (s : String) : Guard := .all [h.under s,
  f "Eine Weisung nach § 68b Abs. 1 Satz 1 Nr. 12 besteht" h.instr12 s]
def Act.a2s1_68d (h : Act) (s : String) : Guard := .all [h.base12 s,
  .check "Die Prüfung erfolgt vor Ablauf von zwei Jahren" (match h.reviewMonths with | some m => m < 24 | none => false)]
def Act.a2s2_68d (h : Act) (s : String) : Guard := .all [h.base12 s,
  .check "Die Frist ist höchstens zwei Jahre (Kürzung zulässig)" (optBetween 1 24 h.periodMonths),
  f "Die Frist läuft vom Beginn der Weisung an, nach Ablehnung von der Entscheidung an" h.periodFromStart s]

def Act.intro68e (h : Act) (s : String) : Guard := .all [h.under s,
  .neg (f "Die Führungsaufsicht ist unbefristet" h.unlimitedFA s),
  .neg (f "Die Führungsaufsicht ist nach Aussetzung einer freiheitsentziehenden Maßregel eingetreten" h.afterSusp s)]
def Act.n1_68e (h : Act) (s : String) : Guard := .all [h.intro68e s,
  f "Der Vollzug einer freiheitsentziehenden Maßregel beginnt" h.startMeasure s]
def Act.n2_68e (h : Act) (s : String) : Guard := .all [h.intro68e s,
  f "Der Vollzug einer Freiheitsstrafe, neben der eine Maßregel angeordnet ist, beginnt" h.startPrisonMeasure s]
def Act.n3_68e (h : Act) (s : String) : Guard := .all [h.intro68e s,
  f "Eine neue Führungsaufsicht tritt ein" h.newFA s]
def Act.ends68e (h : Act) (s : String) : Guard := .any [h.n1_68e s, h.n2_68e s, h.n3_68e s]
def Act.a1s2_68e (h : Act) (s : String) : Guard := .all [h.under s,
  f "Eine Freiheitsstrafe oder freiheitsentziehende Maßregel wird vollzogen" h.enforcement s,
  .neg (h.ends68e s)]
def Act.circ68e (h : Act) (s : String) : Guard := .any [
  f "Der Vollzug einer freiheitsentziehenden Maßregel beginnt" h.startMeasure s,
  f "Der Vollzug einer Freiheitsstrafe mit Maßregel beginnt" h.startPrisonMeasure s,
  f "Eine neue Führungsaufsicht tritt ein" h.newFA s]
def Act.a1s3_68e (h : Act) (s : String) : Guard := .all [h.under s,
  f "Die Führungsaufsicht ist nach Aussetzung einer freiheitsentziehenden Maßregel eingetreten" h.afterSusp s,
  h.circ68e s, f "Der Führungsaufsicht bedarf es nicht mehr" h.notNeeded s]
def Act.a1s4_68e (h : Act) (s : String) : Guard := .all [
  f "Eine neue Führungsaufsicht tritt zu einer bestehenden hinzu" h.newFA s,
  f "Die bestehende ist unbefristet oder nach Aussetzung einer Maßregel eingetreten" h.existingUnlimitedOrSusp s,
  f "Der neuen Führungsaufsicht bedarf es neben der bestehenden nicht" h.notNeeded s]
def Act.a2s1_68e (h : Act) (s : String) : Guard := .all [h.under s,
  f "Es ist zu erwarten, dass die verurteilte Person auch ohne Führungsaufsicht keine Straftaten mehr begehen wird" h.prognosisFree s]
def Act.a2s2_68e (h : Act) (s : String) : Guard := .all [h.under s,
  .check "Die gesetzliche Mindestdauer ist abgelaufen" (0 < h.minMonths && h.minMonths ≤ h.elapsedMonths)]
def Act.a2s3_68e (h : Act) (s : String) : Guard := .all [h.under s,
  .check "Die Sperrfrist für Anträge beträgt höchstens sechs Monate" (optBetween 1 6 h.blockMonths)]
def Act.a3_68e (h : Act) (s : String) : Guard := .all [
  f "Unbefristete Führungsaufsicht ist eingetreten" h.unlimitedFA s,
  .any [f "Fall des § 68c Abs. 2 Satz 1" h.case68c2s1 s, f "Fall des § 68c Abs. 3" h.case68c3 s]]
def Act.a3n1_68e (h : Act) (s : String) : Guard := .all [
  f "Unbefristete Führungsaufsicht ist eingetreten" h.unlimitedFA s,
  f "Fall des § 68c Abs. 2 Satz 1" h.case68c2s1 s,
  .check "Die Prüfung erfolgt spätestens mit Verstreichen der Höchstfrist von fünf Jahren" (optBetween 0 60 h.reviewMonths)]
def Act.a3n2_68e (h : Act) (s : String) : Guard := .all [
  f "Unbefristete Führungsaufsicht ist eingetreten" h.unlimitedFA s,
  f "Fall des § 68c Abs. 3" h.case68c3 s,
  .check "Die Prüfung erfolgt vor Ablauf von zwei Jahren" (match h.reviewMonths with | some m => m < 24 | none => false)]
def Act.a3s2_68e (h : Act) (s : String) : Guard := .all [
  f "Das Gericht lehnt die Aufhebung der Führungsaufsicht ab" h.refused s,
  .check "Die erneute Entscheidung erfolgt vor Ablauf von zwei Jahren" (match h.reviewMonths with | some m => m < 24 | none => false)]

/-! ## §§ 68f, 68g, 69b -/

def Act.c68f (h : Act) (s : String) : Guard := .all [
  f "Die Freiheitsstrafe ist vollständig vollstreckt" h.fullyServed s,
  .any [.all [.check "Mindestens zwei Jahre" (24 ≤ h.servedMonths), f "Wegen vorsätzlicher Straftaten" h.intentional s],
        .all [.check "Mindestens ein Jahr" (12 ≤ h.servedMonths), f "Wegen Straftaten der in § 181b genannten Art" h.kind181b s]],
  f "Die verurteilte Person wird aus dem Strafvollzug entlassen" h.released s]
def Act.a1s2_68f (h : Act) (s : String) : Guard := .all [h.c68f s,
  f "Im Anschluss wird eine freiheitsentziehende Maßregel vollzogen" h.measureFollows s]
def Act.a2_68f (h : Act) (s : String) : Guard := .all [h.c68f s,
  f "Es ist zu erwarten, dass die verurteilte Person auch ohne Führungsaufsicht keine Straftaten mehr begehen wird" h.prognosisFree s]

def Act.susp68g (h : Act) (s : String) : Guard := .all [
  .any [f "Strafaussetzung angeordnet" h.suspSentence s, f "Aussetzung des Strafrestes angeordnet" h.suspRemainder s,
        f "Berufsverbot zur Bewährung ausgesetzt" h.suspBan s],
  f "Die verurteilte Person steht zugleich unter Führungsaufsicht" h.underFA s]
def Act.a1s2_68g (h : Act) (s : String) : Guard := .all [h.susp68g s,
  .check "Die Führungsaufsicht endet nicht vor Ablauf der Bewährungszeit" (0 < h.probationEndDay && h.probationEndDay ≤ h.faEndDay)]
def Act.a2s1_68g (h : Act) (s : String) : Guard := .all [h.susp68g s,
  f "Aussetzung und Führungsaufsicht beruhen auf derselben Tat" h.sameOffence s]
def Act.a2s2_68g (h : Act) (s : String) : Guard := .all [h.a2s1_68g s,
  f "Das Gericht bestimmt, dass die Führungsaufsicht ruht" h.restOrdered s,
  .check "Die Bewährungszeit wird nicht in die Dauer der Führungsaufsicht eingerechnet" (h.countedMonths == some 0)]
def Act.a3s1_68g (h : Act) (s : String) : Guard := .all [
  .check "Die Bewährungszeit ist abgelaufen" (0 < h.probationEndDay && h.probationEndDay < h.todayDay),
  .any [f "Die Strafe ist erlassen" h.remitted s, f "Der Strafrest ist erlassen" h.remittedRest s,
        f "Das Berufsverbot ist für erledigt erklärt" h.banDone s],
  f "Die Führungsaufsicht ist wegen derselben Tat angeordnet" h.sameOffence s]
def Act.a3s2_68g (h : Act) (s : String) : Guard := .all [h.a3s1_68g s,
  f "Die Führungsaufsicht ist unbefristet" h.unlimitedFA s]

def Act.base69b (h : Act) (s : String) : Guard := .all [
  f "Der Täter darf auf Grund einer ausländischen Fahrerlaubnis im Inland Kraftfahrzeuge führen" h.foreignLicence s,
  f "Eine deutsche Behörde hat keine Fahrerlaubnis erteilt" h.noGermanLicence s,
  f "Die Fahrerlaubnis ist entzogen" h.withdrawn s]
def Act.a1s2_69b (h : Act) (s : String) : Guard := .all [h.base69b s, f "Die Entscheidung ist rechtskräftig" h.judgmentFinal s]
def Act.a1s3_69b (h : Act) (s : String) : Guard := .all [h.base69b s,
  .check "Die Sperre läuft" (h.blockStartDay ≤ h.todayDay && h.todayDay ≤ h.blockEndDay && 0 < h.blockEndDay)]
def Act.a2s1_69b (h : Act) (s : String) : Guard := .all [h.base69b s,
  f "Der Führerschein ist von einer Behörde eines EU- oder EWR-Staates ausgestellt" h.euLicence s,
  f "Der Inhaber hat seinen ordentlichen Wohnsitz im Inland" h.residenceInland s]
def Act.a2s2_69b (h : Act) (s : String) : Guard := .all [h.base69b s,
  .neg (f "Der Führerschein ist von einer Behörde eines EU- oder EWR-Staates ausgestellt" h.euLicence s)]

/-! ## §§ 70, 70a -/

def Act.base70 (h : Act) (s : String) : Guard := .all [
  f "Rechtswidrige Tat" h.unlawfulAct s,
  .any [f "Missbrauch des Berufs oder Gewerbes" h.abuseProfession s, f "Grobe Verletzung der damit verbundenen Pflichten" h.grossDutyBreach s],
  .any [f "Der Täter wird verurteilt" h.convicted s, f "Die Schuldunfähigkeit ist erwiesen oder nicht auszuschließen" h.schuldunfaehig s]]
def Act.a1s1_70 (h : Act) (s : String) : Guard := .all [h.base70 s,
  f "Die Gesamtwürdigung lässt die Gefahr erheblicher rechtswidriger Taten erkennen" h.dangerBan s,
  .check "Die Dauer beträgt ein bis fünf Jahre" (12 ≤ h.banMonths && h.banMonths ≤ 60)]
def Act.a1s2_70 (h : Act) (s : String) : Guard := .all [h.base70 s,
  f "Die Gesamtwürdigung lässt die Gefahr erheblicher rechtswidriger Taten erkennen" h.dangerBan s,
  f "Die gesetzliche Höchstfrist reicht zur Abwehr der Gefahr nicht aus" h.maxNotEnough s]
def Act.minBan (h : Act) : Nat := max 3 (12 - h.provMonths)
def Act.a2s1_70 (h : Act) (s : String) : Guard := .all [
  f "Die Ausübung war vorläufig verboten (§ 132a StPO)" h.provisional s,
  .check "Das vorläufige Verbot war wirksam" (0 < h.provMonths),
  .check "Die Dauer erreicht das um die Zeit des vorläufigen Verbots verkürzte Mindestmaß" (12 - h.provMonths ≤ h.banMonths)]
def Act.a2s2_70 (h : Act) (s : String) : Guard := .all [
  f "Die Ausübung war vorläufig verboten (§ 132a StPO)" h.provisional s,
  .check "Die Dauer unterschreitet drei Monate nicht" (h.minBan ≤ h.banMonths)]
def Act.a3_70 (h : Act) (s : String) : Guard := .all [
  f "Das Verbot ist wirksam" h.banInForce s,
  .any [f "Der Täter übt die Tätigkeit für einen anderen aus" h.exercisesForOther s,
        f "Der Täter lässt sie durch eine von seinen Weisungen abhängige Person ausüben" h.exercisesThroughDependent s]]
def Act.a4s1_70 (h : Act) (s : String) : Guard := f "Das Urteil ist rechtskräftig" h.judgmentFinal s
def Act.provAfter (h : Act) : Nat := h.provEndDay - max h.provStartDay h.pronouncementDay
def Act.a4s2_70 (h : Act) (s : String) : Guard := .all [
  f "Ein vorläufiges Berufsverbot war wegen der Tat angeordnet" h.provisional s,
  .check "Zeit nach der Verkündung des Urteils ist verstrichen" (0 < h.provAfter)]
def Act.a4s3_70 (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist auf behördliche Anordnung in einer Anstalt verwahrt worden" h.custody s,
  .check "Die Verwahrungszeit ist festgestellt" (0 < h.custodyDays)]

def Act.a1_70a (h : Act) (s : String) : Guard := .all [
  f "Ein Berufsverbot ist angeordnet" h.banOrdered s,
  f "Es besteht Grund zu der Annahme, dass die Gefahr nicht mehr besteht" h.noLongerDanger s]
def Act.counted (h : Act) : Nat := h.runMonths + h.provCreditedMonths - h.custodyMonths
def Act.a2s1_70a (h : Act) (s : String) : Guard := .all [
  f "Ein Berufsverbot ist angeordnet" h.banOrdered s,
  .check "Das Verbot hat, ohne Verwahrungszeit und mit vorläufigem Verbot, ein Jahr gedauert" (12 ≤ h.counted)]
def Act.a2s2_70a (h : Act) (s : String) : Guard := .all [
  f "Ein vorläufiges Berufsverbot war angeordnet" h.provisional s,
  .check "Es wird eine Zeit eingerechnet" (0 < h.provCreditedMonths)]
def Act.a2s3_70a (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist auf behördliche Anordnung in einer Anstalt verwahrt worden" h.custody s,
  .check "Die Verwahrungszeit liegt innerhalb der Verbotsdauer" (0 < h.custodyMonths && h.custodyMonths ≤ h.runMonths)]
def Act.a3s1_70a (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot wird zur Bewährung ausgesetzt" h.suspendedBan s,
  .check "Die Bewährungszeit beträgt zwei bis fünf Jahre (§ 56a Abs. 1 Satz 2)" (24 ≤ h.probationMonths && h.probationMonths ≤ 60)]
def Act.a3s2_70a (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot wird zur Bewährung ausgesetzt" h.suspendedBan s,
  f "Eine Freiheitsstrafe oder Maßregel wegen der Tat wird vollzogen" h.enforcedForOffence s,
  .check "Die Bewährungszeit verlängert sich um die Vollzugszeit"
    (0 < h.enforcedMonths && h.extendedProbationMonths == h.probationMonths + h.enforcedMonths)]

/-! ## § 70b -/

def Act.n1_70b (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot ist zur Bewährung ausgesetzt" h.suspendedBan s,
  f "Die Person begeht in der Bewährungszeit eine rechtswidrige Tat" h.offenceInProbation s,
  .any [f "Missbrauch des Berufs oder Gewerbes" h.abuseProfession s, f "Grobe Verletzung der damit verbundenen Pflichten" h.grossDutyBreach s]]
def Act.n2_70b (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot ist zur Bewährung ausgesetzt" h.suspendedBan s,
  .any [f "Gröblicher Verstoß gegen eine Weisung" h.instrBreachGross s, f "Beharrlicher Verstoß gegen eine Weisung" h.instrBreachPersistent s]]
def Act.n3_70b (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot ist zur Bewährung ausgesetzt" h.suspendedBan s,
  f "Beharrliches Entziehen der Aufsicht und Leitung der Bewährungshilfe" h.evadesSupervision s]
def Act.ground70b (h : Act) (s : String) : Guard := .any [h.n1_70b s, h.n2_70b s, h.n3_70b s]
def Act.a1s1_70b (h : Act) (s : String) : Guard := h.ground70b s
def Act.a1t_70b (h : Act) (s : String) : Guard := .all [h.ground70b s,
  f "Es ergibt sich, dass der Zweck des Berufsverbots dessen weitere Anwendung erfordert" h.purposeRequires s]
def Act.a2_70b (h : Act) (s : String) : Guard := .all [
  f "Das Berufsverbot ist zur Bewährung ausgesetzt" h.suspendedBan s,
  f "Umstände werden während der Bewährungszeit bekannt" h.knownCircumstances s,
  f "Die Umstände hätten zur Versagung der Aussetzung geführt" h.wouldHaveRefused s,
  f "Der Zweck der Maßregel erfordert die weitere Anwendung des Berufsverbots" h.purposeRequires s]
def Act.a3_70b (h : Act) (s : String) : Guard := .all [
  f "Die Aussetzung des Berufsverbots wird widerrufen" h.revoked s,
  .check "Die Aussetzungszeit wird nicht in die Verbotsfrist eingerechnet" (0 < h.suspensionMonths && h.creditedSuspension == some 0)]
def Act.a4_70b (h : Act) (s : String) : Guard :=
  f "Leistungen zur Erfüllung von Weisungen oder Zusagen sind erbracht" h.performed s
def Act.a5_70b (h : Act) (s : String) : Guard := .all [
  .check "Die Bewährungszeit ist abgelaufen" (0 < h.probationEndDay && h.probationEndDay < h.todayDay),
  f "Das Berufsverbot ist zur Bewährung ausgesetzt" h.suspendedBan s,
  .neg (f "Die Aussetzung ist widerrufen" h.revoked s)]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-66c-1" s66c_1 "Die Einrichtung erfüllt die Anforderungen an Betreuung, Unterbringung und Entlassungsvorbereitung" (h.a1_66c s66c_1),
   b "stgb-66c-n1" s66c_n1 "Betreuung auf der Grundlage von Untersuchung und Vollzugsplan, mit dem Ziel baldiger Aussetzung" (h.n1_66c s66c_n1),
   b "stgb-66c-n2" s66c_n2 "Belastungsarme, angepasste und vom Strafvollzug getrennte Unterbringung" (h.n2_66c s66c_n2),
   b "stgb-66c-n3" s66c_n3 "Vollzugsöffnung, Entlassungsvorbereitung und Nachsorge" (h.n3_66c s66c_n3),
   b "stgb-66c-2" s66c_2 "Pflicht, schon im Strafvollzug eine Betreuung anzubieten" (h.a2_66c s66c_2),
   b "stgb-68-1" s68_1 "Kann-Vorschrift: Führungsaufsicht neben zeitiger Freiheitsstrafe von mindestens sechs Monaten" (h.a1_68 s68_1),
   b "stgb-68-2" s68_2 "Die Führungsaufsicht kraft Gesetzes bleibt unberührt" (h.a2_68 s68_2),
   b "stgb-68a-1" s68a_1 "Aufsichtsstelle und Bewährungshilfe für die Dauer der Führungsaufsicht" (h.a1_68a s68a_1),
   b "stgb-68a-2" s68a_2 "Helfende und betreuende Unterstützung im Einvernehmen" (h.a2_68a s68a_2),
   b "stgb-68a-3" s68a_3 "Überwachung durch die Aufsichtsstelle" (h.a3_68a s68a_3),
   b "stgb-68a-4" s68a_4 "Das Gericht entscheidet mangels Einvernehmens" (h.a4_68a s68a_4),
   b "stgb-68a-5" s68a_5 "Kann-Vorschrift: Anweisungen an Aufsichtsstelle und Bewährungshilfe" (h.under s68a_5),
   b "stgb-68a-6" s68a_6 "Anhörung der Bewährungshilfe vor dem Antrag; Absatz 4 gilt nicht" (h.a6_68a s68a_6),
   b "stgb-68a-7a" s68a_7a "Die forensische Ambulanz steht helfend und betreuend zur Seite" (h.a7s1_68a s68a_7a),
   b "stgb-68a-7b" s68a_7b "Absätze 3 und 6 gelten auch für die forensische Ambulanz" (h.a7_68a s68a_7b),
   b "stgb-68a-8a" s68a_8a "Pflicht zur gegenseitigen Offenbarung fremder Geheimnisse" (h.a8s1_68a s68a_8a),
   b "stgb-68a-8b" s68a_8b "Pflicht der Ambulanz-Mitarbeiter zur Offenbarung gegenüber Aufsichtsstelle und Gericht" (h.a8s2_68a s68a_8b),
   b "stgb-68a-8n1" s68a_8n1 "Offenbarung zur Überwachung der Vorstellungsweisung oder Behandlung" (h.n1_68a s68a_8n1),
   b "stgb-68a-8n2" s68a_8n2 "Offenbarung, weil Maßnahmen erforderlich erscheinen" (h.n2_68a s68a_8n2),
   b "stgb-68a-8n3" s68a_8n3 "Offenbarung zur Abwehr einer erheblichen gegenwärtigen Gefahr für Dritte" (h.n3_68a s68a_8n3),
   b "stgb-68a-8c" s68a_8c "Verwendungsbeschränkung für offenbarte Tatsachen" (h.a8s3_68a s68a_8c),
   b "stgb-68b-1" s68b_1 "Kann-Vorschrift: Weisungen für die Dauer der Führungsaufsicht oder kürzer" (h.base68b s68b_1),
   b "stgb-68b-1n1" s68b_1n1 "Kann-Vorschrift: Aufenthaltsbereich" (h.base68b s68b_1n1),
   b "stgb-68b-1n2" s68b_1n2 "Kann-Vorschrift: Aufenthaltsverbot an bestimmten Orten" (h.n2_68b s68b_1n2),
   b "stgb-68b-1n3" s68b_1n3 "Kann-Vorschrift: Kontaktverbot" (h.n3_68b s68b_1n3),
   b "stgb-68b-1n4" s68b_1n4 "Kann-Vorschrift: Tätigkeitsverbot" (h.n4_68b s68b_1n4),
   b "stgb-68b-1n5" s68b_1n5 "Kann-Vorschrift: Besitzverbot" (h.n5_68b s68b_1n5),
   b "stgb-68b-1n6" s68b_1n6 "Kann-Vorschrift: Fahrzeugverbot" (h.n6_68b s68b_1n6),
   b "stgb-68b-1n7" s68b_1n7 "Kann-Vorschrift: Meldepflicht" (h.base68b s68b_1n7),
   b "stgb-68b-1n8" s68b_1n8 "Kann-Vorschrift: Meldung von Wohnungs- und Arbeitsplatzwechsel" (h.base68b s68b_1n8),
   b "stgb-68b-1n9" s68b_1n9 "Kann-Vorschrift: Meldung bei der Arbeitsvermittlung" (h.base68b s68b_1n9),
   b "stgb-68b-1n10" s68b_1n10 "Kann-Vorschrift: Abstinenzweisung mit Kontrollen" (h.n10_68b s68b_1n10),
   b "stgb-68b-1n11" s68b_1n11 "Kann-Vorschrift: Vorstellungsweisung" (h.base68b s68b_1n11),
   b "stgb-68b-1n12" s68b_1n12 "Kann-Vorschrift: elektronische Aufenthaltsüberwachung" (h.n12_68b s68b_1n12),
   b "stgb-68b-1s2" s68b_1s2 "Das verbotene oder verlangte Verhalten ist genau zu bestimmen" (h.a1s2_68b s68b_1s2),
   b "stgb-68b-1s3" s68b_1s3 "Die elektronische Aufenthaltsüberwachung ist unter den vier Voraussetzungen zulässig" (h.a1s3_68b s68b_1s3),
   b "stgb-68b-1s3n1" s68b_1s3n1 s!"Führungsaufsicht nach vollständiger Vollstreckung ({h.servedMonths} Monate) oder erledigter Maßregel" (h.n1_68b3 s68b_1s3n1),
   b "stgb-68b-1s3n2" s68b_1s3n2 "Strafe oder Unterbringung wegen Straftaten der in § 66 Abs. 3 Satz 1 genannten Art" (h.n2_68b3 s68b_1s3n2),
   b "stgb-68b-1s3n3" s68b_1s3n3 "Gefahr weiterer Straftaten der in § 66 Abs. 3 Satz 1 genannten Art" (h.n3_68b3 s68b_1s3n3),
   b "stgb-68b-1s3n4" s68b_1s3n4 "Die Weisung erscheint zur Abschreckung durch Datenverwendung erforderlich" (h.n4_68b3 s68b_1s3n4),
   b "stgb-68b-1s4" s68b_1s4 "Satz 3 Nr. 1 und 2 liegen unabhängig vom Ende der Führungsaufsicht vor" (h.a1s4_68b s68b_1s4),
   b "stgb-68b-1s5" s68b_1s5 "Zwei Jahre genügen bei Straftaten des Ersten oder Siebenten Abschnitts; § 129a Abs. 5 Satz 2 zählt dazu" (h.a1s5_68b s68b_1s5),
   b "stgb-68b-2s1" s68b_2s1 "Kann-Vorschrift: weitere Weisungen" (h.base68b s68b_2s1),
   b "stgb-68b-2s2" s68b_2s2 "Kann-Vorschrift: Therapieweisung" (h.base68b s68b_2s2),
   b "stgb-68b-2s3" s68b_2s3 "Betreuung und Behandlung durch eine forensische Ambulanz" (h.a2s3_68b s68b_2s3),
   b "stgb-68b-2s4" s68b_2s4 "Einwilligung für Heilbehandlung, Kontrollen mit Eingriff und Heimaufenthalt" (h.a2s4_68b s68b_2s4),
   b "stgb-68b-3" s68b_3 "Keine unzumutbaren Anforderungen an die Lebensführung" (h.a3_68b s68b_3),
   b "stgb-68b-4" s68b_4 "Die früheren Weisungen sind einzubeziehen" (h.a4_68b s68b_4),
   b "stgb-68b-5" s68b_5 "§ 68a Abs. 8 gilt entsprechend" (h.a5_68b s68b_5),
   b "stgb-68d-1" s68d_1 "Kann-Vorschrift: nachträgliche Entscheidung" (h.a1_68d s68d_1),
   b "stgb-68d-2a" s68d_2a s!"Prüfung der Überwachungsweisung nach {h.reviewMonths.getD 0} Monaten, vor Ablauf von zwei Jahren" (h.a2s1_68d s68d_2a),
   b "stgb-68d-2b" s68d_2b "Die Frist darf gekürzt werden und läuft vom Beginn an" (h.a2s2_68d s68d_2b),
   b "stgb-68e-1" s68e_1 "Befristete Führungsaufsicht, die nicht nach Aussetzung einer Maßregel eingetreten ist, kann enden" (h.intro68e s68e_1),
   b "stgb-68e-1n1" s68e_1n1 "Die Führungsaufsicht endet mit dem Beginn des Vollzugs einer Maßregel" (h.n1_68e s68e_1n1),
   b "stgb-68e-1n2" s68e_1n2 "Die Führungsaufsicht endet mit dem Beginn des Vollzugs einer Freiheitsstrafe mit Maßregel" (h.n2_68e s68e_1n2),
   b "stgb-68e-1n3" s68e_1n3 "Die Führungsaufsicht endet mit dem Eintritt einer neuen Führungsaufsicht" (h.n3_68e s68e_1n3),
   b "stgb-68e-1s2" s68e_1s2 "Die Führungsaufsicht ruht während des Vollzugs" (h.a1s2_68e s68e_1s2),
   b "stgb-68e-1s3" s68e_1s3 "Das Gericht ordnet das Entfallen der Führungsaufsicht an" (h.a1s3_68e s68e_1s3),
   b "stgb-68e-1s4" s68e_1s4 "Das Gericht ordnet das Entfallen der neuen Führungsaufsicht an" (h.a1s4_68e s68e_1s4),
   b "stgb-68e-2s1" s68e_2s1 "Das Gericht hebt die Führungsaufsicht auf" (h.a2s1_68e s68e_2s1),
   b "stgb-68e-2s2" s68e_2s2 s!"Aufhebung zulässig: {h.elapsedMonths} Monate verstrichen, Mindestdauer {h.minMonths} Monate" (h.a2s2_68e s68e_2s2),
   b "stgb-68e-2s3" s68e_2s3 "Kann-Vorschrift: Sperrfrist für Anträge von höchstens sechs Monaten" (h.a2s3_68e s68e_2s3),
   b "stgb-68e-3s1" s68e_3s1 "Das Gericht prüft, ob die Aufhebung geboten ist" (h.a3_68e s68e_3s1),
   b "stgb-68e-3n1" s68e_3n1 "Prüfung spätestens mit Verstreichen der Höchstfrist von fünf Jahren" (h.a3n1_68e s68e_3n1),
   b "stgb-68e-3n2" s68e_3n2 "Prüfung vor Ablauf von zwei Jahren" (h.a3n2_68e s68e_3n2),
   b "stgb-68e-3s2" s68e_3s2 "Erneute Entscheidung vor Ablauf von zwei Jahren" (h.a3s2_68e s68e_3s2),
   b "stgb-68f-1s1" s68f_1s1 "Führungsaufsicht tritt mit der Entlassung ein" (h.c68f s68f_1s1),
   b "stgb-68f-1s2" s68f_1s2 "Keine Führungsaufsicht kraft Gesetzes, weil eine Maßregel folgt" (h.a1s2_68f s68f_1s2),
   b "stgb-68f-2" s68f_2 "Das Gericht ordnet das Entfallen der Maßregel an" (h.a2_68f s68f_2),
   b "stgb-68g-1s1" s68g_1s1 "Für Aufsicht und Weisungen gelten nur die §§ 68a und 68b" (h.susp68g s68g_1s1),
   b "stgb-68g-1s2" s68g_1s2 s!"Führungsaufsicht bis Tag {h.faEndDay}, Bewährungszeit bis Tag {h.probationEndDay}" (h.a1s2_68g s68g_1s2),
   b "stgb-68g-2s1" s68g_2s1 "Kann-Vorschrift: Ruhen der Führungsaufsicht bis zum Ablauf der Bewährungszeit" (h.a2s1_68g s68g_2s1),
   b "stgb-68g-2s2" s68g_2s2 "Die Bewährungszeit wird nicht eingerechnet" (h.a2s2_68g s68g_2s2),
   b "stgb-68g-3s1" s68g_3s1 "Die Führungsaufsicht endet mit Erlass oder Erledigung" (h.a3s1_68g s68g_3s1),
   b "stgb-68g-3s2" s68g_3s2 "Die unbefristete Führungsaufsicht endet nicht" (h.a3s2_68g s68g_3s2),
   b "stgb-69b-1s1" s69b_1s1 "Die Entziehung wirkt als Aberkennung des Rechts, von der ausländischen Fahrerlaubnis im Inland Gebrauch zu machen" (h.base69b s69b_1s1),
   b "stgb-69b-1s2" s69b_1s2 "Das Recht zum Führen im Inland erlischt mit der Rechtskraft" (h.a1s2_69b s69b_1s2),
   b "stgb-69b-1s3" s69b_1s3 s!"Während der Sperre (Tag {h.blockStartDay} bis {h.blockEndDay}) kein Gebrauch und keine Erteilung" (h.a1s3_69b s69b_1s3),
   b "stgb-69b-2s1" s69b_2s1 "Der Führerschein wird im Urteil eingezogen und an die ausstellende Behörde zurückgesandt" (h.a2s1_69b s69b_2s1),
   b "stgb-69b-2s2" s69b_2s2 "Entziehung und Sperre werden im Führerschein vermerkt" (h.a2s2_69b s69b_2s2),
   b "stgb-70-1s1" s70_1s1 s!"Kann-Vorschrift: Berufsverbot für {h.banMonths} Monate" (h.a1s1_70 s70_1s1),
   b "stgb-70-1s2" s70_1s2 "Kann-Vorschrift: Berufsverbot für immer" (h.a1s2_70 s70_1s2),
   b "stgb-70-2s1" s70_2s1 s!"Mindestmaß verkürzt sich um {h.provMonths} Monate auf {12 - h.provMonths} Monate" (h.a2s1_70 s70_2s1),
   b "stgb-70-2s2" s70_2s2 s!"Mindestmaß nach Verkürzung: {h.minBan} Monate" (h.a2s2_70 s70_2s2),
   b "stgb-70-3" s70_3 "Die Ausübung für einen anderen oder durch eine abhängige Person ist verboten" (h.a3_70 s70_3),
   b "stgb-70-4s1" s70_4s1 "Das Berufsverbot wird mit der Rechtskraft wirksam" (h.a4s1_70 s70_4s1),
   b "stgb-70-4s2" s70_4s2 s!"Eingerechnet werden {h.provAfter} Tage nach der Verkündung" (h.a4s2_70 s70_4s2),
   b "stgb-70-4s3" s70_4s3 s!"Verwahrungszeit von {h.custodyDays} Tagen wird nicht eingerechnet" (h.a4s3_70 s70_4s3),
   b "stgb-70a-1" s70a_1 "Kann-Vorschrift: Aussetzung des Berufsverbots zur Bewährung" (h.a1_70a s70a_1),
   b "stgb-70a-2s1" s70a_2s1 s!"Angerechnete Verbotsdauer: {h.counted} Monate" (h.a2s1_70a s70a_2s1),
   b "stgb-70a-2s2" s70a_2s2 s!"Eingerechnet werden {h.provCreditedMonths} Monate vorläufiges Berufsverbot" (h.a2s2_70a s70a_2s2),
   b "stgb-70a-2s3" s70a_2s3 s!"Verwahrungszeit von {h.custodyMonths} Monaten wird nicht eingerechnet" (h.a2s3_70a s70a_2s3),
   b "stgb-70a-3s1" s70a_3s1 "Bewährungszeit von zwei bis fünf Jahren nach § 56a" (h.a3s1_70a s70a_3s1),
   b "stgb-70a-3s2" s70a_3s2 s!"Bewährungszeit verlängert sich auf {h.probationMonths + h.enforcedMonths} Monate" (h.a3s2_70a s70a_3s2),
   b "stgb-70b-1s1" s70b_1s1 "Widerruf der Aussetzung des Berufsverbots" (h.a1s1_70b s70b_1s1),
   b "stgb-70b-1n1" s70b_1n1 "Widerrufsgrund: rechtswidrige Tat unter Missbrauch des Berufs" (h.n1_70b s70b_1n1),
   b "stgb-70b-1n2" s70b_1n2 "Widerrufsgrund: Verstoß gegen eine Weisung" (h.n2_70b s70b_1n2),
   b "stgb-70b-1n3" s70b_1n3 "Widerrufsgrund: Entziehen der Aufsicht und Leitung" (h.n3_70b s70b_1n3),
   b "stgb-70b-1t" s70b_1t "Widerruf, weil der Zweck des Berufsverbots dessen weitere Anwendung erfordert" (h.a1t_70b s70b_1t),
   b "stgb-70b-2" s70b_2 "Widerruf auf Grund bekannt gewordener Umstände" (h.a2_70b s70b_2),
   b "stgb-70b-3" s70b_3 s!"Aussetzungszeit von {h.suspensionMonths} Monaten wird nicht eingerechnet" (h.a3_70b s70b_3),
   b "stgb-70b-4" s70b_4 "Erbrachte Leistungen werden nicht erstattet" (h.a4_70b s70b_4),
   b "stgb-70b-5" s70b_5 "Das Gericht erklärt das Berufsverbot für erledigt" (h.a5_70b s70b_5)]

namespace Examples

/-- Alle Tatsachen festgestellt, alle Fristen und Höchstmaße eingehalten. -/
def full : Act := {
  actor := "Anna Meier",
  svHousing := .yes, examAndPlan := .yes, offersCare := .yes, careSuited := .yes, careAims := .yes, burdenLeast := .yes, adapted := .yes,
  securityObstacle := .yes, separated := .yes, treatmentElse := .yes, opening := .yes, compelling := .yes, aftercare := .yes, ordJudgment := .yes,
  ordReserved := .yes, ordSubsequent := .yes, reservedInJudgment := .yes, lawProvides := .yes, fixedTerm := .yes, sentenceMonths := 6,
  dangerOffences := .yes, byLaw := .yes, underFA := .yes, officerAppointed := .yes, agreed := .yes, oversightWithCourt := .yes,
  officerSupports := .yes, application145a := .yes, officerHeard := .yes, instr68b2 := .yes, secret := .yes, necessaryToHelp := .yes, staff203 := .yes,
  need1 := .yes, need2 := .yes, need3 := .yes, usedOnlyForPurposes := .yes, instrMonths := some 36, faMonths := 60, placeOffers := .yes,
  personOffers := .yes, activityAbuse := .yes, objectOffers := .yes, vehicleAbuse := .yes, intoxFacts := .yes, controlsNoIntervention := .yes,
  behaviourSpecified := .yes, fullyServed := .yes, servedMonths := 36, measureDone := .yes, sect1or7 := .yes, kind66 := .yes, t129a := .yes,
  dangerKind66 := .yes, deterrence := .yes, therapyInstr := .yes, ambulance := .yes, treatmentIntervention := .yes, controlsIntervention := .yes,
  placement := .yes, consent := .yes, reasonableDemands := .yes, newFA := .yes, prevEnded := .yes, prevIncluded := .yes, care11 := .yes,
  treat2 := .yes, listedDecision := .yes, subsequent := .yes, instr12 := .yes, reviewMonths := some 23, periodMonths := some 24,
  periodFromStart := .yes, unlimitedFA := .yes, afterSusp := .yes, startMeasure := .yes, startPrisonMeasure := .yes, enforcement := .yes,
  notNeeded := .yes, existingUnlimitedOrSusp := .yes, prognosisFree := .yes, elapsedMonths := 24, minMonths := 24, blockMonths := some 6,
  case68c2s1 := .yes, case68c3 := .yes, refused := .yes, intentional := .yes, kind181b := .yes, released := .yes, measureFollows := .yes,
  suspSentence := .yes, suspRemainder := .yes, suspBan := .yes, sameOffence := .yes, restOrdered := .yes, countedMonths := some 0, remitted := .yes,
  remittedRest := .yes, banDone := .yes, faEndDay := 1000, probationEndDay := 800, todayDay := 900, foreignLicence := .yes, noGermanLicence := .yes,
  withdrawn := .yes, judgmentFinal := .yes, blockStartDay := 100, blockEndDay := 1000, euLicence := .yes, residenceInland := .yes, unlawfulAct := .yes,
  abuseProfession := .yes, grossDutyBreach := .yes, convicted := .yes, schuldunfaehig := .yes, dangerBan := .yes, banMonths := 24,
  maxNotEnough := .yes, provisional := .yes, provMonths := 2, banInForce := .yes, exercisesForOther := .yes, exercisesThroughDependent := .yes,
  provStartDay := 100, provEndDay := 200, pronouncementDay := 150, custody := .yes, custodyDays := 30, banOrdered := .yes, noLongerDanger := .yes,
  runMonths := 14, provCreditedMonths := 2, custodyMonths := 3, suspendedBan := .yes, probationMonths := 36, enforcedForOffence := .yes,
  enforcedMonths := 6, extendedProbationMonths := 42, offenceInProbation := .yes, instrBreachGross := .yes, instrBreachPersistent := .yes,
  evadesSupervision := .yes, purposeRequires := .yes, knownCircumstances := .yes, wouldHaveRefused := .yes, revoked := .yes, suspensionMonths := 12,
  creditedSuspension := some 0, performed := .yes }
def limited : Act := { full with unlimitedFA := .no, afterSusp := .no }
def resting : Act := { limited with startMeasure := .no, startPrisonMeasure := .no, newFA := .no }

theorem unterbringung_and_fuehrungsaufsicht_need_the_facility_features_and_the_six_month_sentence :
    (full.a1_66c s66c_1).established ∧
    (({ full with offersCare := .no } : Act).n1_66c s66c_n1).established == false ∧
    (({ full with offersCare := .no } : Act).a1_66c s66c_1).established == false ∧
    (({ full with adapted := .no } : Act).n2_66c s66c_n2).established ∧
    (({ full with adapted := .no, securityObstacle := .no } : Act).n2_66c s66c_n2).established == false ∧
    (({ full with separated := .no, treatmentElse := .no } : Act).n2_66c s66c_n2).established == false ∧
    (({ full with opening := .no } : Act).n3_66c s66c_n3).established ∧
    (({ full with opening := .no, compelling := .unknown } : Act).n3_66c s66c_n3).established == false ∧
    (({ full with svHousing := .unknown } : Act).n3_66c s66c_n3).established == false ∧
    (full.a2_66c s66c_2).established ∧
    (({ full with ordJudgment := .no, ordReserved := .no, ordSubsequent := .no } : Act).a2_66c s66c_2).established ∧
    (({ full with ordJudgment := .no, ordReserved := .no, ordSubsequent := .no, reservedInJudgment := .no } : Act).a2_66c s66c_2).established == false ∧
    (full.a1_68 s68_1).established ∧
    (({ full with sentenceMonths := 5 } : Act).a1_68 s68_1).established == false ∧
    (({ full with fixedTerm := .no } : Act).a1_68 s68_1).established == false ∧
    (({ full with lawProvides := .unknown } : Act).a1_68 s68_1).established == false ∧
    (full.a2_68 s68_2).established ∧
    (({ full with byLaw := .no } : Act).a2_68 s68_2).established == false ∧
    (full.a1_68a s68a_1).established ∧
    (({ full with officerAppointed := .unknown } : Act).a1_68a s68a_1).established == false ∧
    (({ full with agreed := .no } : Act).a4_68a s68a_4).established ∧
    (full.a4_68a s68a_4).established == false ∧
    (({ full with agreed := .unknown } : Act).a4_68a s68a_4).established == false ∧
    (({ full with agreed := .no } : Act).a2_68a s68a_2).established == false ∧
    (full.a6_68a s68a_6).established ∧
    (({ full with officerHeard := .no } : Act).a6_68a s68a_6).established == false ∧
    (full.a8s1_68a s68a_8a).established ∧
    (({ full with necessaryToHelp := .no } : Act).a8s1_68a s68a_8a).established == false ∧
    (full.a8s2_68a s68a_8b).established ∧
    (({ full with need1 := .no, need2 := .no } : Act).a8s2_68a s68a_8b).established ∧
    (({ full with need1 := .no, need2 := .no, need3 := .no } : Act).a8s2_68a s68a_8b).established == false ∧
    (full.a8s3_68a s68a_8c).established ∧
    (({ full with need1 := .no } : Act).a8s3_68a s68a_8c).established ∧
    (({ full with need2 := .no, need3 := .no } : Act).a8s3_68a s68a_8c).established == false ∧
    (({ full with usedOnlyForPurposes := .no } : Act).a8s3_68a s68a_8c).established == false ∧
    (({ full with staff203 := .no } : Act).n2_68a s68a_8n2).established == false := by
  decide +kernel

theorem weisungen_need_the_duration_the_listed_danger_and_the_three_year_limit_for_the_electronic_monitoring :
    (full.base68b s68b_1).established ∧
    (({ full with instrMonths := some 60 } : Act).base68b s68b_1).established ∧
    (({ full with instrMonths := some 61 } : Act).base68b s68b_1).established == false ∧
    (({ full with instrMonths := some 0 } : Act).base68b s68b_1).established == false ∧
    (({ full with instrMonths := none } : Act).base68b s68b_1).established == false ∧
    (({ full with underFA := .no } : Act).base68b s68b_1).established == false ∧
    (({ full with placeOffers := .no } : Act).n2_68b s68b_1n2).established == false ∧
    (full.n10_68b s68b_1n10).established ∧
    (({ full with intoxFacts := .unknown } : Act).n10_68b s68b_1n10).established == false ∧
    (({ full with controlsNoIntervention := .no } : Act).n10_68b s68b_1n10).established == false ∧
    (full.n1_68b3 s68b_1s3n1).established ∧
    (({ full with servedMonths := 24, measureDone := .no } : Act).n1_68b3 s68b_1s3n1).established ∧
    (({ full with servedMonths := 35, measureDone := .no, sect1or7 := .no } : Act).n1_68b3 s68b_1s3n1).established == false ∧
    (({ full with servedMonths := 23, measureDone := .no } : Act).n1_68b3 s68b_1s3n1).established == false ∧
    (({ full with servedMonths := 24 } : Act).a1s5_68b s68b_1s5).established ∧
    (({ full with servedMonths := 23, t129a := .no } : Act).a1s5_68b s68b_1s5).established == false ∧
    (full.n12_68b s68b_1n12).established ∧
    (({ full with deterrence := .no } : Act).n12_68b s68b_1n12).established == false ∧
    (({ full with dangerKind66 := .unknown } : Act).n12_68b s68b_1n12).established == false ∧
    (({ full with kind66 := .no } : Act).n12_68b s68b_1n12).established ∧
    (({ full with kind66 := .no, t129a := .no } : Act).n12_68b s68b_1n12).established == false ∧
    (({ full with kind66 := .no, t129a := .no } : Act).a1s4_68b s68b_1s4).established == false ∧
    (({ full with behaviourSpecified := .no } : Act).a1s2_68b s68b_1s2).established == false ∧
    (full.a2s3_68b s68b_2s3).established ∧
    (({ full with ambulance := .no } : Act).a2s3_68b s68b_2s3).established == false ∧
    (({ full with ambulance := .no } : Act).a5_68b s68b_5).established ∧
    (full.a5_68b s68b_5).established == false ∧
    (({ full with ambulance := .no, care11 := .no, treat2 := .no } : Act).a5_68b s68b_5).established == false ∧
    (full.a2s4_68b s68b_2s4).established ∧
    (({ full with consent := .no } : Act).a2s4_68b s68b_2s4).established == false ∧
    (({ full with treatmentIntervention := .no, controlsIntervention := .no, placement := .no } : Act).a2s4_68b s68b_2s4).established == false ∧
    (({ full with reasonableDemands := .no } : Act).a3_68b s68b_3).established == false ∧
    (({ full with newFA := .no } : Act).a4_68b s68b_4).established == false := by
  decide +kernel

theorem nachtraegliche_entscheidungen_and_beendigung_need_the_deadlines_and_the_listed_circumstances :
    (full.a1_68d s68d_1).established ∧
    (({ full with subsequent := .no } : Act).a1_68d s68d_1).established == false ∧
    (full.a2s1_68d s68d_2a).established ∧
    (({ full with reviewMonths := some 24 } : Act).a2s1_68d s68d_2a).established == false ∧
    (({ full with reviewMonths := none } : Act).a2s1_68d s68d_2a).established == false ∧
    (({ full with instr12 := .no } : Act).a2s1_68d s68d_2a).established == false ∧
    (full.a2s2_68d s68d_2b).established ∧
    (({ full with periodMonths := some 25 } : Act).a2s2_68d s68d_2b).established == false ∧
    (({ full with periodMonths := some 0 } : Act).a2s2_68d s68d_2b).established == false ∧
    (({ full with periodFromStart := .no } : Act).a2s2_68d s68d_2b).established == false ∧
    (limited.n1_68e s68e_1n1).established ∧
    (full.n1_68e s68e_1n1).established == false ∧
    (({ limited with startMeasure := .no } : Act).n1_68e s68e_1n1).established == false ∧
    (({ limited with unlimitedFA := .unknown } : Act).intro68e s68e_1).established == false ∧
    (resting.a1s2_68e s68e_1s2).established ∧
    (limited.a1s2_68e s68e_1s2).established == false ∧
    (({ resting with enforcement := .no } : Act).a1s2_68e s68e_1s2).established == false ∧
    (full.a1s3_68e s68e_1s3).established ∧
    (({ full with afterSusp := .no } : Act).a1s3_68e s68e_1s3).established == false ∧
    (({ full with notNeeded := .no } : Act).a1s3_68e s68e_1s3).established == false ∧
    (({ full with startMeasure := .no, startPrisonMeasure := .no, newFA := .no } : Act).a1s3_68e s68e_1s3).established == false ∧
    (({ full with existingUnlimitedOrSusp := .no } : Act).a1s4_68e s68e_1s4).established == false ∧
    (full.a2s2_68e s68e_2s2).established ∧
    (({ full with elapsedMonths := 23 } : Act).a2s2_68e s68e_2s2).established == false ∧
    (({ full with minMonths := 0, elapsedMonths := 5 } : Act).a2s2_68e s68e_2s2).established == false ∧
    (full.a2s3_68e s68e_2s3).established ∧
    (({ full with blockMonths := some 7 } : Act).a2s3_68e s68e_2s3).established == false ∧
    (({ full with blockMonths := none } : Act).a2s3_68e s68e_2s3).established == false ∧
    (({ full with prognosisFree := .no } : Act).a2s1_68e s68e_2s1).established == false ∧
    (({ full with reviewMonths := some 60 } : Act).a3n1_68e s68e_3n1).established ∧
    (({ full with reviewMonths := some 61 } : Act).a3n1_68e s68e_3n1).established == false ∧
    (({ full with case68c2s1 := .no } : Act).a3n1_68e s68e_3n1).established == false ∧
    (full.a3n2_68e s68e_3n2).established ∧
    (({ full with reviewMonths := some 24 } : Act).a3n2_68e s68e_3n2).established == false ∧
    (({ full with case68c3 := .no } : Act).a3n2_68e s68e_3n2).established == false ∧
    (({ full with case68c2s1 := .no, case68c3 := .no } : Act).a3_68e s68e_3s1).established == false ∧
    (({ full with unlimitedFA := .no } : Act).a3_68e s68e_3s1).established == false ∧
    (({ full with refused := .no } : Act).a3s2_68e s68e_3s2).established == false := by
  decide +kernel

theorem fuehrungsaufsicht_kraft_gesetzes_and_bewaehrung_and_auslaendische_fahrerlaubnis_need_their_conditions :
    (full.c68f s68f_1s1).established ∧
    (({ full with servedMonths := 23, kind181b := .yes } : Act).c68f s68f_1s1).established ∧
    (({ full with servedMonths := 23, kind181b := .no } : Act).c68f s68f_1s1).established == false ∧
    (({ full with servedMonths := 11 } : Act).c68f s68f_1s1).established == false ∧
    (({ full with intentional := .no, kind181b := .no } : Act).c68f s68f_1s1).established == false ∧
    (({ full with fullyServed := .no } : Act).c68f s68f_1s1).established == false ∧
    (({ full with released := .unknown } : Act).c68f s68f_1s1).established == false ∧
    (full.a1s2_68f s68f_1s2).established ∧
    (({ full with measureFollows := .no } : Act).a1s2_68f s68f_1s2).established == false ∧
    (({ full with prognosisFree := .no } : Act).a2_68f s68f_2).established == false ∧
    (({ full with suspSentence := .no, suspRemainder := .no } : Act).susp68g s68g_1s1).established ∧
    (({ full with suspSentence := .no, suspRemainder := .no, suspBan := .no } : Act).susp68g s68g_1s1).established == false ∧
    (({ full with underFA := .no } : Act).susp68g s68g_1s1).established == false ∧
    (({ full with probationEndDay := 1000 } : Act).a1s2_68g s68g_1s2).established ∧
    (({ full with probationEndDay := 1001 } : Act).a1s2_68g s68g_1s2).established == false ∧
    (({ full with probationEndDay := 0 } : Act).a1s2_68g s68g_1s2).established == false ∧
    (full.a2s2_68g s68g_2s2).established ∧
    (({ full with countedMonths := some 12 } : Act).a2s2_68g s68g_2s2).established == false ∧
    (({ full with countedMonths := none } : Act).a2s2_68g s68g_2s2).established == false ∧
    (({ full with restOrdered := .no } : Act).a2s2_68g s68g_2s2).established == false ∧
    (({ full with sameOffence := .no } : Act).a2s1_68g s68g_2s1).established == false ∧
    (({ full with probationEndDay := 899 } : Act).a3s1_68g s68g_3s1).established ∧
    (({ full with probationEndDay := 900 } : Act).a3s1_68g s68g_3s1).established == false ∧
    (({ full with remitted := .no, remittedRest := .no, banDone := .no } : Act).a3s1_68g s68g_3s1).established == false ∧
    (full.a3s2_68g s68g_3s2).established ∧
    (({ full with unlimitedFA := .no } : Act).a3s2_68g s68g_3s2).established == false ∧
    (full.base69b s69b_1s1).established ∧
    (({ full with noGermanLicence := .no } : Act).base69b s69b_1s1).established == false ∧
    (({ full with withdrawn := .unknown } : Act).base69b s69b_1s1).established == false ∧
    (({ full with todayDay := 100 } : Act).a1s3_69b s69b_1s3).established ∧
    (({ full with todayDay := 99 } : Act).a1s3_69b s69b_1s3).established == false ∧
    (({ full with blockEndDay := 899 } : Act).a1s3_69b s69b_1s3).established == false ∧
    (full.a2s1_69b s69b_2s1).established ∧
    (({ full with residenceInland := .no } : Act).a2s1_69b s69b_2s1).established == false ∧
    (({ full with euLicence := .no } : Act).a2s2_69b s69b_2s2).established ∧
    (full.a2s2_69b s69b_2s2).established == false ∧
    (({ full with euLicence := .no } : Act).a2s1_69b s69b_2s1).established == false := by
  decide +kernel

theorem berufsverbot_needs_the_offence_the_danger_and_the_period :
    (full.a1s1_70 s70_1s1).established ∧
    (({ full with banMonths := 12 } : Act).a1s1_70 s70_1s1).established ∧
    (({ full with banMonths := 60 } : Act).a1s1_70 s70_1s1).established ∧
    (({ full with banMonths := 11 } : Act).a1s1_70 s70_1s1).established == false ∧
    (({ full with banMonths := 61 } : Act).a1s1_70 s70_1s1).established == false ∧
    (({ full with abuseProfession := .no, grossDutyBreach := .no } : Act).a1s1_70 s70_1s1).established == false ∧
    (({ full with convicted := .no } : Act).a1s1_70 s70_1s1).established ∧
    (({ full with convicted := .no, schuldunfaehig := .no } : Act).a1s1_70 s70_1s1).established == false ∧
    (({ full with dangerBan := .no } : Act).a1s1_70 s70_1s1).established == false ∧
    (full.a1s2_70 s70_1s2).established ∧
    (({ full with maxNotEnough := .no } : Act).a1s2_70 s70_1s2).established == false ∧
    (full.a2s1_70 s70_2s1).established ∧
    (({ full with banMonths := 9 } : Act).a2s1_70 s70_2s1).established == false ∧
    (({ full with provMonths := 0 } : Act).a2s1_70 s70_2s1).established == false ∧
    (({ full with provMonths := 10, banMonths := 3 } : Act).a2s2_70 s70_2s2).established ∧
    (({ full with provMonths := 10, banMonths := 2 } : Act).a2s2_70 s70_2s2).established == false ∧
    (({ full with banMonths := 9 } : Act).a2s2_70 s70_2s2).established == false ∧
    (({ full with exercisesForOther := .no } : Act).a3_70 s70_3).established ∧
    (({ full with exercisesForOther := .no, exercisesThroughDependent := .no } : Act).a3_70 s70_3).established == false ∧
    (({ full with banInForce := .no } : Act).a3_70 s70_3).established == false ∧
    (({ full with provEndDay := 160 } : Act).a4s2_70 s70_4s2).established ∧
    (({ full with provEndDay := 150 } : Act).a4s2_70 s70_4s2).established == false ∧
    (({ full with pronouncementDay := 250 } : Act).a4s2_70 s70_4s2).established == false ∧
    (({ full with custodyDays := 0 } : Act).a4s3_70 s70_4s3).established == false ∧
    (({ full with judgmentFinal := .no } : Act).a4s1_70 s70_4s1).established == false ∧
    (full.a1_70a s70a_1).established ∧
    (({ full with noLongerDanger := .no } : Act).a1_70a s70a_1).established == false ∧
    (({ full with runMonths := 13 } : Act).a2s1_70a s70a_2s1).established ∧
    (({ full with runMonths := 12 } : Act).a2s1_70a s70a_2s1).established == false ∧
    (({ full with custodyMonths := 5 } : Act).a2s1_70a s70a_2s1).established == false ∧
    (({ full with custodyMonths := 15 } : Act).a2s3_70a s70a_2s3).established == false ∧
    (({ full with custodyMonths := 0 } : Act).a2s3_70a s70a_2s3).established == false ∧
    (({ full with probationMonths := 24, extendedProbationMonths := 30 } : Act).a3s1_70a s70a_3s1).established ∧
    (({ full with probationMonths := 23 } : Act).a3s1_70a s70a_3s1).established == false ∧
    (({ full with probationMonths := 61 } : Act).a3s1_70a s70a_3s1).established == false ∧
    (({ full with extendedProbationMonths := 41 } : Act).a3s2_70a s70a_3s2).established == false ∧
    (({ full with enforcedMonths := 0, extendedProbationMonths := 36 } : Act).a3s2_70a s70a_3s2).established == false := by
  decide +kernel

theorem widerruf_of_the_suspended_berufsverbot_needs_a_ground_and_the_purpose :
    (full.n1_70b s70b_1n1).established ∧
    (({ full with abuseProfession := .no, grossDutyBreach := .no } : Act).n1_70b s70b_1n1).established == false ∧
    (({ full with offenceInProbation := .no } : Act).n1_70b s70b_1n1).established == false ∧
    (({ full with suspendedBan := .no } : Act).n1_70b s70b_1n1).established == false ∧
    (({ full with instrBreachGross := .no } : Act).n2_70b s70b_1n2).established ∧
    (({ full with instrBreachGross := .no, instrBreachPersistent := .no } : Act).n2_70b s70b_1n2).established == false ∧
    (({ full with evadesSupervision := .no } : Act).n3_70b s70b_1n3).established == false ∧
    (({ full with offenceInProbation := .no, instrBreachGross := .no, instrBreachPersistent := .no, evadesSupervision := .no } : Act).a1s1_70b s70b_1s1).established == false ∧
    (({ full with purposeRequires := .no } : Act).a1s1_70b s70b_1s1).established ∧
    (full.a1t_70b s70b_1t).established ∧
    (({ full with purposeRequires := .no } : Act).a1t_70b s70b_1t).established == false ∧
    (full.a2_70b s70b_2).established ∧
    (({ full with wouldHaveRefused := .no } : Act).a2_70b s70b_2).established == false ∧
    (({ full with knownCircumstances := .unknown } : Act).a2_70b s70b_2).established == false ∧
    (full.a3_70b s70b_3).established ∧
    (({ full with creditedSuspension := some 3 } : Act).a3_70b s70b_3).established == false ∧
    (({ full with creditedSuspension := none } : Act).a3_70b s70b_3).established == false ∧
    (({ full with suspensionMonths := 0 } : Act).a3_70b s70b_3).established == false ∧
    (({ full with revoked := .no } : Act).a3_70b s70b_3).established == false ∧
    (({ full with performed := .no } : Act).a4_70b s70b_4).established == false ∧
    (({ full with revoked := .no } : Act).a5_70b s70b_5).established ∧
    (full.a5_70b s70b_5).established == false ∧
    (({ full with revoked := .no, probationEndDay := 900 } : Act).a5_70b s70b_5).established == false ∧
    (({ full with revoked := .unknown } : Act).a5_70b s70b_5).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Die tatsächlichen Voraussetzungen, Prognosen, Ermessenserwägungen, Einwilligungen und Zeitpunkte sind festgestellt; Fristen, Höchstmaße und Zeitpunkte werden nachgerechnet."]⟩
def cases : List PackageCase := [
  demo "66c-compliant" "Die Einrichtung erfüllt alle Anforderungen an Betreuung, Unterbringung und Entlassungsvorbereitung." full,
  demo "66c-no-care" "Die Einrichtung bietet keine Betreuung an." ({ full with offersCare := .no } : Act),
  demo "66c-no-separation" "Die Unterbringung ist nicht vom Strafvollzug getrennt und die Behandlung erfordert nichts anderes." ({ full with separated := .no, treatmentElse := .no } : Act),
  demo "66c-opening-blocked" "Zwingende Gründe stehen den Vollzugsöffnungen entgegen." ({ full with opening := .no } : Act),
  demo "66c-not-ordered" "Die Unterbringung ist weder angeordnet noch vorbehalten." ({ full with ordJudgment := .no, ordReserved := .no, ordSubsequent := .no, reservedInJudgment := .no } : Act),
  demo "68-six-months" "Sechs Monate Freiheitsstrafe bei einer Straftat mit besonderer Vorsehung der Führungsaufsicht." full,
  demo "68-five-months" "Fünf Monate Freiheitsstrafe genügen nicht." ({ full with sentenceMonths := 5 } : Act),
  demo "68-no-danger" "Die Gefahr weiterer Straftaten besteht nicht." ({ full with dangerOffences := .no } : Act),
  demo "68-no-statutory-supervision" "Die Führungsaufsicht ist nicht kraft Gesetzes eingetreten." ({ full with byLaw := .no } : Act),
  demo "68a-agreed" "Aufsichtsstelle, Bewährungshilfe und Ambulanz handeln im Einvernehmen." full,
  demo "68a-disagreement" "Aufsichtsstelle und Bewährungshilfe sind uneins; das Gericht entscheidet." ({ full with agreed := .no } : Act),
  demo "68a-no-officer" "Es ist keine Bewährungshilfe bestellt." ({ full with officerAppointed := .no } : Act),
  demo "68a-not-heard" "Die Bewährungshilfe wurde vor dem Antrag nicht gehört." ({ full with officerHeard := .no } : Act),
  demo "68a-secret-not-necessary" "Die Offenbarung ist nicht notwendig, um zu helfen." ({ full with necessaryToHelp := .no } : Act),
  demo "68a-only-danger-to-third-parties" "Allein die Gefahr für Dritte begründet die Offenbarung gegenüber dem Gericht." ({ full with need1 := .no, need2 := .no } : Act),
  demo "68a-no-reason-to-disclose" "Keiner der drei Gründe für die Offenbarung liegt vor." ({ full with need1 := .no, need2 := .no, need3 := .no } : Act),
  demo "68a-use-beyond-purpose" "Die offenbarten Tatsachen werden über die genannten Zwecke hinaus verwendet." ({ full with usedOnlyForPurposes := .no } : Act),
  demo "68a-no-clinic-staff" "Es handelt sich nicht um Mitarbeiter nach § 203 Abs. 1 Nr. 1, 2 oder 6." ({ full with staff203 := .no } : Act),
  demo "68b-directions" "Weisungen für 36 von 60 Monaten Führungsaufsicht." full,
  demo "68b-too-long" "Die Weisung gilt 61 Monate bei 60 Monaten Führungsaufsicht." ({ full with instrMonths := some 61 } : Act),
  demo "68b-no-occasion" "Die Orte bieten keine Gelegenheit zu Straftaten." ({ full with placeOffers := .no } : Act),
  demo "68b-no-facts-for-intoxicants" "Es fehlen bestimmte Tatsachen für die Abstinenzweisung." ({ full with intoxFacts := .no } : Act),
  demo "68b-monitoring-three-years" "Führungsaufsicht nach drei Jahren vollständiger Vollstreckung." full,
  demo "68b-monitoring-two-years" "Zwei Jahre genügen bei Straftaten des Ersten oder Siebenten Abschnitts." ({ full with servedMonths := 24, measureDone := .no } : Act),
  demo "68b-monitoring-too-short" "23 Monate Vollstreckung genügen nicht." ({ full with servedMonths := 23, measureDone := .no } : Act),
  demo "68b-monitoring-no-danger" "Die Gefahr einschlägiger Straftaten besteht nicht." ({ full with dangerKind66 := .no } : Act),
  demo "68b-terror-offence" "Straftat nach § 129a Abs. 5 Satz 2 ohne Katalogtat nach § 66 Abs. 3." ({ full with kind66 := .no } : Act),
  demo "68b-no-listed-offence" "Weder eine Katalogtat noch § 129a Abs. 5 Satz 2." ({ full with kind66 := .no, t129a := .no } : Act),
  demo "68b-no-clinic" "Die Betreuung erfolgt nicht durch eine forensische Ambulanz." ({ full with ambulance := .no } : Act),
  demo "68b-no-consent" "Die Einwilligung fehlt." ({ full with consent := .no } : Act),
  demo "68b-unreasonable" "Die Weisungen stellen unzumutbare Anforderungen." ({ full with reasonableDemands := .no } : Act),
  demo "68d-review-in-time" "Prüfung der Überwachungsweisung nach 23 Monaten." full,
  demo "68d-review-late" "Prüfung nach 24 Monaten ist zu spät." ({ full with reviewMonths := some 24 } : Act),
  demo "68d-period-too-long" "Die Frist von 25 Monaten ist länger als zwei Jahre." ({ full with periodMonths := some 25 } : Act),
  demo "68d-not-subsequent" "Die Entscheidung ist nicht nachträglich." ({ full with subsequent := .no } : Act),
  demo "68e-ends" "Befristete Führungsaufsicht endet mit Beginn einer Maßregel." limited,
  demo "68e-unlimited" "Unbefristete Führungsaufsicht endet nicht nach Satz 1." full,
  demo "68e-rests" "Die Führungsaufsicht ruht während des Vollzugs." resting,
  demo "68e-not-needed" "Das Gericht sieht ein Bedürfnis fort." ({ full with notNeeded := .no } : Act),
  demo "68e-too-early" "Die Mindestdauer ist noch nicht abgelaufen." ({ full with elapsedMonths := 23 } : Act),
  demo "68e-block-too-long" "Die Sperrfrist beträgt sieben Monate." ({ full with blockMonths := some 7 } : Act),
  demo "68e-review-after-maximum" "Die Prüfung erfolgt nach 61 Monaten." ({ full with reviewMonths := some 61 } : Act),
  demo "68e-review-late" "Die erneute Entscheidung erfolgt erst nach 24 Monaten." ({ full with reviewMonths := some 24 } : Act),
  demo "68f-two-years" "Zwei Jahre wegen vorsätzlicher Straftaten vollständig vollstreckt." full,
  demo "68f-sexual-offence" "Ein Jahr wegen Straftaten nach § 181b." ({ full with servedMonths := 12, intentional := .no } : Act),
  demo "68f-too-short" "Elf Monate genügen nicht." ({ full with servedMonths := 11 } : Act),
  demo "68f-no-prognosis" "Eine günstige Prognose fehlt." ({ full with prognosisFree := .no } : Act),
  demo "68f-no-measure" "Es folgt keine Maßregel." ({ full with measureFollows := .no } : Act),
  demo "68g-concurrent" "Bewährung und Führungsaufsicht wegen derselben Tat." full,
  demo "68g-ends-early" "Die Führungsaufsicht endet vor der Bewährungszeit." ({ full with faEndDay := 700 } : Act),
  demo "68g-counted" "Die Bewährungszeit wird eingerechnet." ({ full with countedMonths := some 12 } : Act),
  demo "68g-not-elapsed" "Die Bewährungszeit ist noch nicht abgelaufen." ({ full with todayDay := 800 } : Act),
  demo "68g-limited" "Die Führungsaufsicht ist befristet." ({ full with unlimitedFA := .no } : Act),
  demo "69b-foreign-licence" "Entziehung einer EU-Fahrerlaubnis bei Wohnsitz im Inland." full,
  demo "69b-non-eu-licence" "Entziehung einer Drittstaatsfahrerlaubnis." ({ full with euLicence := .no } : Act),
  demo "69b-after-the-block" "Die Sperre ist abgelaufen." ({ full with todayDay := 1001 } : Act),
  demo "69b-german-licence" "Eine deutsche Behörde hat eine Fahrerlaubnis erteilt." ({ full with noGermanLicence := .no } : Act),
  demo "70-ban" "Berufsverbot für 24 Monate." full,
  demo "70-too-short" "Berufsverbot für elf Monate." ({ full with banMonths := 11 } : Act),
  demo "70-no-abuse" "Weder Missbrauch noch grobe Pflichtverletzung." ({ full with abuseProfession := .no, grossDutyBreach := .no } : Act),
  demo "70-incapacity" "Schuldunfähigkeit erwiesen, keine Verurteilung." ({ full with convicted := .no } : Act),
  demo "70-for-life" "Die Höchstfrist reicht nicht aus." ({ full with banMonths := 600 } : Act),
  demo "70-provisional-below-three" "Mit vorläufigem Verbot von zehn Monaten genügen drei Monate." ({ full with provMonths := 10, banMonths := 3 } : Act),
  demo "70-provisional-two-months" "Drei Monate unterschreiten das verkürzte Mindestmaß von zehn Monaten." ({ full with banMonths := 3 } : Act),
  demo "70-no-ban-in-force" "Das Verbot ist nicht wirksam." ({ full with banInForce := .no } : Act),
  demo "70-provisional-before-pronouncement" "Das vorläufige Verbot endete vor der Verkündung." ({ full with provEndDay := 150 } : Act),
  demo "70-no-custody" "Keine Verwahrung." ({ full with custodyDays := 0 } : Act),
  demo "70a-year-run" "Mit Anrechnung ein Jahr abgelaufen." full,
  demo "70a-too-early" "Zwölf Monate abzüglich Verwahrung genügen nicht." ({ full with runMonths := 12 } : Act),
  demo "70a-no-change-of-danger" "Die Gefahr besteht fort." ({ full with noLongerDanger := .no } : Act),
  demo "70a-probation-too-short" "Bewährungszeit von 23 Monaten." ({ full with probationMonths := 23 } : Act),
  demo "70a-probation-wrong-extension" "Die Verlängerung weicht von der Vollzugszeit ab." ({ full with extendedProbationMonths := 41 } : Act),
  demo "70a-custody-exceeds" "Die Verwahrung ist länger als die Verbotsdauer." ({ full with custodyMonths := 15 } : Act),
  demo "70b-offence" "Straftat unter Missbrauch des Berufs in der Bewährungszeit." full,
  demo "70b-no-ground" "Kein Widerrufsgrund." ({ full with offenceInProbation := .no, instrBreachGross := .no, instrBreachPersistent := .no, evadesSupervision := .no } : Act),
  demo "70b-no-purpose" "Der Zweck erfordert die weitere Anwendung nicht." ({ full with purposeRequires := .no } : Act),
  demo "70b-persistent-breach" "Beharrlicher Verstoß gegen Weisungen." ({ full with instrBreachGross := .no, offenceInProbation := .no, evadesSupervision := .no } : Act),
  demo "70b-credited" "Die Aussetzungszeit wird eingerechnet." ({ full with creditedSuspension := some 3 } : Act),
  demo "70b-known-circumstances-harmless" "Die Umstände hätten die Aussetzung nicht verhindert." ({ full with wouldHaveRefused := .no } : Act),
  demo "70b-discharged" "Die Bewährungszeit ist ohne Widerruf abgelaufen." ({ full with revoked := .no } : Act),
  demo "70b-discharge-too-early" "Die Bewährungszeit läuft noch." ({ full with revoked := .no, probationEndDay := 900 } : Act),
  demo "70b-no-performance" "Es sind keine Leistungen erbracht." ({ full with performed := .no } : Act)
]

end Examples

def package : Package := ⟨"consequences-three",
  "Sicherungsverwahrung, Führungsaufsicht, Fahrerlaubnis aus dem Ausland und Berufsverbot nach §§ 66c bis 70b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ConsequencesThree
