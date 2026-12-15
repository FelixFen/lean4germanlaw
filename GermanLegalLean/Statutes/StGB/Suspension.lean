import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.Suspension

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-suspension`. -/
def suspensionOneYearSource := "stgb.56.1.suspension-up-to-one-year"
def suspensionTwoYearsSource := "stgb.56.2.suspension-up-to-two-years-special"
def legalOrderBarSource := "stgb.56.3.legal-order-bar-at-least-six-months"
def partialCreditSource := "stgb.56.4.no-partial-suspension-and-credit-not-excluding"
def probationFrameSource := "stgb.56a.1.probation-period-two-to-five-years"
def probationBeginSource := "stgb.56a.2.probation-begins-and-adjustment-premise"
def conditionsGeneralSource := "stgb.56b.1.conditions-for-atonement-reasonable"
def conditionsCatalogueSource := "stgb.56b.2.condition-catalogue-grouped"
def offerRefrainSource := "stgb.56b.3.offer-refrain-from-conditions"
def directionsGeneralSource := "stgb.56c.1.directions-needed-reasonable"
def directionsCatalogueSource := "stgb.56c.2.direction-catalogue-grouped"
def consentDirectionSource := "stgb.56c.3.consent-directions"
def promiseRefrainSource := "stgb.56c.4.promise-refrain-from-directions"
def supervisionSource := "stgb.56d.1.supervision-if-indicated-and-regular"
def officerRoleSource := "stgb.56d.3.officer-role-premise"
def laterDecisionSource := "stgb.56e.1.later-decisions-premise"
def revocationNewOffenceSource := "stgb.56f.1.revocation-new-offence"
def revocationDirectionSource := "stgb.56f.1.revocation-direction-violation"
def revocationConditionSource := "stgb.56f.1.revocation-condition-violation"
def refrainRevocationSource := "stgb.56f.2.refrain-by-further-measures"
def extensionHalfSource := "stgb.56f.2.extension-half-cap"
def performanceCreditSource := "stgb.56f.3.performance-credit-premise"
def remissionSource := "stgb.56g.1.remission-after-expiry"
def remissionRevocationSource := "stgb.56g.2.remission-revocation-premise"
def restTwoThirdsSource := "stgb.57.1.rest-two-thirds"
def restHalfSource := "stgb.57.2.rest-half"
def restCorrespondingSource := "stgb.57.3.corresponding-probation-officer-premise"
def restCreditedSource := "stgb.57.4.credited-sentence-counts-as-served"
def restCorrespondingRevocationSource := "stgb.57.5.corresponding-revocation-premise"
def restFalseInfoSource := "stgb.57.6.false-info-may-refuse-rest"
def restDeadlineSource := "stgb.57.7.rest-application-deadline-premise"
def lifeRestSource := "stgb.57a.1.life-rest-premise"
def lifeCreditedSource := "stgb.57a.2.life-served-credit-premise"
def lifeProbationSource := "stgb.57a.3.life-probation-five-years-corresponding"
def lifeDeadlineSource := "stgb.57a.4.life-rest-application-deadline-premise"
def lifeAggregateSource := "stgb.57b.1.life-aggregate-special-severity-premise"
def aggregateDecisiveSource := "stgb.58.1.aggregate-sentence-decisive"
def aggregateProbationMinSource := "stgb.58.2.aggregate-probation-minimum-reduction-premise"
def warningSource := "stgb.59.1.warning-reserved-fine-up-to-180"
def forfeitureBesideWarningSource := "stgb.59.2.forfeiture-beside-warning"
def measuresBesideWarningSource := "stgb.59.2.warning-inadmissible-beside-measures"
def warningProbationSource := "stgb.59a.1.warning-probation-one-to-two-years"
def warningDirectionSource := "stgb.59a.2.warning-directions-catalogue-premise"
def reservedConvictionSource := "stgb.59b.1.reserved-sentence-56f-corresponding"
def warningRemainsSource := "stgb.59b.2.warning-remains-after-expiry"
def aggregateReservedSource := "stgb.59c.1.aggregate-rules-reserved-sentence-premise"
def subsequentTotalSource := "stgb.59c.2.subsequent-total-sentence-reserved-premise"

/-- Freiheitsstrafe von nicht mehr als einem Jahr (§ 56 Abs. 1, Monate). -/
def atMostOneYear (months : Nat) : Bool :=
  decide (months ≤ 12)

/-- Höhere Freiheitsstrafe, die zwei Jahre nicht übersteigt (§ 56 Abs. 2). -/
def upToTwoYears (months : Nat) : Bool :=
  decide (months ≤ 24)

/-- Freiheitsstrafe von mindestens sechs Monaten (§ 56 Abs. 3). -/
def atLeastSixMonths (months : Nat) : Bool :=
  decide (6 ≤ months)

/-- Bewährungszeit: zwei bis fünf Jahre (§ 56a Abs. 1, Monate 24 bis 60). -/
def withinProbationFrame (months : Nat) : Bool :=
  decide (24 ≤ months ∧ months ≤ 60)

/-- Bewährungszeit bei Verwarnung mit Strafvorbehalt: ein bis zwei Jahre (§ 59a Abs. 1). -/
def withinWarningProbationFrame (months : Nat) : Bool :=
  decide (12 ≤ months ∧ months ≤ 24)

/-- Verwirkte Geldstrafe bis zu einhundertachtzig Tagessätzen (§ 59 Abs. 1). -/
def withinWarningFineRates (rates : Nat) : Bool :=
  decide (rates ≤ 180)

/-- Zwei Drittel der Strafe, mindestens jedoch zwei Monate, sind verbüßt (§ 57 Abs. 1 Nr. 1).
    Exakter Nat-Vergleich `served * 3 ≥ total * 2 ∧ served ≥ 2`; Bruchteile eines
    Monats und Kalenderdaten werden nicht berechnet. -/
def twoThirdsServed (total served : Nat) : Bool :=
  decide (total * 2 ≤ served * 3 ∧ 2 ≤ served)

/-- Hälfte der Strafe, mindestens jedoch sechs Monate, ist verbüßt (§ 57 Abs. 2). -/
def halfServed (total served : Nat) : Bool :=
  decide (total ≤ served * 2 ∧ 6 ≤ served)

/-- Verlängerung der Bewährungszeit um nicht mehr als die Hälfte (§ 56f Abs. 2 Satz 2):
    `extension * 2 ≤ initial` in ganzen Monaten. -/
def extensionWithinHalf (initial extension : Nat) : Bool :=
  decide (extension * 2 ≤ initial)

structure Facts where
  actSubject : String := "Verurteilung V"
  decisionAt : Tick := 20
  asOf : Tick := 20
  /-- Verhängte Freiheitsstrafe in Monaten (§ 56); `none` hält die Schwelle offen. -/
  sentenceMonths : Option Nat := none
  /-- Bestimmte Bewährungszeit in Monaten (§ 56a); zugleich Ausgangszeit für § 56f Abs. 2 Nr. 2. -/
  probationMonths : Option Nat := none
  /-- Verlängerung der Bewährungszeit nach § 56f Abs. 2 Nr. 2 in Monaten. -/
  extensionMonths : Option Nat := none
  /-- Gesamtmaß der verhängten zeitigen Freiheitsstrafe in Monaten (§ 57). -/
  totalSentenceMonths : Option Nat := none
  /-- Verbüßte Monate der Strafe (§ 57); angerechnete Freiheitsentziehung ist hierin festzustellen. -/
  servedMonths : Option Nat := none
  /-- Verwirkte Geldstrafe in Tagessätzen (§ 59 Abs. 1). -/
  fineRates : Option Nat := none
  /-- Bewährungszeit bei Verwarnung mit Strafvorbehalt in Monaten (§ 59a Abs. 1). -/
  warningProbationMonths : Option Nat := none
  /-- Günstige Sozialprognose: Verurteilung dient zur Warnung, künftig keine Straftaten ohne Strafvollzug (§ 56 Abs. 1 Satz 1). -/
  favourablePrognosis : Evidence := .unknown
  /-- Die in § 56 Abs. 1 Satz 2 namentlich genannten Gesichtspunkte sind berücksichtigt. -/
  prognosisConsiderations : Evidence := .unknown
  /-- Besondere Umstände nach Gesamtwürdigung von Tat und Persönlichkeit (§ 56 Abs. 2), einschließlich des Bemühens um Schadenswiedergutmachung. -/
  specialCircumstances : Evidence := .unknown
  /-- Die Verteidigung der Rechtsordnung gebietet die Nichtaussetzung (§ 56 Abs. 3). -/
  defenceRequiresSuspensionBar : Evidence := .unknown
  /-- Die Strafaussetzung wird auf einen Teil der Strafe beschränkt (§ 56 Abs. 4 Satz 1). -/
  partialSuspensionProposed : Evidence := .unknown
  /-- Untersuchungshaft oder eine andere Freiheitsentziehung wird angerechnet (§ 56 Abs. 4 Satz 2). -/
  custodyCredited : Evidence := .unknown
  /-- Beginn mit Rechtskraft und nachträgliche Verkürzung/Verlängerung im Rahmen (§ 56a Abs. 2). -/
  probationBeginOrAdjustmentPremise : Evidence := .unknown
  /-- Die Auflagen dienen der Genugtuung für das begangene Unrecht (§ 56b Abs. 1 Satz 1). -/
  conditionsSuitableForAtonement : Evidence := .unknown
  /-- Keine unzumutbaren Anforderungen durch Auflagen (§ 56b Abs. 1 Satz 2). -/
  conditionsNotUnreasonable : Evidence := .unknown
  /-- Ausgewählte Auflage aus dem Katalog des § 56b Abs. 2 Satz 1 Nr. 1 bis 4 (gebündelt). -/
  conditionCatalogueSelected : Evidence := .unknown
  /-- Die Erfüllung einer Auflage nach Nr. 2 bis 4 steht einer Wiedergutmachung entgegen (§ 56b Abs. 2 Satz 2). -/
  conditionConflictsWithRestitution : Evidence := .unknown
  /-- Angemessenes Anerbieten zu Leistungen der Genugtuung (§ 56b Abs. 3). -/
  appropriateOfferMade : Evidence := .unknown
  /-- Die Erfüllung des Anerbietens ist zu erwarten (§ 56b Abs. 3). -/
  offerFulfilmentExpected : Evidence := .unknown
  /-- Der Verurteilte bedarf der Weisungen, um keine Straftaten mehr zu begehen (§ 56c Abs. 1 Satz 1). -/
  directionsNeeded : Evidence := .unknown
  /-- Keine unzumutbaren Anforderungen an die Lebensführung durch Weisungen (§ 56c Abs. 1 Satz 2). -/
  directionsNotUnreasonable : Evidence := .unknown
  /-- Ausgewählte Weisung aus dem Katalog des § 56c Abs. 2 Nr. 1 bis 6 (gebündelt). -/
  directionCatalogueSelected : Evidence := .unknown
  /-- Gewählte Weisung nach § 56c Abs. 3 (körperlicher Eingriff, Entziehungskur oder Heim/Anstalt). -/
  consentRequiredDirectionSelected : Evidence := .unknown
  /-- Einwilligung des Verurteilten in die Weisung nach § 56c Abs. 3. -/
  directionConsentGiven : Evidence := .unknown
  /-- Zusagen des Verurteilten für seine künftige Lebensführung (§ 56c Abs. 4). -/
  directionPromisesMade : Evidence := .unknown
  /-- Die Einhaltung der Zusagen ist zu erwarten (§ 56c Abs. 4). -/
  promiseComplianceExpected : Evidence := .unknown
  /-- Unterstellung unter Bewährungshilfe ist angezeigt (§ 56d Abs. 1). -/
  supervisionIndicated : Evidence := .unknown
  /-- Regelfall: mehr als neun Monate ausgesetzt und noch nicht 27 Jahre alt (§ 56d Abs. 2, gebündelt). -/
  supervisionRegularPrerequisites : Evidence := .unknown
  /-- Aufgaben der Bewährungshilfe nach § 56d Abs. 3 sind festgestellt (gebündelt). -/
  officerRolePremise : Evidence := .unknown
  /-- Nachträgliche Entscheidung nach §§ 56b bis 56d (§ 56e). -/
  laterDecisionPremise : Evidence := .unknown
  /-- Neue Straftat in der Bewährungszeit, die zeigt, dass sich die Erwartung nicht erfüllt hat (§ 56f Abs. 1 Nr. 1, einschließlich der entsprechenden Zeit vor Rechtskraft). -/
  newOffenceFrustratingExpectation : Evidence := .unknown
  /-- Gröblicher oder beharrlicher Weisungsverstoß oder beharrliche Entziehung von der Bewährungshilfe (§ 56f Abs. 1 Nr. 2, gebündelt). -/
  grossPersistentDirectionViolationGround : Evidence := .unknown
  /-- Gröblicher oder beharrlicher Verstoß gegen Auflagen (§ 56f Abs. 1 Nr. 3). -/
  grossPersistentConditionViolation : Evidence := .unknown
  /-- Weitere Auflagen oder Weisungen, insbesondere Bewährungshilfe, reichen aus (§ 56f Abs. 2 Nr. 1). -/
  milderMeasureSufficient : Evidence := .unknown
  /-- Verlängerung der Bewährungs- oder Unterstellungszeit statt Widerruf (§ 56f Abs. 2 Nr. 2). -/
  extensionInsteadOfRevocation : Evidence := .unknown
  /-- Leistungen zur Erfüllung von Auflagen nach § 56b Abs. 2 Satz 1 Nr. 2 bis 4 oder entsprechenden Anerbieten sind erbracht (§ 56f Abs. 3 Satz 2). -/
  conditionPerformanceRendered : Evidence := .unknown
  /-- Das Gericht rechnet diese Leistungen auf die Strafe an (§ 56f Abs. 3 Satz 2). -/
  courtCreditsPerformanceToSentence : Evidence := .unknown
  /-- Kein Widerruf und Ablauf der Bewährungszeit (§ 56g Abs. 1). -/
  noRevocationAndProbationExpired : Evidence := .unknown
  /-- Voraussetzungen des Widerrufs des Straferlasses (§ 56g Abs. 2, einschließlich der Fristen, gebündelt). -/
  remissionRevocationGround : Evidence := .unknown
  /-- Die Aussetzung ist unter Berücksichtigung des Sicherheitsinteresses der Allgemeinheit zu verantworten (§ 57 Abs. 1 Nr. 2). -/
  safetyInterestResponsible : Evidence := .unknown
  /-- Einwilligung der verurteilten Person in die Strafrestaussetzung (§ 57 Abs. 1 Nr. 3). -/
  restSuspensionConsented : Evidence := .unknown
  /-- Halbstrafen-Alternative des § 57 Abs. 2 Nr. 1 oder Nr. 2 (gebündelt). -/
  halfSuspensionGround : Evidence := .unknown
  /-- Entsprechende Geltung der §§ 56a bis 56e, Bewährungszeit nicht unter dem Strafrest und regelmäßige Bewährungshilfe nach einem Jahr (§ 57 Abs. 3, gebündelt). -/
  restCorrespondingPremise : Evidence := .unknown
  /-- Unzureichende oder falsche Angaben über den Verbleib einziehungsunterliegender Gegenstände (§ 57 Abs. 6). -/
  falseInfoAboutConfiscationObjects : Evidence := .unknown
  /-- Festgesetzte Frist von höchstens sechs Monaten vor einem neuen Antrag (§ 57 Abs. 7). -/
  restApplicationDeadlineSet : Evidence := .unknown
  /-- Fünfzehn Jahre der lebenslangen Strafe sind verbüßt (§ 57a Abs. 1 Nr. 1, gebündelt einschließlich Anrechnung nach Abs. 2). -/
  lifeFifteenYearsServed : Evidence := .unknown
  /-- Die besondere Schwere der Schuld gebietet die weitere Vollstreckung (§ 57a Abs. 1 Nr. 2). -/
  specialSeverityRequiresContinuedExecution : Evidence := .unknown
  /-- Zusammenfassende Würdigung der Einzeltaten bei lebenslanger Gesamtstrafe (§ 57b). -/
  lifeAggregateAssessedTogether : Evidence := .unknown
  /-- Die Höhe der Gesamtstrafe ist für die Strafaussetzung nach § 56 maßgebend (§ 58 Abs. 1). -/
  aggregateSentenceDecisive : Evidence := .unknown
  /-- Verkürzung des Mindestmaßes der neuen Bewährungszeit in § 55-Fällen, nicht unter ein Jahr (§ 58 Abs. 2, gebündelt). -/
  aggregateProbationMinimumReduction : Evidence := .unknown
  /-- Zu erwarten, dass der Täter künftig auch ohne Verurteilung zu Strafe keine Straftaten begehen wird (§ 59 Abs. 1 Nr. 1). -/
  warningPrognosis : Evidence := .unknown
  /-- Besondere Umstände machen die Verhängung von Strafe entbehrlich (§ 59 Abs. 1 Nr. 2). -/
  specialCircumstancesPunishmentDispensable : Evidence := .unknown
  /-- Die Verteidigung der Rechtsordnung gebietet die Verurteilung zu Strafe (§ 59 Abs. 1 Nr. 3). -/
  legalOrderRequiresConviction : Evidence := .unknown
  /-- Neben der Verwarnung wird auf Einziehung oder Unbrauchbarmachung erkannt (§ 59 Abs. 2 Satz 1). -/
  forfeitureBesideWarning : Evidence := .unknown
  /-- Neben Maßregeln der Besserung und Sicherung (§ 59 Abs. 2 Satz 2). -/
  measuresBesideWarning : Evidence := .unknown
  /-- Ausgewählte Weisung aus dem Katalog des § 59a Abs. 2 (gebündelt). -/
  warningDirectionCatalogueSelected : Evidence := .unknown
  /-- Entsprechende Geltung des § 56f für die Verurteilung zu der vorbehaltenen Strafe (§ 59b Abs. 1). -/
  reservedSentence56fCorresponding : Evidence := .unknown
  /-- Feststellung nach Ablauf der Bewährungszeit, dass es bei der Verwarnung sein Bewenden hat (§ 59b Abs. 2). -/
  warningConfirmedAfterExpiry : Evidence := .unknown
  /-- Entsprechende Anwendung der §§ 53 bis 55 für die Bestimmung der vorbehaltenen Strafe (§ 59c Abs. 1). -/
  aggregateRulesForReservedSentence : Evidence := .unknown
  /-- Nachträgliche Gesamtstrafe mit der vorbehaltenen Strafe als erkannter Strafe in § 55-Fällen (§ 59c Abs. 2, gebündelt). -/
  subsequentTotalSentenceReservedPremise : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | suspendedUpToOneYear
  | suspendedUpToTwoYearsSpecial
  | legalOrderBarToSuspension
  | partialSuspensionExcludedCreditDoesNotExclude
  | probationWithinFrame
  | probationBeginOrAdjustmentPremise
  | conditionsForAtonementPermitted
  | conditionFromCataloguePermitted
  | offerRefrainFromConditions
  | directionsToBeIssued
  | directionFromCataloguePermitted
  | consentDirectionPermittedWithConsent
  | promiseRefrainFromDirections
  | probationOfficerSupervisionToOrder
  | probationOfficerRolePremise
  | laterDecisionPermittedPremise
  | revocationRequired
  | refrainFromRevocationByFurtherMeasures
  | probationExtensionWithinHalf
  | performanceMayBeCreditedPremise
  | remissionAfterProbationExpiryPremise
  | remissionRevocablePremise
  | restSuspendedTwoThirds
  | restSuspendedHalf
  | restCorrespondingProbationPremise
  | restSuspensionMayBeRefusedFalseInfoPremise
  | restApplicationDeadlineBarPremise
  | lifeRestSuspensionPremise
  | lifeAggregateSpecialSeverityPremise
  | aggregateSentenceDecisivePremise
  | aggregateProbationMinimumPremise
  | warningWithReservedSentence
  | forfeitureBesideWarning
  | warningInadmissibleBesideMeasures
  | warningProbationWithinFramePremise
  | warningDirectionFromCataloguePremise
  | reservedSentenceConvictionCorrespondingPremise
  | warningRemainsAfterExpiryPremise
  | aggregateRulesForReservedSentencePremise
  | subsequentTotalSentencePremise
  deriving Repr

def Outcome.text : Outcome → String
  | .suspendedUpToOneYear =>
      "Die Vollstreckung einer Freiheitsstrafe von nicht mehr als einem Jahr wird zur Bewährung ausgesetzt, wenn die günstige Erwartung und ihre Erwägungsgrundlage festgestellt sind und die Verteidigung der Rechtsordnung die Aussetzung nicht gebietet (§ 56 Abs. 1 und 3)."
  | .suspendedUpToTwoYearsSpecial =>
      "Die Vollstreckung einer Freiheitsstrafe bis zu zwei Jahren kann zur Bewährung ausgesetzt werden, wenn die Voraussetzungen des Absatzes 1, besondere Umstände nach Gesamtwürdigung und die Rechtsordnungsgrenze vorliegen (§ 56 Abs. 2 und 3)."
  | .legalOrderBarToSuspension =>
      "Die Vollstreckung wird nicht ausgesetzt, weil bei einer Freiheitsstrafe von mindestens sechs Monaten die Verteidigung der Rechtsordnung sie gebietet (§ 56 Abs. 3)."
  | .partialSuspensionExcludedCreditDoesNotExclude =>
      "Die Strafaussetzung kann nicht auf einen Teil der Strafe beschränkt werden; eine Anrechnung von Untersuchungshaft oder anderer Freiheitsentziehung schließt sie nicht aus (§ 56 Abs. 4)."
  | .probationWithinFrame =>
      "Die Bewährungszeit beträgt mindestens zwei und höchstens fünf Jahre (§ 56a Abs. 1)."
  | .probationBeginOrAdjustmentPremise =>
      "Die Bewährungszeit beginnt mit der Rechtskraft und kann nachträglich bis zum Mindestmaß verkürzt oder vor Ablauf bis zum Höchstmaß verlängert werden (§ 56a Abs. 2)."
  | .conditionsForAtonementPermitted =>
      "Das Gericht kann Auflagen zur Genugtuung für das begangene Unrecht erteilen, wenn keine unzumutbaren Anforderungen gestellt werden (§ 56b Abs. 1)."
  | .conditionFromCataloguePermitted =>
      "Eine Auflage aus dem Katalog ist zulässig, soweit ihre Erfüllung einer Schadenswiedergutmachung nicht entgegensteht (§ 56b Abs. 2)."
  | .offerRefrainFromConditions =>
      "Das Gericht sieht in der Regel vorläufig von Auflagen ab, wenn ein angemessenes Anerbieten zu erwarten ist (§ 56b Abs. 3)."
  | .directionsToBeIssued =>
      "Das Gericht erteilt Weisungen für die Bewährungszeit, wenn der Verurteilte ihrer Hilfe bedarf und keine unzumutbaren Anforderungen gestellt werden (§ 56c Abs. 1)."
  | .directionFromCataloguePermitted =>
      "Eine Weisung aus dem Katalog des Absatzes 2 kann erteilt werden (§ 56c Abs. 2)."
  | .consentDirectionPermittedWithConsent =>
      "Eine Weisung mit körperlichem Eingriff, Entziehungskur oder Heim- beziehungsweise Anstaltsaufenthalt darf nur mit Einwilligung erteilt werden (§ 56c Abs. 3)."
  | .promiseRefrainFromDirections =>
      "Das Gericht sieht in der Regel vorläufig von Weisungen ab, wenn die Einhaltung entsprechender Zusagen zu erwarten ist (§ 56c Abs. 4)."
  | .probationOfficerSupervisionToOrder =>
      "Die verurteilte Person wird der Aufsicht und Leitung einer Bewährungshelferin oder eines Bewährungshelfers unterstellt, wenn dies angezeigt oder der Regelfall des Absatzes 2 festgestellt ist (§ 56d Abs. 1 und 2)."
  | .probationOfficerRolePremise =>
      "Die Bewährungshilfe steht helfend und betreuend zur Seite, überwacht Auflagen, Weisungen, Anerbieten und Zusagen und teilt gröbliche oder beharrliche Verstöße dem Gericht mit (§ 56d Abs. 3)."
  | .laterDecisionPermittedPremise =>
      "Das Gericht kann Entscheidungen nach den §§ 56b bis 56d auch nachträglich treffen, ändern oder aufheben (§ 56e)."
  | .revocationRequired =>
      "Das Gericht widerruft die Strafaussetzung bei den festgestellten Widerrufsgründen (§ 56f Abs. 1)."
  | .refrainFromRevocationByFurtherMeasures =>
      "Das Gericht sieht vom Widerruf ab, wenn weitere Auflagen oder Weisungen, insbesondere Bewährungshilfe, ausreichen (§ 56f Abs. 2 Nr. 1)."
  | .probationExtensionWithinHalf =>
      "Die Verlängerung statt eines Widerrufs übersteigt nicht die Hälfte der zunächst bestimmten Bewährungszeit (§ 56f Abs. 2 Nr. 2 und Satz 2)."
  | .performanceMayBeCreditedPremise =>
      "Erbrachte Leistungen werden nicht erstattet; das Gericht kann Leistungen zu Auflagen nach § 56b Abs. 2 Nr. 2 bis 4 bei einem Widerruf auf die Strafe anrechnen (§ 56f Abs. 3)."
  | .remissionAfterProbationExpiryPremise =>
      "Widerruft das Gericht nicht, so erlässt es die Strafe nach Ablauf der Bewährungszeit (§ 56g Abs. 1)."
  | .remissionRevocablePremise =>
      "Der Straferlass kann unter den gebündelt festgestellten Voraussetzungen der Nummer 2 widerrufen werden (§ 56g Abs. 2)."
  | .restSuspendedTwoThirds =>
      "Der Rest einer zeitigen Freiheitsstrafe wird ausgesetzt, wenn zwei Drittel, mindestens jedoch zwei Monate, verbüßt sind, dies sicherheitsverantwortbar ist und die Person einwilligt (§ 57 Abs. 1 und 4)."
  | .restSuspendedHalf =>
      "Der Rest kann schon nach der Hälfte, mindestens jedoch sechs Monaten, verbüßt ausgesetzt werden, wenn eine Alternative des Absatzes 2 und die übrigen Voraussetzungen vorliegen (§ 57 Abs. 2 und 4)."
  | .restCorrespondingProbationPremise =>
      "Für den Strafrest gelten die §§ 56a bis 56e entsprechend; die Bewährungszeit unterschreitet den Strafrest nicht und nach einem verbüßten Jahr ist Bewährungshilfe in der Regel anzuordnen (§ 57 Abs. 3)."
  | .restSuspensionMayBeRefusedFalseInfoPremise =>
      "Das Gericht kann von der Strafrestaussetzung absehen, wenn unzureichende oder falsche Angaben über einziehungsunterliegende Taterträge gemacht werden (§ 57 Abs. 6)."
  | .restApplicationDeadlineBarPremise =>
      "Vor Ablauf einer festgesetzten Frist von höchstens sechs Monaten ist ein neuer Antrag auf Strafrestaussetzung unzulässig (§ 57 Abs. 7)."
  | .lifeRestSuspensionPremise =>
      "Der Rest einer lebenslangen Freiheitsstrafe wird nach fünfzehn verbüßten Jahren ausgesetzt, wenn nicht die besondere Schwere der Schuld die weitere Vollstreckung gebietet und die Voraussetzungen des § 57 Abs. 1 Nr. 2 und 3 vorliegen (§ 57a)."
  | .lifeAggregateSpecialSeverityPremise =>
      "Bei lebenslanger Gesamtstrafe werden die Einzeltaten für die besondere Schwere der Schuld zusammenfassend gewürdigt (§ 57b)."
  | .aggregateSentenceDecisivePremise =>
      "Bei mehreren Straftaten ist für die Strafaussetzung nach § 56 die Höhe der Gesamtstrafe maßgebend (§ 58 Abs. 1)."
  | .aggregateProbationMinimumPremise =>
      "In den Fällen des § 55 Abs. 1 verkürzt sich das Mindestmaß der neuen Bewährungszeit um die abgelaufene Zeit, jedoch nicht unter ein Jahr (§ 58 Abs. 2)."
  | .warningWithReservedSentence =>
      "Neben dem Schuldspruch kann verwarnt, die Geldstrafe bis zu einhundertachtzig Tagessätzen bestimmt und die Verurteilung vorbehalten werden, wenn die Nummern 1 bis 3 vorliegen (§ 59 Abs. 1)."
  | .forfeitureBesideWarning =>
      "Neben der Verwarnung kann auf Einziehung oder Unbrauchbarmachung erkannt werden (§ 59 Abs. 2 Satz 1)."
  | .warningInadmissibleBesideMeasures =>
      "Neben Maßregeln der Besserung und Sicherung ist die Verwarnung mit Strafvorbehalt nicht zulässig (§ 59 Abs. 2 Satz 2)."
  | .warningProbationWithinFramePremise =>
      "Die Bewährungszeit bei Verwarnung mit Strafvorbehalt beträgt mindestens ein und höchstens zwei Jahre (§ 59a Abs. 1)."
  | .warningDirectionFromCataloguePremise =>
      "Eine Weisung aus dem Katalog des § 59a Abs. 2 kann erteilt werden, wenn die allgemeinen Grenzen für Verwarnte gewahrt sind."
  | .reservedSentenceConvictionCorrespondingPremise =>
      "Für die Verurteilung zu der vorbehaltenen Strafe gilt § 56f entsprechend (§ 59b Abs. 1)."
  | .warningRemainsAfterExpiryPremise =>
      "Wird nicht zu der vorbehaltenen Strafe verurteilt, stellt das Gericht nach Ablauf der Bewährungszeit fest, dass es bei der Verwarnung sein Bewenden hat (§ 59b Abs. 2)."
  | .aggregateRulesForReservedSentencePremise =>
      "Bei mehreren Straftaten sind für die Bestimmung der vorbehaltenen Strafe die §§ 53 bis 55 entsprechend anzuwenden (§ 59c Abs. 1)."
  | .subsequentTotalSentencePremise =>
      "Bei nachträglicher Gesamtstrafenbildung steht die vorbehaltene Strafe in Fällen des § 55 einer erkannten Strafe gleich (§ 59c Abs. 2)."

/-- Zahlenprämisse: mit Feststellung als `.check`, ohne Feststellung offen. -/
def numericGuard (label : String) (measure : Option Nat) (test : Nat → Bool)
    (sources : List String) : Guard :=
  match measure with
  | some value => .check label (test value)
  | none => .fact label .unknown sources

/-- Paarprämisse für Gesamt- und verbüßte Monate: nur mit beiden Feststellungen als `.check`. -/
def pairGuard (label : String) (total served : Option Nat) (test : Nat → Nat → Bool)
    (sources : List String) : Guard :=
  match total, served with
  | some totalMonths, some servedMonths => .check label (test totalMonths servedMonths)
  | _, _ => .fact label .unknown sources

/-- Rechtsordnungsgrenze des § 56 Abs. 3 als Teil der Aussetzungsregeln: unter sechs
    Monaten greift sie nicht ein; sonst muss ihre Gebotenheit verneint sein. -/
def legalOrderGuard (facts : Facts) : Guard :=
  .any [numericGuard "Die Freiheitsstrafe beträgt weniger als sechs Monate"
      facts.sentenceMonths (fun months => months < 6) [legalOrderBarSource],
    .deny (.fact "Die Verteidigung der Rechtsordnung gebietet die Nichtaussetzung"
      facts.defenceRequiresSuspensionBar [legalOrderBarSource])]

/-- Halbjahresdecke der Verlängerung nach § 56f Abs. 2 Satz 2 als Paarprämisse. -/
def extensionGuard (facts : Facts) : Guard :=
  match facts.probationMonths, facts.extensionMonths with
  | some initial, some extension =>
      .check "Die Verlängerung übersteigt nicht die Hälfte der zunächst bestimmten Bewährungszeit"
        (extensionWithinHalf initial extension)
  | _, _ => .fact "Die Verlängerung übersteigt nicht die Hälfte der zunächst bestimmten Bewährungszeit"
      .unknown [extensionHalfSource]

def suspensionUpToOneYearRule (facts : Facts) : Branch Outcome :=
  ⟨"suspension-up-to-one-year", [suspensionOneYearSource, legalOrderBarSource], facts.actSubject, .suspendedUpToOneYear,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Freiheitsstrafe beträgt nicht mehr als ein Jahr"
        facts.sentenceMonths atMostOneYear [suspensionOneYearSource],
      .fact "Zu erwarten ist, dass der Verurteilte sich die Verurteilung zur Warnung dienen lässt und künftig auch ohne die Einwirkung des Strafvollzugs keine Straftaten begehen wird"
        facts.favourablePrognosis [suspensionOneYearSource],
      .fact "Persönlichkeit, Vorleben, Tatumstände, Nachtatverhalten, Lebensverhältnisse und erwartete Wirkungen der Aussetzung sind berücksichtigt"
        facts.prognosisConsiderations [suspensionOneYearSource],
      legalOrderGuard facts], some facts.decisionAt⟩

def suspensionUpToTwoYearsRule (facts : Facts) : Branch Outcome :=
  ⟨"suspension-up-to-two-years-special", [suspensionTwoYearsSource, legalOrderBarSource], facts.actSubject, .suspendedUpToTwoYearsSpecial,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Freiheitsstrafe übersteigt zwei Jahre nicht"
        facts.sentenceMonths upToTwoYears [suspensionTwoYearsSource],
      .fact "Zu erwarten ist, dass der Verurteilte sich die Verurteilung zur Warnung dienen lässt und künftig auch ohne die Einwirkung des Strafvollzugs keine Straftaten begehen wird"
        facts.favourablePrognosis [suspensionTwoYearsSource],
      .fact "Persönlichkeit, Vorleben, Tatumstände, Nachtatverhalten, Lebensverhältnisse und erwartete Wirkungen der Aussetzung sind berücksichtigt"
        facts.prognosisConsiderations [suspensionTwoYearsSource],
      .fact "Nach Gesamtwürdigung von Tat und Persönlichkeit liegen besondere Umstände vor; das Bemühen um Schadenswiedergutmachung ist berücksichtigt"
        facts.specialCircumstances [suspensionTwoYearsSource],
      legalOrderGuard facts], some facts.decisionAt⟩

def legalOrderBarRule (facts : Facts) : Branch Outcome :=
  ⟨"legal-order-bar-to-suspension", [legalOrderBarSource], facts.actSubject, .legalOrderBarToSuspension,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Freiheitsstrafe beträgt mindestens sechs Monate"
        facts.sentenceMonths atLeastSixMonths [legalOrderBarSource],
      .fact "Die Verteidigung der Rechtsordnung gebietet die Nichtaussetzung"
        facts.defenceRequiresSuspensionBar [legalOrderBarSource]], some facts.decisionAt⟩

def partialOrCreditRule (facts : Facts) : Branch Outcome :=
  ⟨"partial-suspension-or-credit", [partialCreditSource], facts.actSubject,
    .partialSuspensionExcludedCreditDoesNotExclude,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .any [.fact "Die Strafaussetzung wird auf einen Teil der Strafe beschränkt"
          facts.partialSuspensionProposed [partialCreditSource],
        .fact "Untersuchungshaft oder eine andere Freiheitsentziehung wird angerechnet"
          facts.custodyCredited [partialCreditSource]]], some facts.decisionAt⟩

def probationFrameRule (facts : Facts) : Branch Outcome :=
  ⟨"probation-period-frame", [probationFrameSource], facts.actSubject, .probationWithinFrame,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Bewährungszeit liegt zwischen zwei und fünf Jahren"
        facts.probationMonths withinProbationFrame [probationFrameSource]], some facts.decisionAt⟩

def probationBeginAdjustmentRule (facts : Facts) : Branch Outcome :=
  ⟨"probation-begin-or-adjustment", [probationBeginSource], facts.actSubject,
    .probationBeginOrAdjustmentPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Bewährungszeit liegt zwischen zwei und fünf Jahren"
        facts.probationMonths withinProbationFrame [probationBeginSource],
      .fact "Die Bewährungszeit beginnt mit der Rechtskraft; Verkürzung bis zum Mindestmaß oder Verlängerung bis zum Höchstmaß ist festzustellen"
        facts.probationBeginOrAdjustmentPremise [probationBeginSource]], some facts.decisionAt⟩

def conditionsGeneralRule (facts : Facts) : Branch Outcome :=
  ⟨"conditions-for-atonement", [conditionsGeneralSource], facts.actSubject, .conditionsForAtonementPermitted,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Auflagen dienen der Genugtuung für das begangene Unrecht"
        facts.conditionsSuitableForAtonement [conditionsGeneralSource],
      .fact "Keine unzumutbaren Anforderungen werden an den Verurteilten gestellt"
        facts.conditionsNotUnreasonable [conditionsGeneralSource]], some facts.decisionAt⟩

def conditionsCatalogueRule (facts : Facts) : Branch Outcome :=
  ⟨"condition-from-catalogue", [conditionsCatalogueSource], facts.actSubject, .conditionFromCataloguePermitted,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Eine Auflage aus dem Katalog des § 56b Abs. 2 Satz 1 Nr. 1 bis 4 ist ausgewählt"
        facts.conditionCatalogueSelected [conditionsCatalogueSource],
      .deny (.fact "Die Erfüllung der Auflage steht einer Wiedergutmachung des Schadens entgegen"
        facts.conditionConflictsWithRestitution [conditionsCatalogueSource])], some facts.decisionAt⟩

def offerRefrainRule (facts : Facts) : Branch Outcome :=
  ⟨"offer-refrain-from-conditions", [offerRefrainSource], facts.actSubject, .offerRefrainFromConditions,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Der Verurteilte erbietet sich zu angemessenen Leistungen der Genugtuung"
        facts.appropriateOfferMade [offerRefrainSource],
      .fact "Die Erfüllung des Anerbietens ist zu erwarten"
        facts.offerFulfilmentExpected [offerRefrainSource]], some facts.decisionAt⟩

def directionsGeneralRule (facts : Facts) : Branch Outcome :=
  ⟨"directions-to-be-issued", [directionsGeneralSource], facts.actSubject, .directionsToBeIssued,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Der Verurteilte bedarf der Weisungen, um keine Straftaten mehr zu begehen"
        facts.directionsNeeded [directionsGeneralSource],
      .fact "Keine unzumutbaren Anforderungen werden an die Lebensführung gestellt"
        facts.directionsNotUnreasonable [directionsGeneralSource]], some facts.decisionAt⟩

def directionsCatalogueRule (facts : Facts) : Branch Outcome :=
  ⟨"direction-from-catalogue", [directionsCatalogueSource], facts.actSubject, .directionFromCataloguePermitted,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Eine Weisung aus dem Katalog des § 56c Abs. 2 Nr. 1 bis 6 ist ausgewählt"
        facts.directionCatalogueSelected [directionsCatalogueSource]], some facts.decisionAt⟩

def consentDirectionRule (facts : Facts) : Branch Outcome :=
  ⟨"consent-direction-with-consent", [consentDirectionSource], facts.actSubject,
    .consentDirectionPermittedWithConsent,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Weisung betrifft eine Heilbehandlung mit körperlichem Eingriff, eine Entziehungskur oder einen Aufenthalt in Heim oder Anstalt"
        facts.consentRequiredDirectionSelected [consentDirectionSource],
      .fact "Der Verurteilte willigt in die Weisung ein"
        facts.directionConsentGiven [consentDirectionSource]], some facts.decisionAt⟩

def promiseRefrainRule (facts : Facts) : Branch Outcome :=
  ⟨"promise-refrain-from-directions", [promiseRefrainSource], facts.actSubject, .promiseRefrainFromDirections,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Der Verurteilte macht Zusagen für seine künftige Lebensführung"
        facts.directionPromisesMade [promiseRefrainSource],
      .fact "Die Einhaltung der Zusagen ist zu erwarten"
        facts.promiseComplianceExpected [promiseRefrainSource]], some facts.decisionAt⟩

def supervisionRule (facts : Facts) : Branch Outcome :=
  ⟨"probation-officer-supervision", [supervisionSource], facts.actSubject, .probationOfficerSupervisionToOrder,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .any [.fact "Die Unterstellung unter Bewährungshilfe ist angezeigt, um die Person von Straftaten abzuhalten"
          facts.supervisionIndicated [supervisionSource],
        .fact "Mehr als neun Monate sind ausgesetzt und die Person ist noch nicht 27 Jahre alt"
          facts.supervisionRegularPrerequisites [supervisionSource]]], some facts.decisionAt⟩

def officerRoleRule (facts : Facts) : Branch Outcome :=
  ⟨"probation-officer-role", [officerRoleSource], facts.actSubject, .probationOfficerRolePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Bewährungshilfe steht helfend und betreuend zur Seite, überwacht Auflagen, Weisungen, Anerbieten und Zusagen und teilt gröbliche oder beharrliche Verstöße mit"
        facts.officerRolePremise [officerRoleSource]], some facts.decisionAt⟩

def laterDecisionRule (facts : Facts) : Branch Outcome :=
  ⟨"later-decisions-conditions-directions-supervision", [laterDecisionSource], facts.actSubject,
    .laterDecisionPermittedPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Eine Entscheidung nach den §§ 56b bis 56d wird nachträglich getroffen, geändert oder aufgehoben"
        facts.laterDecisionPremise [laterDecisionSource]], some facts.decisionAt⟩

def revocationNewOffenceRule (facts : Facts) : Branch Outcome :=
  ⟨"revocation-new-offence-in-probation", [revocationNewOffenceSource, restCorrespondingRevocationSource],
    facts.actSubject, .revocationRequired,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Person begeht in der Bewährungszeit oder in der entsprechenden Zeit vor der Rechtskraft eine Straftat, durch die sich die Erwartung der Strafaussetzung nicht erfüllt"
        facts.newOffenceFrustratingExpectation [revocationNewOffenceSource]], some facts.decisionAt⟩

def revocationDirectionRule (facts : Facts) : Branch Outcome :=
  ⟨"revocation-direction-violation", [revocationDirectionSource], facts.actSubject, .revocationRequired,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Person verstößt gröblich oder beharrlich gegen Weisungen oder entzieht sich beharrlich der Bewährungshilfe und gibt Anlass zu erneuter Besorgnis"
        facts.grossPersistentDirectionViolationGround [revocationDirectionSource]], some facts.decisionAt⟩

def revocationConditionRule (facts : Facts) : Branch Outcome :=
  ⟨"revocation-condition-violation", [revocationConditionSource], facts.actSubject, .revocationRequired,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Person verstößt gröblich oder beharrlich gegen Auflagen"
        facts.grossPersistentConditionViolation [revocationConditionSource]], some facts.decisionAt⟩

def refrainRevocationRule (facts : Facts) : Branch Outcome :=
  ⟨"refrain-from-revocation-further-measures", [refrainRevocationSource], facts.actSubject,
    .refrainFromRevocationByFurtherMeasures,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Weitere Auflagen oder Weisungen, insbesondere Bewährungshilfe, reichen aus"
        facts.milderMeasureSufficient [refrainRevocationSource]], some facts.decisionAt⟩

def extensionHalfRule (facts : Facts) : Branch Outcome :=
  ⟨"probation-extension-within-half", [extensionHalfSource], facts.actSubject, .probationExtensionWithinHalf,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Bewährungs- oder Unterstellungszeit wird statt eines Widerrufs verlängert"
        facts.extensionInsteadOfRevocation [extensionHalfSource],
      extensionGuard facts], some facts.decisionAt⟩

def performanceCreditRule (facts : Facts) : Branch Outcome :=
  ⟨"performance-may-be-credited", [performanceCreditSource], facts.actSubject, .performanceMayBeCreditedPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Leistungen zu Auflagen nach § 56b Abs. 2 Satz 1 Nr. 2 bis 4 oder entsprechenden Anerbieten sind erbracht"
        facts.conditionPerformanceRendered [performanceCreditSource],
      .fact "Das Gericht rechnet diese Leistungen auf die Strafe an"
        facts.courtCreditsPerformanceToSentence [performanceCreditSource]], some facts.decisionAt⟩

def remissionRule (facts : Facts) : Branch Outcome :=
  ⟨"remission-after-probation", [remissionSource], facts.actSubject, .remissionAfterProbationExpiryPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Strafaussetzung wird nicht widerrufen und die Bewährungszeit ist abgelaufen"
        facts.noRevocationAndProbationExpired [remissionSource]], some facts.decisionAt⟩

def remissionRevocationRule (facts : Facts) : Branch Outcome :=
  ⟨"remission-revocation-premise", [remissionRevocationSource], facts.actSubject, .remissionRevocablePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Voraussetzungen des Widerrufs des Straferlasses einschließlich der Fristen liegen vor"
        facts.remissionRevocationGround [remissionRevocationSource]], some facts.decisionAt⟩

def restTwoThirdsRule (facts : Facts) : Branch Outcome :=
  ⟨"rest-suspension-two-thirds", [restTwoThirdsSource, restCreditedSource], facts.actSubject, .restSuspendedTwoThirds,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      pairGuard "Zwei Drittel der verhängten Strafe, mindestens jedoch zwei Monate, sind verbüßt"
        facts.totalSentenceMonths facts.servedMonths twoThirdsServed [restTwoThirdsSource, restCreditedSource],
      .fact "Die Aussetzung kann unter Berücksichtigung des Sicherheitsinteresses der Allgemeinheit verantwortet werden"
        facts.safetyInterestResponsible [restTwoThirdsSource],
      .fact "Die verurteilte Person willigt in die Strafrestaussetzung ein"
        facts.restSuspensionConsented [restTwoThirdsSource]], some facts.decisionAt⟩

def restHalfRule (facts : Facts) : Branch Outcome :=
  ⟨"rest-suspension-half", [restHalfSource, restCreditedSource], facts.actSubject, .restSuspendedHalf,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      pairGuard "Die Hälfte der Strafe, mindestens jedoch sechs Monate, ist verbüßt"
        facts.totalSentenceMonths facts.servedMonths halfServed [restHalfSource, restCreditedSource],
      .fact "Die Halbstrafe-Alternative des § 57 Abs. 2 Nr. 1 oder Nr. 2 liegt vor"
        facts.halfSuspensionGround [restHalfSource],
      .fact "Die Aussetzung kann unter Berücksichtigung des Sicherheitsinteresses der Allgemeinheit verantwortet werden"
        facts.safetyInterestResponsible [restHalfSource],
      .fact "Die verurteilte Person willigt in die Strafrestaussetzung ein"
        facts.restSuspensionConsented [restHalfSource]], some facts.decisionAt⟩

def restCorrespondingRule (facts : Facts) : Branch Outcome :=
  ⟨"rest-probation-corresponding-premise", [restCorrespondingSource], facts.actSubject,
    .restCorrespondingProbationPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Mindestens ein Jahr der Strafe ist vor der Strafrestaussetzung verbüßt"
        facts.servedMonths (fun months => 12 ≤ months) [restCorrespondingSource],
      .fact "Die §§ 56a bis 56e gelten entsprechend, die Bewährungszeit unterschreitet den Strafrest nicht und Bewährungshilfe ist in der Regel anzuordnen"
        facts.restCorrespondingPremise [restCorrespondingSource]], some facts.decisionAt⟩

def restFalseInfoRule (facts : Facts) : Branch Outcome :=
  ⟨"rest-suspension-may-be-refused-false-info", [restFalseInfoSource], facts.actSubject,
    .restSuspensionMayBeRefusedFalseInfoPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Person macht unzureichende oder falsche Angaben über den Verbleib einziehungsunterliegender Gegenstände"
        facts.falseInfoAboutConfiscationObjects [restFalseInfoSource]], some facts.decisionAt⟩

def restDeadlineRule (facts : Facts) : Branch Outcome :=
  ⟨"rest-application-deadline", [restDeadlineSource], facts.actSubject, .restApplicationDeadlineBarPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Eine Frist von höchstens sechs Monaten vor einem neuen Antrag ist festgesetzt"
        facts.restApplicationDeadlineSet [restDeadlineSource]], some facts.decisionAt⟩

def lifeRestRule (facts : Facts) : Branch Outcome :=
  ⟨"life-rest-suspension-premise",
    [lifeRestSource, lifeCreditedSource, lifeProbationSource, lifeDeadlineSource],
    facts.actSubject, .lifeRestSuspensionPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Fünfzehn Jahre der lebenslangen Strafe sind verbüßt"
        facts.lifeFifteenYearsServed [lifeRestSource],
      .deny (.fact "Die besondere Schwere der Schuld gebietet die weitere Vollstreckung"
        facts.specialSeverityRequiresContinuedExecution [lifeRestSource]),
      .fact "Die Aussetzung kann unter Berücksichtigung des Sicherheitsinteresses der Allgemeinheit verantwortet werden"
        facts.safetyInterestResponsible [lifeRestSource],
      .fact "Die verurteilte Person willigt in die Strafrestaussetzung ein"
        facts.restSuspensionConsented [lifeRestSource]], some facts.decisionAt⟩

def lifeAggregateRule (facts : Facts) : Branch Outcome :=
  ⟨"life-aggregate-special-severity", [lifeAggregateSource], facts.actSubject,
    .lifeAggregateSpecialSeverityPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Einzeltaten werden bei lebenslanger Gesamtstrafe zusammenfassend gewürdigt"
        facts.lifeAggregateAssessedTogether [lifeAggregateSource]], some facts.decisionAt⟩

def aggregateDecisiveRule (facts : Facts) : Branch Outcome :=
  ⟨"aggregate-sentence-decisive-for-suspension", [aggregateDecisiveSource], facts.actSubject,
    .aggregateSentenceDecisivePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Höhe der Gesamtstrafe ist für die Strafaussetzung nach § 56 maßgebend"
        facts.aggregateSentenceDecisive [aggregateDecisiveSource]], some facts.decisionAt⟩

def aggregateProbationMinRule (facts : Facts) : Branch Outcome :=
  ⟨"aggregate-probation-minimum-reduction", [aggregateProbationMinSource], facts.actSubject,
    .aggregateProbationMinimumPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Das Mindestmaß der neuen Bewährungszeit verkürzt sich um die abgelaufene Zeit, jedoch nicht unter ein Jahr"
        facts.aggregateProbationMinimumReduction [aggregateProbationMinSource]], some facts.decisionAt⟩

def warningRule (facts : Facts) : Branch Outcome :=
  ⟨"warning-with-reserved-sentence", [warningSource], facts.actSubject, .warningWithReservedSentence,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die verwirkte Geldstrafe beträgt bis zu einhundertachtzig Tagessätze"
        facts.fineRates withinWarningFineRates [warningSource],
      .fact "Zu erwarten ist, dass der Täter künftig auch ohne Verurteilung zu Strafe keine Straftaten begehen wird"
        facts.warningPrognosis [warningSource],
      .fact "Besondere Umstände machen die Verhängung von Strafe entbehrlich"
        facts.specialCircumstancesPunishmentDispensable [warningSource],
      .deny (.fact "Die Verteidigung der Rechtsordnung gebietet die Verurteilung zu Strafe"
        facts.legalOrderRequiresConviction [warningSource])], some facts.decisionAt⟩

def forfeitureBesideWarningRule (facts : Facts) : Branch Outcome :=
  ⟨"forfeiture-beside-warning", [forfeitureBesideWarningSource], facts.actSubject, .forfeitureBesideWarning,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Neben der Verwarnung wird auf Einziehung oder Unbrauchbarmachung erkannt"
        facts.forfeitureBesideWarning [forfeitureBesideWarningSource]], some facts.decisionAt⟩

def measuresBesideWarningRule (facts : Facts) : Branch Outcome :=
  ⟨"warning-inadmissible-beside-measures", [measuresBesideWarningSource], facts.actSubject,
    .warningInadmissibleBesideMeasures,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Neben Maßregeln der Besserung und Sicherung steht die Verwarnung zur Prüfung"
        facts.measuresBesideWarning [measuresBesideWarningSource]], some facts.decisionAt⟩

def warningProbationFrameRule (facts : Facts) : Branch Outcome :=
  ⟨"warning-probation-frame", [warningProbationSource], facts.actSubject, .warningProbationWithinFramePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      numericGuard "Die Bewährungszeit bei Verwarnung liegt zwischen einem und zwei Jahren"
        facts.warningProbationMonths withinWarningProbationFrame [warningProbationSource]], some facts.decisionAt⟩

def warningDirectionCatalogueRule (facts : Facts) : Branch Outcome :=
  ⟨"warning-direction-from-catalogue", [warningDirectionSource], facts.actSubject,
    .warningDirectionFromCataloguePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Eine Weisung aus dem Katalog des § 59a Abs. 2 ist ausgewählt"
        facts.warningDirectionCatalogueSelected [warningDirectionSource]], some facts.decisionAt⟩

def reservedConvictionRule (facts : Facts) : Branch Outcome :=
  ⟨"reserved-sentence-conviction-corresponding", [reservedConvictionSource], facts.actSubject,
    .reservedSentenceConvictionCorrespondingPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Für die Verurteilung zu der vorbehaltenen Strafe gilt § 56f entsprechend"
        facts.reservedSentence56fCorresponding [reservedConvictionSource]], some facts.decisionAt⟩

def warningRemainsRule (facts : Facts) : Branch Outcome :=
  ⟨"warning-remains-after-expiry", [warningRemainsSource], facts.actSubject, .warningRemainsAfterExpiryPremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Nach Ablauf der Bewährungszeit hat es bei der Verwarnung sein Bewenden"
        facts.warningConfirmedAfterExpiry [warningRemainsSource]], some facts.decisionAt⟩

def aggregateReservedRule (facts : Facts) : Branch Outcome :=
  ⟨"aggregate-rules-for-reserved-sentence", [aggregateReservedSource], facts.actSubject,
    .aggregateRulesForReservedSentencePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die §§ 53 bis 55 sind für die Bestimmung der vorbehaltenen Strafe entsprechend anzuwenden"
        facts.aggregateRulesForReservedSentence [aggregateReservedSource]], some facts.decisionAt⟩

def subsequentTotalRule (facts : Facts) : Branch Outcome :=
  ⟨"subsequent-total-sentence-reserved", [subsequentTotalSource], facts.actSubject, .subsequentTotalSentencePremise,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die vorbehaltene Strafe steht in den Fällen des § 55 einer erkannten Strafe gleich"
        facts.subsequentTotalSentenceReservedPremise [subsequentTotalSource]], some facts.decisionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  suspensionUpToOneYearRule facts, suspensionUpToTwoYearsRule facts, legalOrderBarRule facts,
  partialOrCreditRule facts, probationFrameRule facts, probationBeginAdjustmentRule facts,
  conditionsGeneralRule facts, conditionsCatalogueRule facts, offerRefrainRule facts,
  directionsGeneralRule facts, directionsCatalogueRule facts, consentDirectionRule facts,
  promiseRefrainRule facts, supervisionRule facts, officerRoleRule facts, laterDecisionRule facts,
  revocationNewOffenceRule facts, revocationDirectionRule facts, revocationConditionRule facts,
  refrainRevocationRule facts, extensionHalfRule facts, performanceCreditRule facts,
  remissionRule facts, remissionRevocationRule facts, restTwoThirdsRule facts, restHalfRule facts,
  restCorrespondingRule facts, restFalseInfoRule facts, restDeadlineRule facts, lifeRestRule facts,
  lifeAggregateRule facts, aggregateDecisiveRule facts, aggregateProbationMinRule facts,
  warningRule facts, forfeitureBesideWarningRule facts, measuresBesideWarningRule facts,
  warningProbationFrameRule facts, warningDirectionCatalogueRule facts, reservedConvictionRule facts,
  warningRemainsRule facts, aggregateReservedRule facts, subsequentTotalRule facts ]

theorem suspensionBoundaries :
    atMostOneYear 12 = true ∧ atMostOneYear 13 = false ∧
    upToTwoYears 24 = true ∧ upToTwoYears 25 = false ∧
    atMostOneYear 1 = true ∧ atLeastSixMonths 5 = false ∧ atLeastSixMonths 6 = true := by
  decide

theorem probationBoundaries :
    withinProbationFrame 23 = false ∧ withinProbationFrame 24 = true ∧
    withinProbationFrame 60 = true ∧ withinProbationFrame 61 = false ∧
    withinWarningProbationFrame 11 = false ∧ withinWarningProbationFrame 12 = true ∧
    withinWarningProbationFrame 24 = true ∧ withinWarningProbationFrame 25 = false := by
  decide

theorem warningBoundaries :
    withinWarningFineRates 180 = true ∧ withinWarningFineRates 181 = false ∧
    withinWarningFineRates 0 = true := by
  decide

theorem restBoundaries :
    twoThirdsServed 36 24 = true ∧ twoThirdsServed 36 23 = false ∧
    twoThirdsServed 3 2 = true ∧ twoThirdsServed 100 2 = false ∧
    halfServed 24 12 = true ∧ halfServed 10 5 = false ∧ halfServed 12 6 = true ∧
    halfServed 24 11 = false := by
  decide

theorem extensionBoundaries :
    extensionWithinHalf 36 18 = true ∧ extensionWithinHalf 36 19 = false ∧
    extensionWithinHalf 60 30 = true ∧ extensionWithinHalf 60 31 = false ∧
    extensionWithinHalf 24 12 = true := by
  decide

theorem legalOrderDefence_blocksSuspensionUpToOneYear (facts : Facts)
    (defence : facts.defenceRequiresSuspensionBar = .yes)
    (sentence : facts.sentenceMonths = some 8) :
    (suspensionUpToOneYearRule facts).supported = false := by
  simp [suspensionUpToOneYearRule, legalOrderGuard, Branch.supported, Guard.all, Guard.any,
    Guard.deny, Guard.fact, Guard.established, Guard.check, numericGuard, atMostOneYear,
    defence, sentence, observedTime]

theorem conditionConflict_blocksCatalogueCondition (facts : Facts)
    (selected : facts.conditionCatalogueSelected = .yes)
    (conflict : facts.conditionConflictsWithRestitution = .yes) :
    (conditionsCatalogueRule facts).supported = false := by
  simp [conditionsCatalogueRule, Branch.supported, Guard.all, Guard.deny, Guard.fact,
    Guard.established, selected, conflict]

theorem consentRefusal_blocksConsentDirection (facts : Facts)
    (selected : facts.consentRequiredDirectionSelected = .yes)
    (consent : facts.directionConsentGiven = .no) :
    (consentDirectionRule facts).supported = false := by
  simp [consentDirectionRule, Branch.supported, Guard.all, Guard.fact, Guard.established,
    selected, consent]

theorem restBelowTwoThirds_refuted (facts : Facts)
    (total : facts.totalSentenceMonths = some 36)
    (served : facts.servedMonths = some 23) :
    (restTwoThirdsRule facts).supported = false := by
  simp [restTwoThirdsRule, pairGuard, twoThirdsServed, Branch.supported, Guard.all,
    Guard.established, Guard.check, total, served, observedTime]

theorem extensionOverHalf_refuted (facts : Facts)
    (initial : facts.probationMonths = some 36)
    (extension : facts.extensionMonths = some 19) :
    (extensionHalfRule facts).supported = false := by
  simp [extensionHalfRule, extensionGuard, extensionWithinHalf, Branch.supported, Guard.all,
    Guard.established, Guard.check, Guard.fact, initial, extension, observedTime]

private def base : Facts := {
  sentenceMonths := none
  probationMonths := none
  extensionMonths := none
  totalSentenceMonths := none
  servedMonths := none
  fineRates := none
  warningProbationMonths := none
  favourablePrognosis := .no
  prognosisConsiderations := .no
  specialCircumstances := .no
  defenceRequiresSuspensionBar := .no
  partialSuspensionProposed := .no
  custodyCredited := .no
  probationBeginOrAdjustmentPremise := .no
  conditionsSuitableForAtonement := .no
  conditionsNotUnreasonable := .no
  conditionCatalogueSelected := .no
  conditionConflictsWithRestitution := .no
  appropriateOfferMade := .no
  offerFulfilmentExpected := .no
  directionsNeeded := .no
  directionsNotUnreasonable := .no
  directionCatalogueSelected := .no
  consentRequiredDirectionSelected := .no
  directionConsentGiven := .no
  directionPromisesMade := .no
  promiseComplianceExpected := .no
  supervisionIndicated := .no
  supervisionRegularPrerequisites := .no
  officerRolePremise := .no
  laterDecisionPremise := .no
  newOffenceFrustratingExpectation := .no
  grossPersistentDirectionViolationGround := .no
  grossPersistentConditionViolation := .no
  milderMeasureSufficient := .no
  extensionInsteadOfRevocation := .no
  conditionPerformanceRendered := .no
  courtCreditsPerformanceToSentence := .no
  noRevocationAndProbationExpired := .no
  remissionRevocationGround := .no
  safetyInterestResponsible := .no
  restSuspensionConsented := .no
  halfSuspensionGround := .no
  restCorrespondingPremise := .no
  falseInfoAboutConfiscationObjects := .no
  restApplicationDeadlineSet := .no
  lifeFifteenYearsServed := .no
  specialSeverityRequiresContinuedExecution := .no
  lifeAggregateAssessedTogether := .no
  aggregateSentenceDecisive := .no
  aggregateProbationMinimumReduction := .no
  warningPrognosis := .no
  specialCircumstancesPunishmentDispensable := .no
  legalOrderRequiresConviction := .no
  forfeitureBesideWarning := .no
  measuresBesideWarning := .no
  warningDirectionCatalogueSelected := .no
  reservedSentence56fCorresponding := .no
  warningConfirmedAfterExpiry := .no
  aggregateRulesForReservedSentence := .no
  subsequentTotalSentenceReservedPremise := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem suspensionCases :
    (suspensionUpToOneYearRule { base with sentenceMonths := some 12, favourablePrognosis := .yes, prognosisConsiderations := .yes }).supported = true ∧
    (suspensionUpToOneYearRule { base with sentenceMonths := some 13, favourablePrognosis := .yes, prognosisConsiderations := .yes }).supported = false ∧
    (suspensionUpToTwoYearsRule { base with sentenceMonths := some 24, favourablePrognosis := .yes, prognosisConsiderations := .yes, specialCircumstances := .yes }).supported = true ∧
    (suspensionUpToTwoYearsRule { base with sentenceMonths := some 25, favourablePrognosis := .yes, prognosisConsiderations := .yes, specialCircumstances := .yes }).supported = false ∧
    (suspensionUpToTwoYearsRule { base with sentenceMonths := some 18, favourablePrognosis := .yes, prognosisConsiderations := .yes, specialCircumstances := .no }).supported = false ∧
    (suspensionUpToOneYearRule { base with sentenceMonths := some 8, favourablePrognosis := .yes, prognosisConsiderations := .yes, defenceRequiresSuspensionBar := .yes }).supported = false ∧
    (legalOrderBarRule { base with sentenceMonths := some 8, defenceRequiresSuspensionBar := .yes }).supported = true ∧
    (suspensionUpToOneYearRule { base with sentenceMonths := some 3, favourablePrognosis := .yes, prognosisConsiderations := .yes, defenceRequiresSuspensionBar := .yes }).supported = true ∧
    (legalOrderBarRule { base with sentenceMonths := some 3, defenceRequiresSuspensionBar := .yes }).supported = false ∧
    openBranch (suspensionUpToOneYearRule { base with sentenceMonths := some 12, favourablePrognosis := .unknown, prognosisConsiderations := .yes }) = true ∧
    (partialOrCreditRule { base with partialSuspensionProposed := .yes }).supported = true ∧
    (partialOrCreditRule { base with custodyCredited := .yes }).supported = true ∧
    (partialOrCreditRule base).supported = false := by
  decide

theorem probationCases :
    (probationFrameRule { base with probationMonths := some 24 }).supported = true ∧
    (probationFrameRule { base with probationMonths := some 60 }).supported = true ∧
    (probationFrameRule { base with probationMonths := some 61 }).supported = false ∧
    (probationFrameRule { base with probationMonths := some 23 }).supported = false ∧
    openBranch (probationFrameRule base) = true ∧
    (probationBeginAdjustmentRule { base with probationMonths := some 36, probationBeginOrAdjustmentPremise := .yes }).supported = true ∧
    (probationBeginAdjustmentRule { base with probationMonths := some 61, probationBeginOrAdjustmentPremise := .yes }).supported = false := by
  decide

theorem conditionsDirectionsCases :
    (conditionsGeneralRule { base with conditionsSuitableForAtonement := .yes, conditionsNotUnreasonable := .yes }).supported = true ∧
    (conditionsGeneralRule { base with conditionsSuitableForAtonement := .yes, conditionsNotUnreasonable := .no }).supported = false ∧
    (conditionsCatalogueRule { base with conditionCatalogueSelected := .yes }).supported = true ∧
    (conditionsCatalogueRule { base with conditionCatalogueSelected := .yes, conditionConflictsWithRestitution := .yes }).supported = false ∧
    (offerRefrainRule { base with appropriateOfferMade := .yes, offerFulfilmentExpected := .yes }).supported = true ∧
    (directionsGeneralRule { base with directionsNeeded := .yes, directionsNotUnreasonable := .yes }).supported = true ∧
    (directionsCatalogueRule { base with directionCatalogueSelected := .yes }).supported = true ∧
    (consentDirectionRule { base with consentRequiredDirectionSelected := .yes, directionConsentGiven := .yes }).supported = true ∧
    (consentDirectionRule { base with consentRequiredDirectionSelected := .yes, directionConsentGiven := .no }).supported = false ∧
    (promiseRefrainRule { base with directionPromisesMade := .yes, promiseComplianceExpected := .yes }).supported = true := by
  decide

theorem revocationCases :
    (revocationNewOffenceRule { base with newOffenceFrustratingExpectation := .yes }).supported = true ∧
    (revocationDirectionRule { base with grossPersistentDirectionViolationGround := .yes }).supported = true ∧
    (revocationConditionRule { base with grossPersistentConditionViolation := .yes }).supported = true ∧
    (revocationConditionRule { base with grossPersistentConditionViolation := .no, milderMeasureSufficient := .yes }).supported = false ∧
    (refrainRevocationRule { base with milderMeasureSufficient := .yes }).supported = true ∧
    (extensionHalfRule { base with probationMonths := some 36, extensionMonths := some 18, extensionInsteadOfRevocation := .yes }).supported = true ∧
    (extensionHalfRule { base with probationMonths := some 36, extensionMonths := some 19, extensionInsteadOfRevocation := .yes }).supported = false ∧
    (performanceCreditRule { base with conditionPerformanceRendered := .yes, courtCreditsPerformanceToSentence := .yes }).supported = true ∧
    (remissionRule { base with noRevocationAndProbationExpired := .yes }).supported = true ∧
    (remissionRevocationRule { base with remissionRevocationGround := .yes }).supported = true := by
  decide

theorem restCases :
    (restTwoThirdsRule { base with totalSentenceMonths := some 36, servedMonths := some 24, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = true ∧
    (restTwoThirdsRule { base with totalSentenceMonths := some 36, servedMonths := some 23, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = false ∧
    (restTwoThirdsRule { base with totalSentenceMonths := some 36, servedMonths := some 24, safetyInterestResponsible := .no, restSuspensionConsented := .yes }).supported = false ∧
    (restHalfRule { base with totalSentenceMonths := some 24, servedMonths := some 12, halfSuspensionGround := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = true ∧
    (restHalfRule { base with totalSentenceMonths := some 10, servedMonths := some 5, halfSuspensionGround := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = false ∧
    (restHalfRule { base with totalSentenceMonths := some 24, servedMonths := some 12, halfSuspensionGround := .no, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = false ∧
    (restCorrespondingRule { base with servedMonths := some 24, restCorrespondingPremise := .yes }).supported = true ∧
    (restFalseInfoRule { base with falseInfoAboutConfiscationObjects := .yes }).supported = true ∧
    (restDeadlineRule { base with restApplicationDeadlineSet := .yes }).supported = true ∧
    openBranch (restTwoThirdsRule { base with totalSentenceMonths := some 36, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }) = true := by
  decide

theorem warningCases :
    (warningRule { base with fineRates := some 180, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes }).supported = true ∧
    (warningRule { base with fineRates := some 181, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes }).supported = false ∧
    (warningRule { base with fineRates := some 90, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes, legalOrderRequiresConviction := .yes }).supported = false ∧
    (forfeitureBesideWarningRule { base with forfeitureBesideWarning := .yes }).supported = true ∧
    (measuresBesideWarningRule { base with measuresBesideWarning := .yes }).supported = true ∧
    (warningProbationFrameRule { base with warningProbationMonths := some 12 }).supported = true ∧
    (warningProbationFrameRule { base with warningProbationMonths := some 24 }).supported = true ∧
    (warningProbationFrameRule { base with warningProbationMonths := some 25 }).supported = false ∧
    (warningDirectionCatalogueRule { base with warningDirectionCatalogueSelected := .yes }).supported = true := by
  decide

theorem premiseCases :
    (supervisionRule { base with supervisionIndicated := .yes }).supported = true ∧
    (supervisionRule { base with supervisionRegularPrerequisites := .yes }).supported = true ∧
    (officerRoleRule { base with officerRolePremise := .yes }).supported = true ∧
    (laterDecisionRule { base with laterDecisionPremise := .yes }).supported = true ∧
    (lifeRestRule { base with lifeFifteenYearsServed := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = true ∧
    (lifeRestRule { base with lifeFifteenYearsServed := .yes, specialSeverityRequiresContinuedExecution := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes }).supported = false ∧
    (lifeAggregateRule { base with lifeAggregateAssessedTogether := .yes }).supported = true ∧
    (aggregateDecisiveRule { base with aggregateSentenceDecisive := .yes }).supported = true ∧
    (aggregateProbationMinRule { base with aggregateProbationMinimumReduction := .yes }).supported = true ∧
    (reservedConvictionRule { base with reservedSentence56fCorresponding := .yes }).supported = true ∧
    (warningRemainsRule { base with warningConfirmedAfterExpiry := .yes }).supported = true ∧
    (aggregateReservedRule { base with aggregateRulesForReservedSentence := .yes }).supported = true ∧
    (subsequentTotalRule { base with subsequentTotalSentenceReservedPremise := .yes }).supported = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "suspension"
  title := "Strafaussetzung zur Bewährung, Auflagen, Weisungen, Widerruf, Strafrestaussetzung und Verwarnung mit Strafvorbehalt (§§ 56 bis 59c StGB)"
  cases := [
    exampleCase "su-suspension-twelve-months-prognosis"
      "Die Freiheitsstrafe beträgt zwölf Monate; die günstige Sozialprognose und ihre Erwägungsgrundlage sind festgestellt, die Verteidigung der Rechtsordnung gebietet die Aussetzung nicht."
      { base with sentenceMonths := some 12, favourablePrognosis := .yes, prognosisConsiderations := .yes },
    exampleCase "su-suspension-thirteen-months-special-required"
      "Die Freiheitsstrafe beträgt dreizehn Monate; besondere Umstände für eine Aussetzung über ein Jahr sind nicht festgestellt."
      { base with sentenceMonths := some 13, favourablePrognosis := .yes, prognosisConsiderations := .yes },
    exampleCase "su-suspension-twentyfour-special-circumstances"
      "Die Freiheitsstrafe beträgt vierundzwanzig Monate; günstige Prognose und besondere Umstände nach Gesamtwürdigung sind festgestellt."
      { base with sentenceMonths := some 24, favourablePrognosis := .yes, prognosisConsiderations := .yes, specialCircumstances := .yes },
    exampleCase "su-suspension-twentyfive-over-two-years"
      "Die Freiheitsstrafe beträgt fünfundzwanzig Monate; besondere Umstände sind festgestellt, die Zweijahresgrenze ist jedoch überschritten."
      { base with sentenceMonths := some 25, favourablePrognosis := .yes, prognosisConsiderations := .yes, specialCircumstances := .yes },
    exampleCase "su-suspension-defence-bar"
      "Die Freiheitsstrafe beträgt acht Monate; günstige Prognose liegt vor, aber die Verteidigung der Rechtsordnung gebietet die Nichtaussetzung."
      { base with sentenceMonths := some 8, favourablePrognosis := .yes, prognosisConsiderations := .yes, defenceRequiresSuspensionBar := .yes },
    exampleCase "su-suspension-defence-below-six-months"
      "Die Freiheitsstrafe beträgt drei Monate; günstige Prognose liegt vor und die Rechtsordnung würde die Aussetzung gebieten, die Sechsmonatsgrenze des Absatzes 3 ist jedoch nicht erreicht."
      { base with sentenceMonths := some 3, favourablePrognosis := .yes, prognosisConsiderations := .yes, defenceRequiresSuspensionBar := .yes },
    exampleCase "su-suspension-prognosis-open"
      "Die Freiheitsstrafe beträgt zwölf Monate; ihre Erwägungsgrundlage ist festgestellt, die günstige Sozialprognose ist jedoch ungeklärt."
      { base with sentenceMonths := some 12, favourablePrognosis := .unknown, prognosisConsiderations := .yes },
    exampleCase "su-partial-or-credit"
      "Eine Beschränkung der Strafaussetzung auf einen Teil der Strafe wird vorgeschlagen."
      { base with partialSuspensionProposed := .yes },
    exampleCase "su-probation-sixty-months"
      "Die bestimmte Bewährungszeit beträgt sechzig Monate."
      { base with probationMonths := some 60 },
    exampleCase "su-probation-sixtyone-months"
      "Die bestimmte Bewährungszeit beträgt einundsechzig Monate."
      { base with probationMonths := some 61 },
    exampleCase "su-probation-begin-adjustment"
      "Die Bewährungszeit von sechsunddreißig Monaten beginnt mit der Rechtskraft; eine Anpassung im Rahmen ist festgestellt."
      { base with probationMonths := some 36, probationBeginOrAdjustmentPremise := .yes },
    exampleCase "su-conditions-and-directions"
      "Auflagen zur Genugtuung ohne unzumutbare Anforderungen und eine katalogisierte Auflage ohne Wiedergutmachungskonflikt sowie Weisungen mit katalogisierter Weisung sind festgestellt."
      { base with conditionsSuitableForAtonement := .yes, conditionsNotUnreasonable := .yes, conditionCatalogueSelected := .yes, directionsNeeded := .yes, directionsNotUnreasonable := .yes, directionCatalogueSelected := .yes },
    exampleCase "su-condition-conflict-offer-promise"
      "Eine katalogisierte Auflage steht der Wiedergutmachung entgegen; zugleich liegt ein angemessenes Anerbieten mit erwarteter Erfüllung und eine Weisungszusage mit erwarteter Einhaltung vor."
      { base with conditionCatalogueSelected := .yes, conditionConflictsWithRestitution := .yes, appropriateOfferMade := .yes, offerFulfilmentExpected := .yes, directionPromisesMade := .yes, promiseComplianceExpected := .yes },
    exampleCase "su-consent-direction"
      "Eine einwilligungsbedürftige Weisung nach § 56c Abs. 3 ist ausgewählt und die Einwilligung des Verurteilten liegt vor."
      { base with consentRequiredDirectionSelected := .yes, directionConsentGiven := .yes },
    exampleCase "su-revocation-new-offence"
      "In der Bewährungszeit wird eine Straftat begangen, durch die sich die der Strafaussetzung zugrunde liegende Erwartung nicht erfüllt."
      { base with newOffenceFrustratingExpectation := .yes },
    exampleCase "su-revocation-and-refrain"
      "Gröbliche oder beharrliche Verstöße gegen Auflagen und Weisungen liegen vor, aber weitere Auflagen, Weisungen oder Bewährungshilfe reichen aus."
      { base with grossPersistentConditionViolation := .yes, grossPersistentDirectionViolationGround := .yes, milderMeasureSufficient := .yes },
    exampleCase "su-extension-within-half"
      "Statt eines Widerrufs wird die zunächst sechsunddreißig Monate betragende Bewährungszeit um achtzehn Monate verlängert."
      { base with probationMonths := some 36, extensionMonths := some 18, extensionInsteadOfRevocation := .yes },
    exampleCase "su-performance-credit-and-remission"
      "Leistungen zu einer Geldauflage sind erbracht und werden angerechnet; die Strafaussetzung wird nicht widerrufen und die Bewährungszeit ist abgelaufen."
      { base with conditionPerformanceRendered := .yes, courtCreditsPerformanceToSentence := .yes, noRevocationAndProbationExpired := .yes },
    exampleCase "su-rest-two-thirds-exact"
      "Von einer sechsunddreißigmonatigen Strafe sind vierundzwanzig Monate verbüßt; Sicherheitsverantwortung und Einwilligung liegen vor."
      { base with totalSentenceMonths := some 36, servedMonths := some 24, safetyInterestResponsible := .yes, restSuspensionConsented := .yes },
    exampleCase "su-rest-two-thirds-just-under"
      "Von einer sechsunddreißigmonatigen Strafe sind dreiundzwanzig Monate verbüßt; Sicherheitsverantwortung und Einwilligung liegen vor."
      { base with totalSentenceMonths := some 36, servedMonths := some 23, safetyInterestResponsible := .yes, restSuspensionConsented := .yes },
    exampleCase "su-rest-half-exact"
      "Von einer vierundzwanzigmonatigen Strafe sind zwölf Monate verbüßt; die Halbstrafe-Alternative sowie Sicherheitsverantwortung und Einwilligung liegen vor."
      { base with totalSentenceMonths := some 24, servedMonths := some 12, halfSuspensionGround := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes },
    exampleCase "su-rest-half-below-six-months-minimum"
      "Von einer zehnmonatigen Strafe sind fünf Monate verbüßt; die Halbstrafe-Alternative sowie Sicherheitsverantwortung und Einwilligung liegen vor, das Sechsmonatsmindestmaß ist nicht erreicht."
      { base with totalSentenceMonths := some 10, servedMonths := some 5, halfSuspensionGround := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes },
    exampleCase "su-rest-corresponding-false-info-deadline"
      "Vierundzwanzig Monate sind verbüßt; die entsprechende Anwendung für den Strafrest ist festgestellt, falsche Angaben zu Taterträgen liegen vor und eine Antragsfrist ist gesetzt."
      { base with servedMonths := some 24, restCorrespondingPremise := .yes, falseInfoAboutConfiscationObjects := .yes, restApplicationDeadlineSet := .yes },
    exampleCase "su-warning-180-rates"
      "Verwirkt sind einhundertachtzig Tagessätze; Prognose, besondere Umstände und das fehlende Gebot der Rechtsordnung liegen vor."
      { base with fineRates := some 180, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes },
    exampleCase "su-warning-181-rates"
      "Verwirkt sind einhunderteinundachtzig Tagessätze; Prognose und besondere Umstände liegen vor, die Bewährungszeit bei Verwarnung beträgt fünfundzwanzig Monate."
      { base with fineRates := some 181, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes, warningProbationMonths := some 25 },
    exampleCase "su-warning-measures-and-forfeiture"
      "Verwirkt sind neunzig Tagessätze und die Voraussetzungen der Verwarnung liegen vor; daneben sind Einziehung und eine Maßregel im Gespräch."
      { base with fineRates := some 90, warningPrognosis := .yes, specialCircumstancesPunishmentDispensable := .yes, forfeitureBesideWarning := .yes, measuresBesideWarning := .yes },
    exampleCase "su-remission-revocation-premise"
      "Die gebündelten Voraussetzungen für einen Widerruf des Straferlasses nach einer vorsätzlichen Tat in der Bewährungszeit und innerhalb der Fristen liegen vor."
      { base with remissionRevocationGround := .yes },
    exampleCase "su-supervision-later-and-officer-role"
      "Bewährungshilfe ist angezeigt, ihre Aufgaben nach Absatz 3 sind festgestellt und eine nachträgliche Entscheidung nach § 56e ist zu treffen."
      { base with supervisionIndicated := .yes, officerRolePremise := .yes, laterDecisionPremise := .yes },
    exampleCase "su-life-aggregate-premises"
      "Bei lebenslanger Strafe sind fünfzehn Jahre verbüßt, die besondere Schwere gebietet die weitere Vollstreckung nicht, Sicherheitsverantwortung und Einwilligung liegen vor; Einzeltaten und Gesamtstrafe sind als Prämissen festgestellt."
      { base with lifeFifteenYearsServed := .yes, safetyInterestResponsible := .yes, restSuspensionConsented := .yes, lifeAggregateAssessedTogether := .yes, aggregateSentenceDecisive := .yes, aggregateProbationMinimumReduction := .yes },
    exampleCase "su-warning-probation-and-reserved-premises"
      "Die Bewährungszeit bei Verwarnung beträgt achtzehn Monate; eine katalogisierte Weisung, die entsprechende Verurteilung zur vorbehaltenen Strafe, die Feststellung nach Ablauf, die Gesamtstrafenregeln und die nachträgliche Gesamtstrafe sind als Prämissen festgestellt."
      { base with warningProbationMonths := some 18, warningDirectionCatalogueSelected := .yes, reservedSentence56fCorresponding := .yes, warningConfirmedAfterExpiry := .yes, aggregateRulesForReservedSentence := .yes, subsequentTotalSentenceReservedPremise := .yes }] }

end GermanLegalLean.StGB.Suspension
