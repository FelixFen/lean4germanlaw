import GermanLegalLean.Statutes.BGB.AdoptionEligibilityAndChildConsent
import GermanLegalLean.Statutes.BGB.CustodyContactAndCare

namespace GermanLegalLean.BGB.AdoptionConsentsAndProcedure

open KinshipAndParentage (Actor Capacity Declaration Event ParentageOrigin)
open AdoptionEligibilityAndChildConsent (FormalConsent RelatedAct)

private def parentRequiredId := "bgb.1747.1.1.parental-consent-required"
private def assumedFatherId := "bgb.1747.1.2.father-for-adoption-consent"
private def eightWeeksId := "bgb.1747.2.1.age-at-least-eight-weeks"
private def applicantIdentityNotNeededId := "bgb.1747.2.2.fixed-adopter-identity-unknown-to-parent"
private def earlyFatherId := "bgb.1747.3.1.1.father-may-consent-before-birth"
private def waiverId := "bgb.1747.3.1.2.father-may-waive-custody-application"
private def waiverFormId := "bgb.1747.3.1.2.partial-reference-to-section-1750"
private def pendingCustodyId := "bgb.1747.3.1.3.wait-for-custody-application"
private def unavailableParentId := "bgb.1747.4.1.parent-consent-dispensable"
private def confidentialBirthId := "bgb.1747.4.2.confidential-birth-and-data"
private def parentReplaceRequiredId := "bgb.1748.1.1.replacement-for-gross-breach-or-indifference"
private def severeNonpersistentId := "bgb.1748.1.2.severe-nonpersistent-breach"
private def noticeAndCounselId := "bgb.1748.2.1.youth-office-notice-and-counseling"
private def noticePeriodId := "bgb.1748.2.1.three-months-after-notice"
private def noticeMissingAddressId := "bgb.1748.2.2.notice-exception-and-first-action"
private def fiveMonthFloorId := "bgb.1748.2.3.not-before-five-months-after-birth"
private def severeConditionId := "bgb.1748.3.1.permanent-inability-and-serious-developmental-risk"
private def fatherReplaceId := "bgb.1748.4.1.replace-fathers-consent-in-sole-maternal-custody"
private def spouseConsentId := "bgb.1749.1.1.spouse-consent-required"
private def spouseReplacementId := "bgb.1749.1.2.replacement-on-adopters-application"
private def spouseInterestsId := "bgb.1749.1.3.protected-interests-bar-replacement"
private def spouseUnavailableId := "bgb.1749.2.1.spouse-consent-dispensable"
private def consentAddressId := "bgb.1750.1.1.consent-directed-to-family-court"
private def consentNotarialId := "bgb.1750.1.2.notarial-recording"
private def consentReceiptId := "bgb.1750.1.3.effective-at-receipt"
private def unconditionalConsentId := "bgb.1750.2.1.no-condition-or-time-clause"
private def irrevocableConsentId := "bgb.1750.2.2.irrevocability-and-child-exception"
private def noProxyConsentId := "bgb.1750.3.1.no-representative"
private def limitedCapacityConsentId := "bgb.1750.3.2.limited-capacity-without-approval"
private def childModeReservedId := "bgb.1750.3.3.separate-child-consent-mode"
private def refusalOrWithdrawalId := "bgb.1750.4.1.loss-on-withdrawal-or-denial"
private def threeYearsId := "bgb.1750.4.2.parent-consent-three-year-boundary"
private def custodySuspendedId := "bgb.1751.1.1.custody-suspends-on-consent"
private def contactBarId := "bgb.1751.1.1.no-personal-contact-exercise"
private def officeGuardianId := "bgb.1751.1.2.youth-office-guardianship-and-exceptions"
private def existingCustodianId := "bgb.1751.1.3.existing-custodianship-retained"
private def adoptionFosterCareId := "bgb.1751.1.4.referenced-adoption-care-powers"
private def nonSuspendedSpouseId := "bgb.1751.2.1.exemption-of-parent-in-stepchild-adoption"
private def restoreCustodyId := "bgb.1751.3.1.restore-custody-after-lapse-by-decision"
private def adopterMaintenanceId := "bgb.1751.4.1.adopter-has-maintenance-priority"
private def spousesMaintenanceId := "bgb.1751.4.2.spouses-have-maintenance-priority-for-stepchild"
private def courtPronouncesId := "bgb.1752.1.1.adoption-on-application-by-court"
private def personalAdoptionApplicationId := "bgb.1752.2.1.personal-unconditional-adoption-application"
private def notarialApplicationId := "bgb.1752.2.2.notarial-application"
private def noAdoptionAfterChildDeathId := "bgb.1753.1.1.no-pronouncement-after-child-death"
private def posthumousConditionsId := "bgb.1753.2.1.posthumous-filing-or-notary-instruction"
private def comparableEffectId := "bgb.1753.3.1.effect-as-before-adopters-death"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

private def sequence (first second : Event) (source label : String) (sameTimeAllowed : Bool := true) : Guard :=
  match first.time, second.time with
  | some a, some b => .check label (if sameTimeAllowed then a ≤ b else a < b)
  | _, _ => fact source label .unknown

private def temporalConsistency (first second : Event) (source label : String) : Guard :=
  match first.time, second.time with
  | some a, some b =>
    if a ≤ b then .top else fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
  | _, _ => fact source label .unknown

structure LegalBoundary where
  startsFrom : Option Tick := none
  firstAtOrAfterEnd : Option Tick := none
  periodLegallyDetermined : Evidence := .unknown
  deriving Repr

def boundaryBelongsTo (b : LegalBoundary) (start : Event) (source label : String) : Guard :=
  .all [fact source label (if b.periodLegallyDetermined == .no then .unknown else b.periodLegallyDetermined),
    match start.time, b.startsFrom, b.firstAtOrAfterEnd with
    | some expected, some anchored, some endAt =>
      if expected == anchored && expected < endAt then .top
      else fact source (label ++ " · Fristbeginn und Grenze sind diesem rechtlichen Ereignis nicht widerspruchsfrei zugeordnet") .disputed
    | _, _, _ => fact source (label ++ " · Fristbeginn und Grenze sind bestimmt") .unknown]

def boundaryReached (b : LegalBoundary) (start : Event) (source label : String) (t : Tick) : Guard :=
  .all [boundaryBelongsTo b start source label,
    match start.time, b.firstAtOrAfterEnd with
    | some begins, _ => if t ≤ begins then .check "Eine positive Frist ist bei oder vor ihrem Beginn nicht abgelaufen" false
      else match b.firstAtOrAfterEnd with
        | some endAt => .check s!"Die rechtlich bestimmte Fristgrenze t={endAt} ist erreicht" (endAt ≤ t)
        | none => fact source "Rechtlich bestimmte Fristgrenze liegt vor" .unknown
    | none, _ => fact source "Rechtlich zugeordneter Fristbeginn liegt vor" .unknown]

/-- Eigene Einwilligung eines Elternteils oder des Ehegatten. Das Alter dieser Person ist kein Typmerkmal. -/
inductive AdultConsentKind where
  | parent | spouse
  deriving BEq, DecidableEq, Repr

structure AdultConsentRecord where
  consent : FormalConsent := {}
  attemptedRevocation : RelatedAct := {}
  withdrawalOrDenialOfThisAdoption : RelatedAct := {}
  threeYearBoundary : LegalBoundary := {}
  thisAdoptionBecameEffective : RelatedAct := {}
  deriving Repr

def adultConsentInitiallyEffective (d : AdultConsentRecord) (t : Tick) : Guard :=
  .all [AdoptionEligibilityAndChildConsent.formalChildConsent d.consent .person consentReceiptId t,
    KinshipAndParentage.capacityIs limitedCapacityConsentId
      "Einwilligender ist bei der eigenen Erklärung nicht geschäftsunfähig" d.consent.declaration.capacity [.capable, .limited]]

def adoptionBeforeThreeYearBoundary (d : AdultConsentRecord) (t : Tick) : Guard :=
  .all [d.thisAdoptionBecameEffective.by threeYearsId "Die konkrete Annahme als Kind ist wirksam geworden" t,
    temporalConsistency d.consent.receiptByFamilyCourt.occurs d.thisAdoptionBecameEffective.occurs threeYearsId
      "Wirksame Annahme folgt der für sie erteilten Einwilligung",
    match d.thisAdoptionBecameEffective.occurs.time, d.threeYearBoundary.firstAtOrAfterEnd with
    | some adoptionAt, some endAt => .check "Wirksame Annahme liegt innerhalb der drei Jahre" (adoptionAt < endAt)
    | _, _ => fact threeYearsId "Zeitpunkt wirksamer Annahme und rechtlich bestimmte Fristgrenze stehen fest" .unknown]

def parentConsentLapsesAfterThreeYears (d : AdultConsentRecord) (t : Tick) : Guard :=
  .all [adultConsentInitiallyEffective d t,
    boundaryReached d.threeYearBoundary d.consent.receiptByFamilyCourt.occurs threeYearsId
      "Gesetzliche Dreijahresfrist dieser elterlichen Einwilligung ist rechtlich bestimmt" t,
    .deny (adoptionBeforeThreeYearBoundary d t)]

def adultConsentLapsed (k : AdultConsentKind) (d : AdultConsentRecord) (t : Tick) : Guard :=
  .any [d.withdrawalOrDenialOfThisAdoption.by refusalOrWithdrawalId "Dieser Annahmeantrag wurde zurückgenommen oder die Annahme wurde versagt" t,
    match k with
    | .parent => parentConsentLapsesAfterThreeYears d t
    | .spouse => .bottom]

def adultConsentInForce (k : AdultConsentKind) (d : AdultConsentRecord) (t : Tick) : Guard :=
  .all [adultConsentInitiallyEffective d t, .deny (adultConsentLapsed k d t)]

def attemptedAdultRevocationLeavesConsentInForce (k : AdultConsentKind) (d : AdultConsentRecord) (t : Tick) : Guard :=
  .all [d.attemptedRevocation.by irrevocableConsentId "Widerrufsversuch zur konkret geprüften eigenen Einwilligung liegt vor" t,
    adultConsentInForce k d t]

structure FatherForAdoptionFacts where
  sameApplicantParentAndChild : Evidence := .unknown
  thisMansLegalPaternity : ParentageOrigin := .unknown
  anotherManIsTheFatherUnder1592 : Evidence := .unknown
  conditionOf1600dTwoFirstSentenceMadePlausible : Evidence := .unknown
  deriving Repr

def fatherByExistingParentage (f : FatherForAdoptionFacts) : Guard :=
  .all [fact parentRequiredId "Dieser Mann ist der konkreten Elternposition und dem Kind zugeordnet" f.sameApplicantParentAndChild,
    fact parentRequiredId "Rechtliche Vaterschaft dieses Mannes ist festgestellt" (match f.thisMansLegalPaternity with
      | .marriage | .formerMarriageDeath | .acknowledgment | .judicial => .yes
      | .none => .no | .unknown => .unknown | .disputed => .disputed)]

def fatherTreatedAsSuchForAdoption (f : FatherForAdoptionFacts) : Guard :=
  .all [fact assumedFatherId "Die Regelung betrifft den konkret bezeichneten möglichen Vater und dieses Kind" f.sameApplicantParentAndChild,
    absent assumedFatherId "Ein anderer Mann gilt nach dem in § 1747 bezeichneten Statusrecht als Vater"
      f.anotherManIsTheFatherUnder1592,
    fact assumedFatherId "Voraussetzung nach § 1600d Absatz 2 Satz 1 ist rechtlich glaubhaft gemacht"
      f.conditionOf1600dTwoFirstSentenceMadePlausible]

def fatherForParentConsent (f : FatherForAdoptionFacts) : Guard :=
  .any [fatherByExistingParentage f, fatherTreatedAsSuchForAdoption f]

inductive ParentRole where
  | mother | father | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ParentPosition where
  id : String
  role : ParentRole := .unknown
  childAndParentAreMatched : Evidence := .unknown
  legallyTheMother : Evidence := .unknown
  father : FatherForAdoptionFacts := {}
  deriving Repr

def recognizedParent (p : ParentPosition) : Guard :=
  .all [.check "Der konkret geprüfte Elternteil ist bezeichnet" !p.id.isEmpty,
    fact parentRequiredId "Elternposition und Kind sind dieser Annahme zugeordnet" p.childAndParentAreMatched,
    match p.role with
    | .mother => fact parentRequiredId "Rechtliche Mutter des Kindes ist festgestellt" p.legallyTheMother
    | .father => fatherForParentConsent p.father
    | .other => .bottom
    | .unknown => fact parentRequiredId "Rechtliche Elternposition ist noch festzustellen" .unknown
    | .disputed => fact parentRequiredId "Die Elternposition ist widersprüchlich eingegeben" .disputed]

private def roleIs (p : ParentPosition) (expected : ParentRole) (source label : String) : Guard :=
  fact source label (match p.role with
    | .unknown => .unknown | .disputed => .disputed | role => if role == expected then .yes else .no)

structure FatherSpecialSituation where
  parentsNotMarriedToEachOther : Evidence := .unknown
  parentsHaveSharedCustody : Evidence := .unknown
  independentFatherPositionFor1747Three : Evidence := .unknown
  deriving Repr

def specialFatherContext (p : ParentPosition) (c : FatherSpecialSituation) : Guard :=
  .all [.check "Der Vater für den bezeichneten Sonderfall ist identifiziert" !p.id.isEmpty,
    fact earlyFatherId "Väterliche Position ist dem Kind und dieser Annahme zugeordnet" p.childAndParentAreMatched,
    roleIs p .father earlyFatherId "Antrag oder Erklärung betrifft den Vater im Sinne von § 1747",
    .any [fatherByExistingParentage p.father,
      fact earlyFatherId "Vaterstellung für diesen Sonderfall des Absatzes 3 ist eigenständig festgestellt"
        c.independentFatherPositionFor1747Three],
    fact earlyFatherId "Eltern sind nicht miteinander verheiratet" c.parentsNotMarriedToEachOther,
    absent earlyFatherId "Eltern haben die elterliche Sorge gemeinsam" c.parentsHaveSharedCustody]

structure ParentConsentFacts where
  parent : ParentPosition
  statusOfParents : FatherSpecialSituation := {}
  declaration : AdultConsentRecord := {}
  childAlreadyBornAtDeclaration : Evidence := .unknown
  legallyCompletedWeeksAtDeclaration : Option Nat := none
  earlyAfterBirthFatherConsentLegallyAdmitted : Evidence := .unknown
  adoptiveApplicantsAlreadyFixedAtDeclaration : Evidence := .unknown
  parentPersonallyKnewApplicants : Evidence := .unknown
  permanentlyUnableToDeclare : Evidence := .unknown
  whereaboutsPermanentlyUnknown : Evidence := .unknown
  birthWithConfidentialityUnderSchKG : RelatedAct := {}
  neededBirthDataProvidedToFamilyCourt : RelatedAct := {}
  deriving Repr

def childAtLeastEightWeeksAtParentDeclaration (f : ParentConsentFacts) : Guard :=
  .all [fact eightWeeksId "Kind war bei Abgabe der Einwilligung bereits geboren" f.childAlreadyBornAtDeclaration,
    match f.legallyCompletedWeeksAtDeclaration with
    | some weeks => .check s!"Bei Abgabe sind rechtlich {weeks} Lebenswochen vollendet" (8 ≤ weeks)
    | none => fact eightWeeksId "Das für die Erklärung maßgebliche Alter in vollendeten Wochen ist rechtlich bestimmt" .unknown]

def fatherConsentPermittedBeforeBirth (f : ParentConsentFacts) : Guard :=
  .all [specialFatherContext f.parent f.statusOfParents,
    absent earlyFatherId "Kind war bereits bei Abgabe der väterlichen Einwilligung geboren" f.childAlreadyBornAtDeclaration]

def parentalConsentInitiallyQualifies (f : ParentConsentFacts) (t : Tick) : Guard :=
  .all [.any [recognizedParent f.parent, specialFatherContext f.parent f.statusOfParents],
    .any [childAtLeastEightWeeksAtParentDeclaration f, fatherConsentPermittedBeforeBirth f,
      .all [specialFatherContext f.parent f.statusOfParents,
        fact earlyFatherId "Kind war bei Abgabe bereits geboren" f.childAlreadyBornAtDeclaration,
        fact earlyFatherId "Die rechtliche Vorverlegung greift nach gesonderter Prüfung auch für diesen Zeitpunkt nach Geburt"
          f.earlyAfterBirthFatherConsentLegallyAdmitted]],
    fact applicantIdentityNotNeededId "Annehmende waren bei dieser Erklärung bereits bestimmt" f.adoptiveApplicantsAlreadyFixedAtDeclaration,
    adultConsentInitiallyEffective f.declaration t]

def parentalConsentStillQualifies (f : ParentConsentFacts) (t : Tick) : Guard :=
  .all [parentalConsentInitiallyQualifies f t, .deny (adultConsentLapsed .parent f.declaration t)]

def confidentialBirthMakesWhereaboutsUnknown (f : ParentConsentFacts) (t : Tick) : Guard :=
  .all [recognizedParent f.parent,
    roleIs f.parent .mother confidentialBirthId "Prüfung betrifft die Mutter des vertraulich geborenen Kindes",
    f.birthWithConfidentialityUnderSchKG.by confidentialBirthId "Vertrauliche Geburt im Sinne von § 25 Absatz 1 SchKG liegt vor" t,
    .deny (f.neededBirthDataProvidedToFamilyCourt.by confidentialBirthId
      "Mutter hat gegenüber dem Familiengericht die für den Geburtseintrag erforderlichen Angaben gemacht" t)]

def parentalConsentDispensable (f : ParentConsentFacts) (t : Tick) : Guard :=
  .all [recognizedParent f.parent,
    .any [fact unavailableParentId "Elternteil ist dauernd außerstande, die Erklärung abzugeben" f.permanentlyUnableToDeclare,
      fact unavailableParentId "Aufenthalt des Elternteils ist dauernd unbekannt" f.whereaboutsPermanentlyUnknown,
      confidentialBirthMakesWhereaboutsUnknown f t]]

structure FatherWaiver where
  declaration : Declaration := {}
  publiclyRecorded : Evidence := .unknown
  receiptByFamilyCourt : RelatedAct := {}
  waivesApplicationUnder1626aTwo : Evidence := .unknown
  waivesApplicationUnder1671Two : Evidence := .unknown
  threeYearBoundary : LegalBoundary := {}
  effectiveAdoption : RelatedAct := {}
  deriving Repr

def fatherWaiverInitiallyEffective (p : ParentPosition) (s : FatherSpecialSituation) (f : FatherWaiver) (t : Tick) : Guard :=
  .all [specialFatherContext p s,
    f.declaration.made.byCutoff waiverId "Verzichtserklärung wurde abgegeben" t,
    KinshipAndParentage.actorIs waiverFormId "Der Vater erklärt den Verzicht persönlich" f.declaration.actor .person,
    KinshipAndParentage.capacityIs waiverFormId "Vater ist bei eigener Erklärung nicht geschäftsunfähig"
      f.declaration.capacity [.capable, .limited],
    fact waiverId "Verzichtserklärung ist öffentlich beurkundet" f.publiclyRecorded,
    KinshipAndParentage.unconditional f.declaration waiverFormId,
    fact waiverId "Verzicht erstreckt sich auf den Antrag nach § 1626a Absatz 2" f.waivesApplicationUnder1626aTwo,
    fact waiverId "Verzicht erstreckt sich auf den Antrag nach § 1671 Absatz 2" f.waivesApplicationUnder1671Two,
    f.receiptByFamilyCourt.by waiverFormId "Verzichtserklärung ging dem Familiengericht rechtlich wirksam zu" t,
    temporalConsistency f.declaration.made f.receiptByFamilyCourt.occurs waiverFormId "Abgabe der Verzichtserklärung geht ihrem Zugang voraus"]

def fatherWaiverStillEffective (p : ParentPosition) (s : FatherSpecialSituation) (f : FatherWaiver) (t : Tick) : Guard :=
  let withinPeriod := Guard.all [f.effectiveAdoption.by waiverFormId "Wirksame Annahme als Kind ist festgestellt" t,
    temporalConsistency f.receiptByFamilyCourt.occurs f.effectiveAdoption.occurs waiverFormId
      "Wirksame Annahme folgt dem Zugang des für diesen Fall erklärten Verzichts",
    match f.effectiveAdoption.occurs.time, f.threeYearBoundary.firstAtOrAfterEnd with
    | some adoptionAt, some endAt => .check "Wirksame Annahme liegt vor der rechtlich bestimmten Grenze" (adoptionAt < endAt)
    | _, _ => fact waiverFormId "Wirksame Annahme und Ende der entsprechenden Frist können zeitlich verglichen werden" .unknown]
  .all [fatherWaiverInitiallyEffective p s f t,
    .deny (.all [boundaryReached f.threeYearBoundary f.receiptByFamilyCourt.occurs waiverFormId
      "Die entsprechend anwendbare Dreijahresfrist beginnt mit dem rechtlichen Zugang des Verzichts" t,
      .deny withinPeriod])]

inductive FatherCareRequestKind where
  | common1626aTwo | sole1671Two | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure FatherCareApplication where
  kind : FatherCareRequestKind := .unknown
  madeByThatFather : RelatedAct := {}
  judicialDecision : RelatedAct := {}
  deriving Repr

def fatherCustodyDecisionStillPending (p : ParentPosition) (s : FatherSpecialSituation)
    (f : FatherCareApplication) (t : Tick) : Guard :=
  .all [specialFatherContext p s,
    fact pendingCustodyId "Beantragt ist Sorgeübertragung nach § 1626a Absatz 2 oder § 1671 Absatz 2" (match f.kind with
      | .common1626aTwo | .sole1671Two => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    f.madeByThatFather.by pendingCustodyId "Der konkret zugeordnete Sorgeantrag des Vaters liegt vor" t,
    .deny (.all [f.judicialDecision.by pendingCustodyId "Über den konkret zugeordneten Sorgeantrag ist gerichtlich entschieden" t,
      temporalConsistency f.madeByThatFather.occurs f.judicialDecision.occurs pendingCustodyId "Die Entscheidung folgt auf den Sorgeantrag"])]

structure IndifferenceProcedure where
  childBirth : RelatedAct := {}
  youthOfficeInstructedParent : RelatedAct := {}
  instructedAboutReplacementAndTime : Evidence := .unknown
  counselingGivenInStatutoryScope : Evidence := .unknown
  counselingLawfullyDispensable : Evidence := .unknown
  normalThreeMonthBoundary : LegalBoundary := {}
  changedAddressWithoutLeavingNewAddress : Evidence := .unknown
  reasonableSearchUnsuccessfulForThreeMonths : Evidence := .unknown
  firstYouthOfficeActionOnNoticeAdviceOrSearch : RelatedAct := {}
  alternateThreeMonthBoundary : LegalBoundary := {}
  fiveMonthBoundaryAfterBirth : LegalBoundary := {}
  deriving Repr

def regularNoticeAndCounseling (f : IndifferenceProcedure) (t : Tick) : Guard :=
  .all [f.youthOfficeInstructedParent.by noticeAndCounselId "Jugendamt hat diesen Elternteil über die Möglichkeit der Ersetzung belehrt" t,
    fact noticeAndCounselId "Belehrung enthält den erforderlichen Hinweis auf die maßgebliche Frist" f.instructedAboutReplacementAndTime,
    .any [fact noticeAndCounselId "Beratung nach Maßgabe von § 51 Absatz 2 SGB VIII wurde erteilt" f.counselingGivenInStatutoryScope,
      fact noticeAndCounselId "Die Beratung durfte nach Maßgabe von § 51 Absatz 2 SGB VIII unterbleiben" f.counselingLawfullyDispensable]]

def firstYouthOfficeActionInsteadOfNotice (f : IndifferenceProcedure) (t : Tick) : Guard :=
  .all [fact noticeMissingAddressId "Elternteil wechselte seinen Aufenthalt ohne Hinterlassen der neuen Anschrift"
      f.changedAddressWithoutLeavingNewAddress,
    fact noticeMissingAddressId "Aufenthaltsort blieb trotz angemessener Nachforschungen für den rechtlich bestimmten Dreimonatszeitraum unbekannt"
      f.reasonableSearchUnsuccessfulForThreeMonths,
    f.firstYouthOfficeActionOnNoticeAdviceOrSearch.by noticeMissingAddressId
      "Erste einschlägige Handlung des Jugendamts zur Belehrung und Beratung oder zur Aufenthaltsermittlung ist erfolgt" t]

def indifferenceProcedureMature (f : IndifferenceProcedure) (t : Tick) : Guard :=
  .all [.any [.all [regularNoticeAndCounseling f t,
        boundaryReached f.normalThreeMonthBoundary f.youthOfficeInstructedParent.occurs noticePeriodId
          "Mindestens drei Monate seit Belehrung sind rechtlich festgestellt" t],
      .all [firstYouthOfficeActionInsteadOfNotice f t,
        boundaryReached f.alternateThreeMonthBoundary f.firstYouthOfficeActionOnNoticeAdviceOrSearch.occurs noticeMissingAddressId
          "Dreimonatsfrist seit der ersten gesetzlich bezeichneten Handlung liegt vor" t]],
    f.childBirth.by fiveMonthFloorId "Geburt des Kindes ist rechtlich festgestellt" t,
    boundaryReached f.fiveMonthBoundaryAfterBirth f.childBirth.occurs fiveMonthFloorId
      "Mindestens fünf Monate nach Geburt sind rechtlich verstrichen" t]

inductive SevereParentCondition where
  | particularlySevereMentalIllness | particularlySevereIntellectualDisability | particularlySeverePsychosocialDisability
  | anotherCondition | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ParentalReplacementFacts where
  parent : ParentPosition
  requiredConsentAtIssue : Evidence := .unknown
  childApplication : RelatedAct := {}
  parentalDutyViolationPersistentAndGross : Evidence := .unknown
  behaviorShowsIndifference : Evidence := .unknown
  nonAdoptionCausesDisproportionateHarm : Evidence := .unknown
  dutyBreachPersistent : Evidence := .unknown
  particularlySevereDutyBreach : Evidence := .unknown
  childProbablyPermanentlyCannotBeEntrusted : Evidence := .unknown
  procedure : IndifferenceProcedure := {}
  condition : SevereParentCondition := .unknown
  conditionPermanentlyPreventsCareAndEducation : Evidence := .unknown
  childCouldNotGrowUpInFamilyWithoutAdoption : Evidence := .unknown
  resultingSevereDevelopmentalDanger : Evidence := .unknown
  preciselyMaternalSoleCustody1626aThree : Evidence := .unknown
  deriving Repr

private def parentReplacementContext (f : ParentalReplacementFacts) (source : String) : Guard :=
  .all [recognizedParent f.parent,
    fact source "Die notwendige eigene Einwilligung gerade dieses Elternteils ist Gegenstand des Ersetzungsverfahrens" f.requiredConsentAtIssue]

def courtMustReplaceForGrossBreachOrIndifference (f : ParentalReplacementFacts) (t : Tick) : Guard :=
  let gross := fact parentReplaceRequiredId "Dieser Elternteil hat seine Pflichten gegenüber dem Kind anhaltend gröblich verletzt"
    f.parentalDutyViolationPersistentAndGross
  .all [parentReplacementContext f parentReplaceRequiredId,
    f.childApplication.by parentReplaceRequiredId "Wirksamer Antrag des Kindes auf Ersetzung liegt vor" t,
    fact parentReplaceRequiredId "Ausbleiben gerade dieser Annahme verursacht dem Kind unverhältnismäßigen Nachteil"
      f.nonAdoptionCausesDisproportionateHarm,
    .any [gross, .all [fact parentReplaceRequiredId "Der Elternteil hat durch sein Verhalten Gleichgültigkeit gezeigt" f.behaviorShowsIndifference,
      indifferenceProcedureMature f.procedure t]]]

def courtMayReplaceForExceptionalBreach (f : ParentalReplacementFacts) (t : Tick) : Guard :=
  .all [parentReplacementContext f severeNonpersistentId,
    f.childApplication.by severeNonpersistentId "Antrag des Kindes für diesen Ersetzungsfall liegt vor" t,
    absent severeNonpersistentId "Pflichtverletzung hält an" f.dutyBreachPersistent,
    fact severeNonpersistentId "Bezeichnete Pflichtverletzung wiegt besonders schwer" f.particularlySevereDutyBreach,
    fact severeNonpersistentId "Kind kann voraussichtlich dauernd nicht mehr der Obhut dieses Elternteils anvertraut werden"
      f.childProbablyPermanentlyCannotBeEntrusted]

def courtMayReplaceForPermanentInability (f : ParentalReplacementFacts) : Guard :=
  .all [parentReplacementContext f severeConditionId,
    fact severeConditionId "Eine gesetzlich bezeichnete besonders schwere Erkrankung oder Behinderung ist rechtlich eingeordnet"
      (match f.condition with
        | .particularlySevereMentalIllness | .particularlySevereIntellectualDisability | .particularlySeverePsychosocialDisability => .yes
        | .anotherCondition => .no | .unknown => .unknown | .disputed => .disputed),
    fact severeConditionId "Gerade deswegen fehlt dem Elternteil dauerhaft die Fähigkeit zur Pflege und Erziehung"
      f.conditionPermanentlyPreventsCareAndEducation,
    fact severeConditionId "Bei Unterbleiben der Annahme könnte das Kind nicht in einer Familie aufwachsen"
      f.childCouldNotGrowUpInFamilyWithoutAdoption,
    fact severeConditionId "Dadurch wäre die Entwicklung des Kindes nach rechtlich festgestellter Prognose schwer gefährdet"
      f.resultingSevereDevelopmentalDanger]

def courtMustReplaceFathersConsent (f : ParentalReplacementFacts) : Guard :=
  .all [parentReplacementContext f fatherReplaceId,
    roleIs f.parent .father fatherReplaceId "Betroffen ist der Vater im Sinne von § 1747 Absatz 1 auch für § 1748 Absatz 4",
    fact fatherReplaceId "Die elterliche Sorge der Mutter folgt genau aus § 1626a Absatz 3"
      f.preciselyMaternalSoleCustody1626aThree,
    fact fatherReplaceId "Unterbleiben der Annahme würde dem Kind unverhältnismäßigen Nachteil verursachen"
      f.nonAdoptionCausesDisproportionateHarm]

inductive ReplacementEffectMode where
  | uponFinality | immediatelyOrdered | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ReplacementDecision where
  issuance : RelatedAct := {}
  announcementToApplicant : RelatedAct := {}
  mode : ReplacementEffectMode := .unknown
  finality : RelatedAct := {}
  immediateEffectOrdered : RelatedAct := {}
  dangerInDelayLegallyAssessed : Evidence := .unknown
  deriving Repr

def operativeReplacement (d : ReplacementDecision) (source : String) (t : Tick) : Guard :=
  .all [d.issuance.by source "Das Familiengericht hat den konkreten Ersetzungsbeschluss erlassen" t,
    match d.mode with
    | .uponFinality => .all [d.finality.by source "Rechtskraft des Ersetzungsbeschlusses ist eingetreten" t,
        temporalConsistency d.issuance.occurs d.finality.occurs source "Rechtskraft folgt dem Erlass"]
    | .immediatelyOrdered => .all [d.immediateEffectOrdered.by source "Familiengericht hat die sofortige Wirksamkeit angeordnet" t,
        fact source "Gefahr im Verzug für diese Anordnung ist rechtlich festgestellt" d.dangerInDelayLegallyAssessed,
        temporalConsistency d.issuance.occurs d.immediateEffectOrdered.occurs source "Anordnung der sofortigen Wirksamkeit liegt nicht vor Erlass des Ersetzungsbeschlusses",
        d.announcementToApplicant.by source "Der Beschluss mit sofortiger Wirksamkeit wurde dem Antragsteller wirksam bekanntgegeben" t,
        temporalConsistency d.immediateEffectOrdered.occurs d.announcementToApplicant.occurs source "Bekanntgabe betrifft die Anordnung der sofortigen Wirksamkeit"]
    | .unknown => fact source "Das Wirksamkeitsregime des Ersetzungsbeschlusses ist offen" .unknown
    | .disputed => fact source "Das Wirksamkeitsregime des Ersetzungsbeschlusses ist widersprüchlich eingegeben" .disputed]

private def replacementAtTime (d : ReplacementDecision) : Option Tick :=
  match d.mode with
  | .uponFinality => d.finality.occurs.time
  | .immediatelyOrdered => d.announcementToApplicant.occurs.time
  | _ => none

structure SpouseConsentFacts where
  legallySingleAdopterInMarriage : Evidence := .unknown
  thisIsTheOtherSpouse : Evidence := .unknown
  permanentlyUnableToDeclare : Evidence := .unknown
  whereaboutsPermanentlyUnknown : Evidence := .unknown
  consent : AdultConsentRecord := {}
  applicationByAdopter : RelatedAct := {}
  legitimateInterestsOpposeAdoption : Evidence := .unknown
  replacement : ReplacementDecision := {}
  deriving Repr

def spouseConsentContext (f : SpouseConsentFacts) : Guard :=
  .all [fact spouseConsentId "Annahme wird von einem einzigen Ehegatten begehrt" f.legallySingleAdopterInMarriage,
    fact spouseConsentId "Betroffen ist der andere Ehegatte genau dieses Annehmenden" f.thisIsTheOtherSpouse]

def spouseConsentDispensable (f : SpouseConsentFacts) : Guard :=
  .all [spouseConsentContext f,
    .any [fact spouseUnavailableId "Der Ehegatte ist zur Abgabe dieser Erklärung dauernd außerstande" f.permanentlyUnableToDeclare,
      fact spouseUnavailableId "Der Aufenthalt dieses Ehegatten ist dauernd unbekannt" f.whereaboutsPermanentlyUnknown]]

def spouseConsentStillRequired (f : SpouseConsentFacts) : Guard :=
  .all [spouseConsentContext f, .deny (spouseConsentDispensable f)]

def spouseReplacementBarredByInterests (f : SpouseConsentFacts) : Guard :=
  .all [spouseConsentStillRequired f,
    fact spouseInterestsId "Berechtigte Interessen des anderen Ehegatten und der Familie stehen der Annahme entgegen"
      f.legitimateInterestsOpposeAdoption]

def courtMayReplaceSpouseConsent (f : SpouseConsentFacts) (t : Tick) : Guard :=
  .all [spouseConsentStillRequired f,
    f.applicationByAdopter.by spouseReplacementId "Wirksamer Antrag des Annehmenden auf Ersetzung des Ehegattenwillens liegt vor" t,
    .deny (spouseReplacementBarredByInterests f)]

def operativeSpouseReplacement (f : SpouseConsentFacts) (t : Tick) : Guard :=
  .all [operativeReplacement f.replacement spouseReplacementId t,
    .deny (f.consent.withdrawalOrDenialOfThisAdoption.by spouseReplacementId
      "Der Antrag auf diese Annahme wurde zurückgenommen oder die Annahme wurde versagt" t)]

def spouseConsentRequirementsMet (f : SpouseConsentFacts) (t : Tick) : Guard :=
  .all [spouseConsentContext f, .any [spouseConsentDispensable f,
    adultConsentInForce .spouse f.consent t, operativeSpouseReplacement f t]]

structure ParentalConsentResolution where
  facts : ParentConsentFacts
  replacement : ReplacementDecision := {}
  replacementStillInForce : Evidence := .unknown
  deriving Repr

def operativeParentReplacement (p : ParentalConsentResolution) (t : Tick) : Guard :=
  .all [operativeReplacement p.replacement parentReplaceRequiredId t,
    .deny (p.facts.declaration.withdrawalOrDenialOfThisAdoption.by parentReplaceRequiredId
      "Der Antrag auf diese Annahme wurde zurückgenommen oder die Annahme wurde versagt" t),
    fact parentReplaceRequiredId "Die gerade diesem Elternteil zugeordnete Ersetzung entfaltet im Bewertungszeitpunkt weiter Wirkung"
      p.replacementStillInForce]

def operativeParentalConsent (p : ParentalConsentResolution) (t : Tick) : Guard :=
  .all [recognizedParent p.facts.parent,
    .any [parentalConsentStillQualifies p.facts t, operativeParentReplacement p t]]

def operativeParentalConsentAt (p : ParentalConsentResolution) (t : Tick) : Option Tick :=
  if !(operativeParentalConsent p t).established true then none
  else
    let declared := if (parentalConsentStillQualifies p.facts t).established true
      then p.facts.declaration.consent.receiptByFamilyCourt.occurs.time else none
    let decided := if (operativeParentReplacement p t).established true
      then replacementAtTime p.replacement else none
    match declared, decided with
    | none, any | any, none => any
    | some a, some b => some (min a b)

def parentConsentRequirementSatisfied (p : ParentalConsentResolution) (t : Tick) : Guard :=
  .all [recognizedParent p.facts.parent, .any [operativeParentalConsent p t, parentalConsentDispensable p.facts t]]

structure ParentConsentRequirements where
  complete : Evidence := .unknown
  positions : List ParentalConsentResolution := []
  deriving Repr

def allParentConsentRequirementsSatisfied (r : ParentConsentRequirements) (t : Tick) : Guard :=
  .all [fact parentRequiredId "Alle für die konkrete Annahme erforderlichen Elternpositionen und Ausnahmen sind bestimmt" r.complete,
    .check "Bezeichnete Elternpositionen sind personenspezifisch und eindeutig zugeordnet"
      (decide (r.positions.map fun p => p.facts.parent.id).Nodup),
    .all (r.positions.map fun p => parentConsentRequirementSatisfied p t)]

structure CustodyTransitionFacts where
  parentalConsent : ParentalConsentResolution
  previouslyHeldCustodyInThisScope : Evidence := .unknown
  previouslyHadPersonalContactPower : Evidence := .unknown
  consentingParentIsSpouseWhoseChildIsBeingAdopted : Evidence := .unknown
  otherParentExercisesCustodyAlone : Evidence := .unknown
  existingGuardian : RelatedAct := {}
  existingCustodian : RelatedAct := {}
  custodyPreviouslySuspendedByThisConsent : Evidence := .unknown
  courtReturnWouldBeContraryToWelfare : Evidence := .unknown
  courtRestoredCustody : RelatedAct := {}
  deriving Repr

def consentTriggersCustodyTransition (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [operativeParentalConsent f.parentalConsent t,
    .deny (f.parentalConsent.facts.declaration.thisAdoptionBecameEffective.by custodySuspendedId
      "Die wirksame Annahme hat den hier geprüften Sorgeübergang abgelöst" t),
    absent nonSuspendedSpouseId "Annehmender Ehegatte nimmt das Kind gerade dieses bereits elternberechtigten Ehegatten an"
      f.consentingParentIsSpouseWhoseChildIsBeingAdopted]

def parentalCustodySuspendedByConsent (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [consentTriggersCustodyTransition f t,
    fact custodySuspendedId "Dieser einwilligende Elternteil ist Inhaber der betreffenden elterlichen Sorge"
      f.previouslyHeldCustodyInThisScope]

def personalContactBarAfterConsent (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [consentTriggersCustodyTransition f t,
    fact contactBarId "Einwilligender hatte die konkret geprüfte gesetzliche Umgangsbefugnis"
      f.previouslyHadPersonalContactPower]

def youthOfficeBecomesGuardian (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [consentTriggersCustodyTransition f t,
    absent officeGuardianId "Anderer Elternteil übte die elterliche Sorge beim Wirksamwerden der Einwilligung allein aus" f.otherParentExercisesCustodyAlone,
    match operativeParentalConsentAt f.parentalConsent t with
    | some start => .deny (f.existingGuardian.by officeGuardianId "Ein Vormund war beim Wirksamwerden der Einwilligung bereits bestellt" start)
    | none => fact officeGuardianId "Zeitpunkt des durch die Einwilligung ausgelösten Sorgeübergangs ist festgestellt" .unknown]

def existingCustodianshipUnaffectedByConsent (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [consentTriggersCustodyTransition f t,
    match operativeParentalConsentAt f.parentalConsent t with
    | some start => f.existingCustodian.by existingCustodianId "Eine wirksame Pflegschaft bestand beim Übergang für den konkret bezeichneten Bereich" start
    | none => fact existingCustodianId "Zeitpunkt des durch die Einwilligung ausgelösten Sorgeübergangs ist festgestellt" .unknown]

def dutyToRestoreCareAfterConsentLapses (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [recognizedParent f.parentalConsent.facts.parent,
    fact restoreCustodyId "Die geprüfte Sorge ruhte bisher aufgrund dieser elterlichen Einwilligung"
      f.custodyPreviouslySuspendedByThisConsent,
    .any [adultConsentLapsed .parent f.parentalConsent.facts.declaration t,
      .all [operativeReplacement f.parentalConsent.replacement restoreCustodyId t,
        absent restoreCustodyId "Die gerichtliche Ersetzung entfaltet weiter Wirkung" f.parentalConsent.replacementStillInForce]],
    absent restoreCustodyId "Rückübertragung im bezeichneten Umfang widerspricht dem Kindeswohl"
      f.courtReturnWouldBeContraryToWelfare]

def custodyRestoredByCourt (f : CustodyTransitionFacts) (t : Tick) : Guard :=
  .all [recognizedParent f.parentalConsent.facts.parent,
    f.courtRestoredCustody.by restoreCustodyId "Gerichtliche Übertragung auf diesen Elternteil ist wirksam geworden" t]

structure AdoptionCareFacts where
  careForThisChildByThisAdopter : RelatedAct := {}
  carePeriodEnded : RelatedAct := {}
  differentDirectionByCustodyHolder : RelatedAct := {}
  limitation : CustodyContactAndCare.CarePowerLimitation := {}
  matter : CustodyContactAndCare.MatterFacts := {}
  exactlyChildsWages : Evidence := .unknown
  legallySpecifiedBenefitForThisChild : Evidence := .unknown
  emergency : CustodyContactAndCare.NonparentEmergencyFacts := {}
  deriving Repr

def adoptionCareCurrent (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [f.careForThisChildByThisAdopter.by adoptionFosterCareId "Adoptionspflege gerade durch diesen Annehmenden besteht" t,
    .deny (f.carePeriodEnded.by adoptionFosterCareId "Diese Adoptionspflege ist beendet" t)]

def adoptionCareHasCorrespondingPowers (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [adoptionCareCurrent f t,
    .deny (f.differentDirectionByCustodyHolder.by adoptionFosterCareId "Sorgeinhaber hat für genau den Bereich wirksam etwas anderes erklärt" t),
    .deny (CustodyContactAndCare.courtPowerLimitationInForce f.limitation adoptionFosterCareId t)]

def adoptionCarerDecidesDailyMatter (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [adoptionCareHasCorrespondingPowers f t, CustodyContactAndCare.everydayMatter f.matter]

def adoptionCarerManagesWages (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [adoptionCareHasCorrespondingPowers f t,
    fact adoptionFosterCareId "Verwaltung betrifft den Arbeitsverdienst gerade dieses Kindes" f.exactlyChildsWages]

def adoptionCarerClaimsAndManagesBenefits (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [adoptionCareHasCorrespondingPowers f t,
    fact adoptionFosterCareId "Unterhalt, Versicherungs-, Versorgungs- oder sonstige Sozialleistung betrifft das Kind"
      f.legallySpecifiedBenefitForThisChild]

def adoptionCarerCanActInEmergency (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [adoptionCareHasCorrespondingPowers f t,
    CustodyContactAndCare.emergencyRequirements f.emergency adoptionFosterCareId]

def adoptionCarerOwesNotification (f : AdoptionCareFacts) (t : Tick) : Guard :=
  .all [f.emergency.actAlreadyTaken.byCutoff adoptionFosterCareId "Annehmender hat die bezeichnete Notmaßnahme vorgenommen" t,
    match f.emergency.actAlreadyTaken.time with
    | some actAt => adoptionCarerCanActInEmergency f actAt
    | none => fact adoptionFosterCareId "Zeitpunkt der tatsächlichen Notvertretungshandlung ist festgestellt" .unknown]

structure AdoptionMaintenanceFacts where
  effectiveRequiredParentalConsents : RelatedAct := {}
  childPlacedInProspectiveAdoptersCareForAdoption : RelatedAct := {}
  spouseSeeksToAdoptOtherSpousesChild : Evidence := .unknown
  childPlacedInCareOfBothSpouses : RelatedAct := {}
  transitionalPriorityHasEnded : RelatedAct := {}
  deriving Repr

def adoptiveApplicantMaintenancePriority (f : AdoptionMaintenanceFacts) (t : Tick) : Guard :=
  .all [absent adopterMaintenanceId "Annehmender Ehegatte will das Kind des anderen Ehegatten annehmen" f.spouseSeeksToAdoptOtherSpousesChild,
    f.effectiveRequiredParentalConsents.by adopterMaintenanceId "Die für den gesetzlichen Unterhaltsvorrang erforderlichen Einwilligungen sind wirksam" t,
    f.childPlacedInProspectiveAdoptersCareForAdoption.by adopterMaintenanceId "Kind wurde in die Obhut des Annehmenden mit Annahmeziel aufgenommen" t,
    .deny (f.transitionalPriorityHasEnded.by adopterMaintenanceId "Der konkrete unterhaltsrechtliche Übergangszeitraum ist beendet" t)]

def spousesMaintenancePriority (f : AdoptionMaintenanceFacts) (t : Tick) : Guard :=
  .all [fact spousesMaintenanceId "Ein Ehegatte will das Kind seines anderen Ehegatten annehmen" f.spouseSeeksToAdoptOtherSpousesChild,
    f.effectiveRequiredParentalConsents.by spousesMaintenanceId "Die für den gesetzlichen Unterhaltsvorrang erforderlichen Einwilligungen sind wirksam" t,
    f.childPlacedInCareOfBothSpouses.by spousesMaintenanceId "Kind wurde in Obhut beider Ehegatten aufgenommen" t,
    .deny (f.transitionalPriorityHasEnded.by spousesMaintenanceId "Der konkrete unterhaltsrechtliche Übergangszeitraum ist beendet" t)]

structure AdoptionApplication where
  declaration : Declaration := {}
  notariallyRecorded : Evidence := .unknown
  declarationMatchesProposedAdoption : Evidence := .unknown
  pendingApplicationAtFamilyCourt : RelatedAct := {}
  filedByAdopterPersonally : RelatedAct := {}
  notaryChargedToFile : RelatedAct := {}
  notarization : RelatedAct := {}
  counselingRequirementsIfApplicableAreMet : Evidence := .unknown
  deriving Repr

def adoptionApplicationProper (f : AdoptionApplication) (t : Tick) : Guard :=
  .all [f.declaration.made.byCutoff personalAdoptionApplicationId "Antragserklärung wurde abgegeben" t,
    fact personalAdoptionApplicationId "Konkrete Antragserklärung betrifft genau diese beantragte Annahme" f.declarationMatchesProposedAdoption,
    KinshipAndParentage.actorIs personalAdoptionApplicationId "Der Annehmende hat den Antrag selbst erklärt" f.declaration.actor .person,
    KinshipAndParentage.unconditional f.declaration personalAdoptionApplicationId,
    fact notarialApplicationId "Antrag des Annehmenden ist notariell beurkundet" f.notariallyRecorded,
    f.pendingApplicationAtFamilyCourt.by courtPronouncesId "Antrag wurde in diesem Verfahren beim Familiengericht eingereicht" t,
    temporalConsistency f.declaration.made f.pendingApplicationAtFamilyCourt.occurs courtPronouncesId
      "Die Einreichung folgt der Antragserklärung"]

inductive ServiceRecipient where
  | adopter | childAfterAdopterDeath | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AdoptionProcedureFacts where
  application : AdoptionApplication := {}
  childDied : RelatedAct := {}
  adopterDied : RelatedAct := {}
  courtPronouncement : RelatedAct := {}
  serviceOfPronouncement : RelatedAct := {}
  serviceRecipient : ServiceRecipient := .unknown
  deriving Repr

private def childDeathByPronouncement (f : AdoptionProcedureFacts) (t : Tick) : Guard :=
  f.childDied.by noAdoptionAfterChildDeathId "Kind ist zum geprüften Ausspruchszeitpunkt verstorben" t

def posthumousAdopterApplicationException (f : AdoptionProcedureFacts) (t : Tick) : Guard :=
  let a := f.application
  .all [f.adopterDied.by posthumousConditionsId "Betreffender Annehmender ist verstorben" t,
    .any [.all [a.filedByAdopterPersonally.by posthumousConditionsId "Annehmender hat den konkret bezeichneten Antrag beim Familiengericht eingereicht" t,
        temporalConsistency a.declaration.made a.filedByAdopterPersonally.occurs posthumousConditionsId
          "Persönliche Einreichung folgt der konkreten Antragserklärung",
        sequence a.filedByAdopterPersonally.occurs f.adopterDied.occurs posthumousConditionsId "Einreichung durch den Annehmenden ging seinem Tod voraus" false],
      .all [a.notarization.by notarialApplicationId "Notarielle Beurkundung des konkreten Antrags ist belegt" t,
        a.notaryChargedToFile.by posthumousConditionsId "Annehmender beauftragte den Notar, diesen Antrag einzureichen" t,
        temporalConsistency a.declaration.made a.notarization.occurs posthumousConditionsId
          "Beurkundung erfolgt frühestens bei der konkreten Antragserklärung",
        sequence a.notarization.occurs a.notaryChargedToFile.occurs posthumousConditionsId "Auftrag erfolgte bei oder nach Beurkundung",
        sequence a.notaryChargedToFile.occurs f.adopterDied.occurs posthumousConditionsId "Auftrag an den Notar ging dem Tod des Annehmenden voraus" false]]]

def applicationAndLifeFactsPermitPronouncement (f : AdoptionProcedureFacts) (t : Tick) : Guard :=
  .all [adoptionApplicationProper f.application t,
    .deny (childDeathByPronouncement f t),
    .any [.deny (f.adopterDied.by posthumousConditionsId "Annehmender ist vor oder bei dem geprüften Ausspruch verstorben" t),
      posthumousAdopterApplicationException f t]]

private def recipientIs (f : AdoptionProcedureFacts) (recipient : ServiceRecipient) (label : String) : Guard :=
  fact courtPronouncesId label (match f.serviceRecipient with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == recipient then .yes else .no)

def adoptionEffectiveByService (f : AdoptionProcedureFacts) (t : Tick) : Guard :=
  .all [f.courtPronouncement.by courtPronouncesId "Beschluss spricht gerade diese Annahme aus" t,
    f.serviceOfPronouncement.by courtPronouncesId "Rechtlich wirksame Zustellung des Beschlusses ist erfolgt" t,
    temporalConsistency f.courtPronouncement.occurs f.serviceOfPronouncement.occurs courtPronouncesId "Zustellung folgt dem Ausspruch",
    match f.serviceOfPronouncement.occurs.time with
    | some serviceAt =>
      let died := f.adopterDied.by posthumousConditionsId "Annehmender ist im Zeitpunkt der Zustellung verstorben" serviceAt
      .any [.all [.deny died, recipientIs f .adopter "Rechtlich maßgeblicher Zustellungsempfänger ist der Annehmende"],
        .all [died, recipientIs f .childAfterAdopterDeath "Rechtlich maßgeblicher Zustellungsempfänger ist nach dem Tod des Annehmenden das Kind"]]
    | none => fact courtPronouncesId "Zustellungszeitpunkt zum maßgeblichen Empfänger steht fest" .unknown]

def posthumousAdoptionEquivalentEffects (f : AdoptionProcedureFacts) (t : Tick) : Guard :=
  .all [adoptionEffectiveByService f t,
    match f.courtPronouncement.occurs.time with
    | some pronouncedAt =>
      .all [f.adopterDied.by comparableEffectId "Annehmender ist vor dem maßgeblichen Ausspruch verstorben" pronouncedAt,
        sequence f.adopterDied.occurs f.courtPronouncement.occurs comparableEffectId "Tod des Annehmenden ging dem Ausspruch voraus" false,
        applicationAndLifeFactsPermitPronouncement f pronouncedAt]
    | none => fact comparableEffectId "Ausspruch ist im Verhältnis zum Tod des Annehmenden datiert" .unknown]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

def adultConsentBranches (s : String) (k : AdultConsentKind) (d : AdultConsentRecord) (t : Tick) : List (Branch String) :=
  let signed := d.consent.declaration.made.byCutoff consentNotarialId "Die konkrete Einwilligung wurde erklärt" t
  let continuitySources := [consentReceiptId, refusalOrWithdrawalId] ++
    if k == .parent then [threeYearsId] else []
  [branch s "consent-directed-to-family-court" [consentAddressId] "Die Einwilligung ist gegenüber dem Familiengericht erklärt"
      (d.consent.receiptByFamilyCourt.by consentAddressId "Bestimmung für dieses Familiengericht und rechtlicher Zugang sind festgestellt" t)
      d.consent.receiptByFamilyCourt.occurs.time,
    branch s "consent-notarially-recorded" [consentNotarialId] "Die Einwilligung ist notariell beurkundet"
      (.all [signed, fact consentNotarialId "Notarielle Beurkundung ist für diese konkrete Erklärung belegt" d.consent.notariallyRecorded]),
    branch s "adult-consent-started-at-receipt" [consentReceiptId] "Die bezeichnete eigene Einwilligung ist mit Zugang wirksam geworden"
      (adultConsentInitiallyEffective d t) d.consent.receiptByFamilyCourt.occurs.time,
    branch s "own-consent-remains-in-force" continuitySources "Die bezeichnete eigene Einwilligung besteht im Bewertungszeitpunkt fort"
      (adultConsentInForce k d t) d.consent.receiptByFamilyCourt.occurs.time,
    branch s "unconditional-adoption-consent" [unconditionalConsentId] "Die Einwilligung wurde ohne Bedingung oder Zeitbestimmung erklärt"
      (.all [signed, KinshipAndParentage.unconditional d.consent.declaration unconditionalConsentId]),
    branch s "adult-consent-not-revocable" [irrevocableConsentId] "Der festgestellte Widerrufsversuch hebt die wirksame eigene Einwilligung nicht auf"
      (attemptedAdultRevocationLeavesConsentInForce k d t) d.attemptedRevocation.occurs.time,
    branch s "consent-representative-not-permitted" [noProxyConsentId] "Die persönliche Einwilligung der Elternposition oder des anderen Ehegatten kann kein Vertreter erteilen"
      (.all [signed, KinshipAndParentage.actorIs noProxyConsentId "Die Einwilligung wurde durch einen Vertreter erklärt"
        d.consent.declaration.actor .legalRepresentative]),
    branch s "limited-capacity-adult-consent-no-approval-needed" [limitedCapacityConsentId]
      "Ein beschränkt geschäftsfähiger Elternteil oder anderer Ehegatte kann ohne Zustimmung seines Vertreters persönlich einwilligen"
      (.all [adultConsentInitiallyEffective d t,
        KinshipAndParentage.capacityIs limitedCapacityConsentId "Einwilligender ist beschränkt geschäftsfähig" d.consent.declaration.capacity [.limited]]),
    branch s "consent-lapsed-on-withdrawal-or-denial" [refusalOrWithdrawalId] "Wirksame Einwilligung hat durch Rücknahme oder Versagung ihre Kraft verloren"
      (.all [adultConsentInitiallyEffective d t,
        d.withdrawalOrDenialOfThisAdoption.by refusalOrWithdrawalId "Antrag zurückgenommen oder Annahme versagt" t])
      d.withdrawalOrDenialOfThisAdoption.occurs.time,
    branch s "parent-consent-lapsed-at-three-year-boundary" [threeYearsId]
      "Die Einwilligung des Elternteils hat nach Ablauf der zugeordneten Dreijahresfrist ohne wirksame Annahme innerhalb der Frist ihre Kraft verloren"
      (match k with | .parent => parentConsentLapsesAfterThreeYears d t | .spouse => .bottom)
      d.threeYearBoundary.firstAtOrAfterEnd]

def parentalConsentBranches (p : ParentalConsentResolution) (waiver : FatherWaiver) (request : FatherCareApplication)
    (t : Tick) : List (Branch String) :=
  let f := p.facts
  let s := f.parent.id
  [branch s "parental-consent-legally-required" [parentRequiredId] "Die eigene Einwilligung dieses rechtlichen Elternteils ist für die Annahme erforderlich"
      (.all [recognizedParent f.parent, .deny (parentalConsentDispensable f t)]),
    branch s "father-treated-as-such-by-special-rule" [assumedFatherId]
      "Die glaubhaft gemachte Voraussetzung trägt die gesetzliche Vaterstellung im bezeichneten Einwilligungs- und Ersetzungsverfahren"
      (.all [roleIs f.parent .father assumedFatherId "Geprüfte Elternposition ist die des Vaters", fatherTreatedAsSuchForAdoption f.parent.father]),
    branch s "eight-weeks-reached-for-parent-consent" [eightWeeksId] "Die allgemeine Altersgrenze von acht Wochen ist bei Abgabe der elterlichen Einwilligung erreicht"
      (childAtLeastEightWeeksAtParentDeclaration f),
    branch s "parent-need-not-know-fixed-adopter" [applicantIdentityNotNeededId]
      "Der Elternteil hat eingewilligt. Der schon bestimmte Annehmende war dem Elternteil persönlich nicht bekannt"
      (.all [parentalConsentInitiallyQualifies f t, absent applicantIdentityNotNeededId "Elternteil kannte die bereits bestimmten Annehmenden"
        f.parentPersonallyKnewApplicants]),
    branch s "qualifying-father-may-consent-before-birth" [earlyFatherId]
      "Die elterliche Einwilligung des Vaters ist im gesetzlichen Sonderfall schon vor der Geburt abgegeben und wirksam geworden"
      (.all [fatherConsentPermittedBeforeBirth f, parentalConsentInitiallyQualifies f t]) f.declaration.consent.receiptByFamilyCourt.occurs.time,
    branch s "father-waiver-became-effective" [waiverId, waiverFormId]
      "Der öffentlich beurkundete Verzicht des Vaters ist mit rechtlichem Zugang beim Familiengericht wirksam geworden"
      (fatherWaiverInitiallyEffective f.parent f.statusOfParents waiver t) waiver.receiptByFamilyCourt.occurs.time,
    branch s "father-waiver-still-effective" [waiverFormId] "Der wirksame Verzicht des Vaters besteht für den bezeichneten Umfang fort"
      (fatherWaiverStillEffective f.parent f.statusOfParents waiver t),
    branch s "pending-fathers-custody-application-blocks-pronouncement" [pendingCustodyId]
      "Der einschlägige Antrag des Vaters ist noch nicht entschieden. Die Annahme darf noch nicht ausgesprochen werden"
      (fatherCustodyDecisionStillPending f.parent f.statusOfParents request t) request.madeByThatFather.occurs.time,
    branch s "parental-consent-dispensable" [unavailableParentId] "Die Einwilligung dieser Elternposition ist wegen des belegten gesetzlichen Entbehrlichkeitsgrundes nicht erforderlich"
      (parentalConsentDispensable f t),
    branch s "confidential-birth-whereabouts-fiction" [confidentialBirthId]
      "Der Aufenthalt der Mutter gilt auf Grundlage der vertraulichen Geburt als dauernd unbekannt"
      (confidentialBirthMakesWhereaboutsUnknown f t),
    branch s "operative-parental-consent" [parentRequiredId, consentReceiptId] "Die Einwilligung dieses Elternteils oder ihre wirksame Ersetzung hat im Bezugszeitpunkt Bestand"
      (operativeParentalConsent p t),
    branch s "individual-parental-consent-condition-met" [parentRequiredId]
      "Für genau diese Elternposition ist Einwilligung, wirksame Ersetzung oder Entbehrlichkeit belegt"
      (parentConsentRequirementSatisfied p t)]

def parentConsentRequirementsBranches (s : String) (r : ParentConsentRequirements) (t : Tick) : List (Branch String) :=
  [branch s "all-relevant-parent-consent-conditions-met" [parentRequiredId]
    "Die überprüften Einwilligungen, wirksamen Ersetzungen und gesetzlichen Ausnahmen decken alle als vollständig festgestellten Elternpositionen"
    (allParentConsentRequirementsSatisfied r t)]

def parentalReplacementBranches (f : ParentalReplacementFacts) (d : ReplacementDecision) (t : Tick) : List (Branch String) :=
  let s := f.parent.id
  [branch s "court-must-replace-for-gross-breach-or-indifference" [parentReplaceRequiredId]
      "Das Familiengericht hat unter den geprüften Voraussetzungen die Einwilligung auf Antrag des Kindes zu ersetzen"
      (courtMustReplaceForGrossBreachOrIndifference f t),
    branch s "court-may-replace-after-severe-nonpersistent-breach" [severeNonpersistentId]
      "Besonders schwere nicht anhaltende Pflichtverletzung und fehlende Aussicht auf künftige Obhut tragen die Ersetzungsbefugnis"
      (courtMayReplaceForExceptionalBreach f t),
    branch s "regular-notice-counseling-with-time-information" [noticeAndCounselId]
      "Belehrung mit Fristinformation und erforderliche Beratung oder rechtlich zulässiges Absehen sind belegt"
      (regularNoticeAndCounseling f.procedure t) f.procedure.youthOfficeInstructedParent.occurs.time,
    branch s "notice-three-month-period-reached" [noticePeriodId]
      "Die rechtlich bestimmte Dreimonatsfrist seit der Belehrung ist abgelaufen"
      (.all [regularNoticeAndCounseling f.procedure t,
        boundaryReached f.procedure.normalThreeMonthBoundary f.procedure.youthOfficeInstructedParent.occurs
          noticePeriodId "Dreimonatsfrist seit Belehrung" t]) f.procedure.normalThreeMonthBoundary.firstAtOrAfterEnd,
    branch s "first-youth-office-action-substitutes-unreachable-parent-notice" [noticeMissingAddressId]
      "Die Voraussetzungen der Ausnahme von der Belehrung sind belegt. Die Frist knüpft an die erste einschlägige Handlung an"
      (firstYouthOfficeActionInsteadOfNotice f.procedure t) f.procedure.firstYouthOfficeActionOnNoticeAdviceOrSearch.occurs.time,
    branch s "five-month-floor-after-birth-reached" [fiveMonthFloorId]
      "Die gesetzliche Mindestgrenze von fünf Monaten nach der Geburt ist erreicht"
      (.all [f.procedure.childBirth.by fiveMonthFloorId "Geburt des Kindes ist festgestellt" t,
        boundaryReached f.procedure.fiveMonthBoundaryAfterBirth f.procedure.childBirth.occurs fiveMonthFloorId
          "Fünfmonatsgrenze nach der Geburt" t]) f.procedure.fiveMonthBoundaryAfterBirth.firstAtOrAfterEnd,
    branch s "court-may-replace-on-permanent-inability-and-developmental-risk" [severeConditionId]
      "Die besonderen rechtlich beurteilten Voraussetzungen dauernder Unfähigkeit und schwerer Entwicklungsgefährdung sind belegt"
      (courtMayReplaceForPermanentInability f),
    branch s "court-must-replace-fathers-consent-in-1626a-three-case" [fatherReplaceId]
      "Im konkret festgestellten Fall des § 1626a Absatz 3 ist die väterliche Einwilligung wegen unverhältnismäßigen Nachteils zu ersetzen"
      (courtMustReplaceFathersConsent f),
    branch s "court-replacement-effective-as-a-separate-decision" [parentReplaceRequiredId]
      "Der konkret zugeordnete Beschluss über die Ersetzung ist nach den verfahrensrechtlichen Voraussetzungen wirksam"
      (operativeReplacement d parentReplaceRequiredId t) (replacementAtTime d)]

def spouseConsentBranches (s : String) (f : SpouseConsentFacts) (t : Tick) : List (Branch String) :=
  [branch s "spousal-consent-required" [spouseConsentId] "Die Einwilligung des anderen Ehegatten ist erforderlich"
      (spouseConsentStillRequired f),
    branch s "court-may-replace-spousal-consent" [spouseReplacementId] "Gericht kann auf zugeordneten Antrag des Annehmenden die Einwilligung ersetzen"
      (courtMayReplaceSpouseConsent f t),
    branch s "legitimate-interests-bar-replacement" [spouseInterestsId] "Berechtigte Interessen des anderen Ehegatten und der Familie schließen die Ersetzung aus"
      (spouseReplacementBarredByInterests f),
    branch s "spouse-consent-dispensable" [spouseUnavailableId] "Die Einwilligung ist wegen gesetzlich qualifizierter Unverfügbarkeit des Ehegatten entbehrlich"
      (spouseConsentDispensable f),
    branch s "spouse-consent-replaced-by-operative-order" [spouseReplacementId] "Der Beschluss zur Ersetzung der Ehegatteneinwilligung ist wirksam"
      (operativeReplacement f.replacement spouseReplacementId t) (replacementAtTime f.replacement),
    branch s "spouse-consent-condition-met" [spouseConsentId] "Die Einwilligung des anderen Ehegatten, wirksame Ersetzung oder Entbehrlichkeit ist belegt"
      (spouseConsentRequirementsMet f t)]

def custodyTransitionBranches (s : String) (f : CustodyTransitionFacts) (t : Tick) : List (Branch String) :=
  let started := operativeParentalConsentAt f.parentalConsent t
  [branch s "parents-custody-suspends-on-operative-consent" [custodySuspendedId] "Die elterliche Sorge dieses Elternteils ruht aufgrund der wirksamen Einwilligung"
      (parentalCustodySuspendedByConsent f t) started,
    branch s "consenting-parent-cannot-exercise-personal-contact" [contactBarId] "Dieser Elternteil darf seine Umgangsbefugnis nicht ausüben"
      (personalContactBarAfterConsent f t) started,
    branch s "youth-office-becomes-guardian" [officeGuardianId] "Das Jugendamt wird nach der gesetzlichen Grundregel Vormund"
      (youthOfficeBecomesGuardian f t) started,
    branch s "existing-custodianship-retained" [existingCustodianId] "Die zugeordnete wirksame Pflegschaft bleibt durch diesen Übergang unberührt"
      (existingCustodianshipUnaffectedByConsent f t) started,
    branch s "parent-in-stepchild-adoption-exempted-from-transition" [nonSuspendedSpouseId]
      "Auf den Elternteil, dessen eigenes Kind der andere Ehegatte annimmt, ist § 1751 Absatz 1 in diesem Umfang nicht anzuwenden"
      (.all [operativeParentalConsent f.parentalConsent t,
        fact nonSuspendedSpouseId "Genau dessen Kind wird vom anderen Ehegatten angenommen" f.consentingParentIsSpouseWhoseChildIsBeingAdopted]),
    branch s "court-must-restore-former-custody" [restoreCustodyId]
      "Bei nachgewiesenem Kraftverlust der Einwilligung hat das Gericht die hiervon betroffene Sorge zurückzuübertragen"
      (dutyToRestoreCareAfterConsentLapses f t),
    branch s "custody-court-restoration-effective" [restoreCustodyId] "Der gerichtliche Übertragungsbeschluss ist für diesen Sorgebereich wirksam"
      (custodyRestoredByCourt f t) f.courtRestoredCustody.occurs.time]

def adoptionCareBranches (s : String) (f : AdoptionCareFacts) (t : Tick) : List (Branch String) :=
  [branch s "care-adopter-decides-and-represents-daily" [adoptionFosterCareId]
      "Annehmender darf in Adoptionspflege hinsichtlich der täglichen Angelegenheit entscheiden und den Sorgeinhaber entsprechend vertreten"
      (adoptionCarerDecidesDailyMatter f t),
    branch s "care-adopter-manages-childs-wages" [adoptionFosterCareId] "Annehmender darf während der Adoptionspflege den bezeichneten Arbeitsverdienst verwalten"
      (adoptionCarerManagesWages f t),
    branch s "care-adopter-claims-and-manages-child-benefits" [adoptionFosterCareId] "Annehmender kann die bezeichnete Leistung für das Kind geltend machen und verwalten"
      (adoptionCarerClaimsAndManagesBenefits f t),
    branch s "care-adopter-can-act-in-this-emergency" [adoptionFosterCareId] "Die gesetzliche Notbefugnis gilt für diese Rechtshandlung entsprechend"
      (adoptionCarerCanActInEmergency f t),
    branch s "care-adopter-must-notify-custodian" [adoptionFosterCareId] "Mit der tatsächlichen Notvertretungshandlung ist die Pflicht zur unverzüglichen Unterrichtung entstanden"
      (adoptionCarerOwesNotification f t) f.emergency.actAlreadyTaken.time,
    branch s "different-direction-in-adoption-care" [adoptionFosterCareId] "Wirksame abweichende Anordnung des Sorgeinhabers betrifft diese Befugnis"
      (.all [adoptionCareCurrent f t,
        f.differentDirectionByCustodyHolder.by adoptionFosterCareId "Sorgeinhaber hat etwas anderes erklärt" t]),
    branch s "court-limits-adoption-care" [adoptionFosterCareId] "Wirksame gerichtliche Begrenzung betrifft diesen Teil der Adoptionspflegebefugnis"
      (.all [adoptionCareCurrent f t,
        CustodyContactAndCare.courtPowerLimitationInForce f.limitation adoptionFosterCareId t])]

def maintenanceBranches (s : String) (f : AdoptionMaintenanceFacts) (t : Tick) : List (Branch String) :=
  [branch s "candidate-maintenance-priority" [adopterMaintenanceId]
      "Der Annehmende schuldet Unterhalt vor den Verwandten des Kindes im geprüften Übergangszeitraum"
      (adoptiveApplicantMaintenancePriority f t),
    branch s "both-spouses-maintenance-priority-for-stepchild" [spousesMaintenanceId]
      "Beide Ehegatten schulden im geprüften Stiefkindfall Unterhalt vor den anderen Verwandten"
      (spousesMaintenancePriority f t)]

def adoptionProcedureBranches (s : String) (f : AdoptionProcedureFacts) (t : Tick) : List (Branch String) :=
  [branch s "adoption-application-personal-and-unconditional" [personalAdoptionApplicationId]
      "Die konkret bezeichnete Antragserklärung ist persönlich, ohne Bedingung und ohne Zeitbestimmung abgegeben"
      (.all [f.application.declaration.made.byCutoff personalAdoptionApplicationId "Antragserklärung wurde abgegeben" t,
        fact personalAdoptionApplicationId "Die Erklärung betrifft den bezeichneten Antrag" f.application.declarationMatchesProposedAdoption,
        KinshipAndParentage.actorIs personalAdoptionApplicationId "Der Annehmende hat persönlich erklärt" f.application.declaration.actor .person,
        KinshipAndParentage.unconditional f.application.declaration personalAdoptionApplicationId]),
    branch s "adoption-application-notarial" [notarialApplicationId] "Die konkrete Antragserklärung wurde notariell beurkundet"
      (.all [f.application.declaration.made.byCutoff notarialApplicationId "Antragserklärung liegt vor" t,
        fact notarialApplicationId "Notarielle Beurkundung der konkret bezeichneten Erklärung ist festgestellt" f.application.notariallyRecorded]),
    branch s "valid-application-for-adoption-pronouncement" [courtPronouncesId]
      "Wirksamer Antrag des Annehmenden und die geprüften zeitlichen Voraussetzungen des Ausspruchs sind nachgewiesen"
      (applicationAndLifeFactsPermitPronouncement f t),
    branch s "procedural-counseling-requirements-determined" [courtPronouncesId]
      "Einschlägige Beratungsanforderungen wurden für das konkrete Verfahren rechtlich geprüft"
      (fact courtPronouncesId "Anwendbare Beratungsvoraussetzungen sind erfüllt oder in diesem Fall gesetzlich nicht erforderlich"
        f.application.counselingRequirementsIfApplicableAreMet),
    branch s "death-of-child-bars-pronouncement" [noAdoptionAfterChildDeathId] "Die Annahme darf nach dem nachgewiesenen Tod des Kindes nicht mehr ausgesprochen werden"
      (childDeathByPronouncement f t) f.childDied.occurs.time,
    branch s "posthumous-applicant-exception-applies" [posthumousConditionsId]
      "Nach Tod des Annehmenden ist die enge Ausnahme für frühere Einreichung oder zuvor erteilten Notarauftrag belegt"
      (posthumousAdopterApplicationException f t),
    branch s "pronounced-adoption-by-family-court" [courtPronouncesId] "Der gerichtliche Ausspruch der Annahme ist festgestellt"
      (f.courtPronouncement.by courtPronouncesId "Familiengericht hat die Annahme ausgesprochen" t) f.courtPronouncement.occurs.time,
    branch s "effective-adoption-by-qualified-service" [courtPronouncesId] "Ausspruch ist durch die gesetzlich maßgebliche Zustellung wirksam geworden"
      (adoptionEffectiveByService f t) f.serviceOfPronouncement.occurs.time,
    branch s "posthumous-adoption-has-equivalent-effects" [comparableEffectId]
      "Die nach dem Tod des Annehmenden ausgesprochene wirksame Annahme hat die gesetzlich gleichen Wirkungen wie vor seinem Tod"
      (posthumousAdoptionEquivalentEffects f t) f.serviceOfPronouncement.occurs.time]

def childFormReferenceBranches (c : AdoptionEligibilityAndChildConsent.MeritsContext)
    (f : AdoptionEligibilityAndChildConsent.ChildConsentFacts) (t : Tick) : List (Branch String) :=
  let declaredChildConsent := AdoptionEligibilityAndChildConsent.childConsentInitiallyEstablished f t
  [branch c.child "section-1746-special-declaration-mode-is-reserved" [childModeReservedId]
    "Die Einwilligung des Kindes erfüllt den besonderen Erklärungsmodus nach § 1746"
    (AdoptionEligibilityAndChildConsent.childConsentRequirements c f t),
   branch c.child "child-may-effectively-revoke-under-section-1746" [irrevocableConsentId]
    "Der an sich unwiderruflichen Einwilligung steht hier der wirksame Widerruf des Kindes nach § 1746 Absatz 2 entgegen"
    (.all [declaredChildConsent, AdoptionEligibilityAndChildConsent.revocationOfEstablishedConsent f t])
    f.revocation.givenToFamilyCourt.occurs.time,
   branch c.child "child-consent-lapses-on-withdrawal-or-denial" [refusalOrWithdrawalId]
    "Die zunächst wirksame Einwilligung des Kindes ist bei Rücknahme des Antrags oder Versagung der Annahme kraftlos geworden"
    (.all [declaredChildConsent, f.applicationWithdrawnOrDenied.by refusalOrWithdrawalId
      "Annahmeantrag wurde zurückgenommen oder Annahme versagt" t])
    f.applicationWithdrawnOrDenied.occurs.time]

private def verifiedAct (t : Tick) : RelatedAct := ⟨Event.known t, .yes⟩
private def absentAct : RelatedAct := ⟨noEvent, .no⟩
private def legalEnd (start ends : Tick) : LegalBoundary := ⟨some start, some ends, .yes⟩

private def personalDeclaration (t : Tick) (capacity : Capacity := .capable) : Declaration :=
  { made := Event.known t, actor := .person, capacity, conditional := .no, fixedTerm := .no }

private def ordinaryConsent : AdultConsentRecord := {
  consent := ⟨personalDeclaration 10 .limited, .yes, verifiedAct 14⟩,
  attemptedRevocation := verifiedAct 18, withdrawalOrDenialOfThisAdoption := absentAct,
  threeYearBoundary := legalEnd 14 36, thisAdoptionBecameEffective := absentAct }

private def noConsent : AdultConsentRecord := {
  consent := { declaration := { made := noEvent }, receiptByFamilyCourt := absentAct },
  attemptedRevocation := absentAct, withdrawalOrDenialOfThisAdoption := absentAct,
  thisAdoptionBecameEffective := absentAct }

private def mother : ParentPosition := { id := "M", role := .mother, childAndParentAreMatched := .yes, legallyTheMother := .yes }
private def father : ParentPosition := {
  id := "V", role := .father, childAndParentAreMatched := .yes,
  father := {
    sameApplicantParentAndChild := .yes, thisMansLegalPaternity := .acknowledgment,
    anotherManIsTheFatherUnder1592 := .no, conditionOf1600dTwoFirstSentenceMadePlausible := .no } }
private def deemedFather : ParentPosition := {
  father with father := { father.father with
    thisMansLegalPaternity := .none, conditionOf1600dTwoFirstSentenceMadePlausible := .yes } }
private def nonmaritalCustody : FatherSpecialSituation :=
  { parentsNotMarriedToEachOther := .yes, parentsHaveSharedCustody := .no, independentFatherPositionFor1747Three := .no }

private def parentConsented : ParentConsentFacts := {
  parent := mother, declaration := ordinaryConsent, childAlreadyBornAtDeclaration := .yes,
  legallyCompletedWeeksAtDeclaration := some 8, adoptiveApplicantsAlreadyFixedAtDeclaration := .yes,
  parentPersonallyKnewApplicants := .no, permanentlyUnableToDeclare := .no, whereaboutsPermanentlyUnknown := .no,
  birthWithConfidentialityUnderSchKG := absentAct, neededBirthDataProvidedToFamilyCourt := absentAct }

private def prenatalFather : ParentConsentFacts := {
  parentConsented with
  parent := father, statusOfParents := nonmaritalCustody, childAlreadyBornAtDeclaration := .no,
  legallyCompletedWeeksAtDeclaration := none, earlyAfterBirthFatherConsentLegallyAdmitted := .no }

private def confidentialBirth : ParentConsentFacts := {
  parentConsented with
  declaration := noConsent, birthWithConfidentialityUnderSchKG := verifiedAct 4,
  neededBirthDataProvidedToFamilyCourt := verifiedAct 21 }

private def waived : FatherWaiver := {
  declaration := personalDeclaration 7, publiclyRecorded := .yes, receiptByFamilyCourt := verifiedAct 9,
  waivesApplicationUnder1626aTwo := .yes, waivesApplicationUnder1671Two := .yes,
  threeYearBoundary := legalEnd 9 38, effectiveAdoption := absentAct }

private def fatherPetitioned : FatherCareApplication := {
  kind := .common1626aTwo, madeByThatFather := verifiedAct 12, judicialDecision := verifiedAct 19 }

private def noReplacement : ReplacementDecision := {
  issuance := absentAct, announcementToApplicant := absentAct, finality := absentAct, immediateEffectOrdered := absentAct }

private def parentResolution (f : ParentConsentFacts) : ParentalConsentResolution :=
  ⟨f, noReplacement, .no⟩

private def requiredPositions : ParentConsentRequirements := ⟨.yes, [parentResolution parentConsented]⟩

private def advised : IndifferenceProcedure := {
  childBirth := verifiedAct 2, youthOfficeInstructedParent := verifiedAct 8,
  instructedAboutReplacementAndTime := .yes, counselingGivenInStatutoryScope := .yes, counselingLawfullyDispensable := .no,
  normalThreeMonthBoundary := legalEnd 8 18, changedAddressWithoutLeavingNewAddress := .no,
  reasonableSearchUnsuccessfulForThreeMonths := .no, firstYouthOfficeActionOnNoticeAdviceOrSearch := absentAct,
  fiveMonthBoundaryAfterBirth := legalEnd 2 23 }

private def searched : IndifferenceProcedure := {
  advised with
  youthOfficeInstructedParent := absentAct, instructedAboutReplacementAndTime := .no, counselingGivenInStatutoryScope := .no,
  changedAddressWithoutLeavingNewAddress := .yes, reasonableSearchUnsuccessfulForThreeMonths := .yes,
  firstYouthOfficeActionOnNoticeAdviceOrSearch := verifiedAct 9, alternateThreeMonthBoundary := legalEnd 9 19 }

private def indifference : ParentalReplacementFacts := {
  parent := mother, requiredConsentAtIssue := .yes, childApplication := verifiedAct 10,
  parentalDutyViolationPersistentAndGross := .no, behaviorShowsIndifference := .yes,
  nonAdoptionCausesDisproportionateHarm := .yes, dutyBreachPersistent := .no, particularlySevereDutyBreach := .no,
  childProbablyPermanentlyCannotBeEntrusted := .no, procedure := advised, condition := .anotherCondition }

private def exceptionalBreach : ParentalReplacementFacts := {
  indifference with particularlySevereDutyBreach := .yes, childProbablyPermanentlyCannotBeEntrusted := .yes }

private def lastingInability : ParentalReplacementFacts := {
  indifference with
  condition := .particularlySevereIntellectualDisability, conditionPermanentlyPreventsCareAndEducation := .yes,
  childCouldNotGrowUpInFamilyWithoutAdoption := .yes, resultingSevereDevelopmentalDanger := .yes }

private def finalReplacement : ReplacementDecision := {
  issuance := verifiedAct 13, announcementToApplicant := verifiedAct 15,
  mode := .uponFinality, finality := verifiedAct 18, immediateEffectOrdered := absentAct }

private def emergencyReplacement : ReplacementDecision := {
  finalReplacement with
  mode := .immediatelyOrdered, immediateEffectOrdered := verifiedAct 13, dangerInDelayLegallyAssessed := .yes }

private def spouse : SpouseConsentFacts := {
  legallySingleAdopterInMarriage := .yes, thisIsTheOtherSpouse := .yes, permanentlyUnableToDeclare := .no,
  whereaboutsPermanentlyUnknown := .no, consent := noConsent, applicationByAdopter := verifiedAct 9,
  legitimateInterestsOpposeAdoption := .no, replacement := finalReplacement }

private def custody : CustodyTransitionFacts := {
  parentalConsent := parentResolution parentConsented, previouslyHeldCustodyInThisScope := .yes,
  previouslyHadPersonalContactPower := .yes, consentingParentIsSpouseWhoseChildIsBeingAdopted := .no,
  otherParentExercisesCustodyAlone := .no, existingGuardian := absentAct, existingCustodian := verifiedAct 6,
  custodyPreviouslySuspendedByThisConsent := .yes, courtReturnWouldBeContraryToWelfare := .no,
  courtRestoredCustody := verifiedAct 43 }

private def care : AdoptionCareFacts := {
  careForThisChildByThisAdopter := verifiedAct 5, carePeriodEnded := verifiedAct 24,
  differentDirectionByCustodyHolder := absentAct,
  limitation := { courtLimitationEffective := ⟨noEvent, .no⟩, limitationStillInForce := .no },
  matter := { substantialImportanceToChild := .no, legallyEverydayMatter := .yes },
  exactlyChildsWages := .yes, legallySpecifiedBenefitForThisChild := .yes,
  emergency := { imminentDanger := .yes, exactlyThisLegalActNecessary := .yes, actAlreadyTaken := Event.known 14 } }

private def maintenance : AdoptionMaintenanceFacts := {
  effectiveRequiredParentalConsents := verifiedAct 12, childPlacedInProspectiveAdoptersCareForAdoption := verifiedAct 16,
  spouseSeeksToAdoptOtherSpousesChild := .no, childPlacedInCareOfBothSpouses := verifiedAct 22,
  transitionalPriorityHasEnded := absentAct }

private def application : AdoptionApplication := {
  declaration := personalDeclaration 4, notariallyRecorded := .yes, declarationMatchesProposedAdoption := .yes,
  pendingApplicationAtFamilyCourt := verifiedAct 8, filedByAdopterPersonally := verifiedAct 8,
  notaryChargedToFile := absentAct, notarization := verifiedAct 4, counselingRequirementsIfApplicableAreMet := .yes }

private def ordinaryProceeding : AdoptionProcedureFacts := {
  application, childDied := absentAct, adopterDied := absentAct, courtPronouncement := verifiedAct 20,
  serviceOfPronouncement := verifiedAct 25, serviceRecipient := .adopter }

private def lateProceeding : AdoptionProcedureFacts := {
  ordinaryProceeding with adopterDied := verifiedAct 15, serviceRecipient := .childAfterAdopterDeath }

private def lateByNotary : AdoptionProcedureFacts := {
  lateProceeding with application := {
    application with
    pendingApplicationAtFamilyCourt := verifiedAct 17, filedByAdopterPersonally := absentAct,
    notaryChargedToFile := verifiedAct 5 } }

private def childContext : AdoptionEligibilityAndChildConsent.MeritsContext :=
  ⟨"K", "A", .yes, .yes⟩

private def representedChild : AdoptionEligibilityAndChildConsent.ChildConsentFacts := {
  completedAgeAtDeclaration := some 13, childCapacityAtDeclaration := .limited,
  representative := {
    role := .guardian, legalAuthorizationForExactMatter := .yes,
    representativesConsent := ⟨{ personalDeclaration 10 with actor := .legalRepresentative }, .yes, verifiedAct 14⟩ },
  revocation := { givenToFamilyCourt := absentAct }, applicationWithdrawnOrDenied := absentAct }

private def revokedChild : AdoptionEligibilityAndChildConsent.ChildConsentFacts := {
  representedChild with
  pronouncement := {
    pronounced := verifiedAct 16, validServiceInThisProceeding := verifiedAct 26,
    reachedStatutorilyRelevantRecipient := .yes },
  revocation := {
    ageAtRevocation := some 14, capacityAtRevocation := .limited, actor := .person,
    recordedPublicly := .yes, earlierConsentDeclaration := verifiedAct 10,
    givenToFamilyCourt := verifiedAct 19, concernsThisChildConsent := .yes } }

private def supported (g : Guard) : Prop := g.established true = true
private def refuted (g : Guard) : Prop := g.established false = true
private def unresolved (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (supported g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (refuted g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (unresolved g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem adultConsentFormAccessAndRevocation :
    refuted (adultConsentInitiallyEffective ordinaryConsent 13) ∧
    supported (adultConsentInitiallyEffective ordinaryConsent 14) ∧
    supported (attemptedAdultRevocationLeavesConsentInForce .parent ordinaryConsent 19) ∧
    refuted (adultConsentInitiallyEffective { ordinaryConsent with consent := {
      ordinaryConsent.consent with declaration := { ordinaryConsent.consent.declaration with actor := .legalRepresentative } } } 20) ∧
    refuted (adultConsentInitiallyEffective { ordinaryConsent with consent := {
      ordinaryConsent.consent with declaration := { ordinaryConsent.consent.declaration with fixedTerm := .yes } } } 20) ∧
    unresolved (adultConsentInitiallyEffective { ordinaryConsent with consent := {
      ordinaryConsent.consent with receiptByFamilyCourt := {} } } 20) := by decide

theorem consentLapseOnlyWhenItsOwnConditionOccurs :
    supported (adultConsentInForce .parent ordinaryConsent 35) ∧
    supported (adultConsentInForce .parent { ordinaryConsent with threeYearBoundary := {} } 14) ∧
    refuted (adultConsentInForce .parent ordinaryConsent 36) ∧
    supported (adultConsentInForce .spouse ordinaryConsent 36) ∧
    supported (adultConsentInForce .parent { ordinaryConsent with thisAdoptionBecameEffective := verifiedAct 35 } 40) ∧
    refuted (adultConsentInForce .parent { ordinaryConsent with thisAdoptionBecameEffective := verifiedAct 37 } 40) ∧
    refuted (adultConsentInForce .spouse { ordinaryConsent with withdrawalOrDenialOfThisAdoption := verifiedAct 21 } 21) ∧
    unresolved (adultConsentInForce .parent { ordinaryConsent with threeYearBoundary := {} } 40) := by decide

theorem distinctParentConsentAndVaterStanding :
    supported (parentalConsentInitiallyQualifies parentConsented 20) ∧
    refuted (parentalConsentInitiallyQualifies { parentConsented with legallyCompletedWeeksAtDeclaration := some 7 } 20) ∧
    supported (fatherTreatedAsSuchForAdoption deemedFather.father) ∧
    refuted (fatherTreatedAsSuchForAdoption { deemedFather.father with anotherManIsTheFatherUnder1592 := .yes }) ∧
    supported (parentalConsentInitiallyQualifies prenatalFather 20) ∧
    refuted (fatherConsentPermittedBeforeBirth { prenatalFather with parent := deemedFather }) ∧
    supported (fatherConsentPermittedBeforeBirth { prenatalFather with
      parent := deemedFather, statusOfParents := { nonmaritalCustody with independentFatherPositionFor1747Three := .yes } }) ∧
    refuted (parentalConsentInitiallyQualifies { prenatalFather with
      parent := mother, statusOfParents := { nonmaritalCustody with parentsHaveSharedCustody := .yes } } 20) := by decide

theorem fatherWaiverAndApplicationKeepSeparateDates :
    supported (fatherWaiverStillEffective father nonmaritalCustody waived 10) ∧
    refuted (fatherWaiverStillEffective father nonmaritalCustody waived 38) ∧
    refuted (fatherWaiverInitiallyEffective father nonmaritalCustody { waived with publiclyRecorded := .no } 10) ∧
    refuted (fatherWaiverInitiallyEffective father nonmaritalCustody { waived with waivesApplicationUnder1671Two := .no } 10) ∧
    unresolved (fatherWaiverInitiallyEffective father nonmaritalCustody { waived with waivesApplicationUnder1671Two := .unknown } 10) ∧
    supported (fatherCustodyDecisionStillPending father nonmaritalCustody fatherPetitioned 18) ∧
    refuted (fatherCustodyDecisionStillPending father nonmaritalCustody fatherPetitioned 19) ∧
    refuted (fatherCustodyDecisionStillPending father nonmaritalCustody { fatherPetitioned with kind := .other } 18) := by decide

theorem requiredConsentCoverageAndConfidentiality :
    supported (allParentConsentRequirementsSatisfied requiredPositions 20) ∧
    unresolved (allParentConsentRequirementsSatisfied { requiredPositions with complete := .unknown } 20) ∧
    refuted (allParentConsentRequirementsSatisfied {
      requiredPositions with positions := [parentResolution parentConsented, parentResolution parentConsented] } 20) ∧
    supported (parentalConsentDispensable confidentialBirth 20) ∧
    refuted (parentalConsentDispensable confidentialBirth 21) ∧
    supported (parentalConsentDispensable { parentConsented with permanentlyUnableToDeclare := .yes } 20) := by decide

theorem replacementRequirementsKeepFaultProcedureAndPrognosisDistinct :
    refuted (courtMustReplaceForGrossBreachOrIndifference indifference 22) ∧
    supported (courtMustReplaceForGrossBreachOrIndifference indifference 23) ∧
    supported (courtMustReplaceForGrossBreachOrIndifference { indifference with
      parentalDutyViolationPersistentAndGross := .yes, procedure := {} } 20) ∧
    supported (courtMustReplaceForGrossBreachOrIndifference { indifference with procedure := searched } 23) ∧
    unresolved (courtMustReplaceForGrossBreachOrIndifference { indifference with
      procedure := { searched with alternateThreeMonthBoundary := legalEnd 10 19 } } 23) ∧
    supported (courtMayReplaceForExceptionalBreach exceptionalBreach 20) ∧
    refuted (courtMayReplaceForExceptionalBreach { exceptionalBreach with dutyBreachPersistent := .yes } 20) ∧
    supported (courtMayReplaceForPermanentInability lastingInability) ∧
    refuted (courtMayReplaceForPermanentInability { lastingInability with childCouldNotGrowUpInFamilyWithoutAdoption := .no }) ∧
    supported (courtMustReplaceFathersConsent { indifference with parent := deemedFather, preciselyMaternalSoleCustody1626aThree := .yes }) ∧
    refuted (courtMustReplaceFathersConsent { indifference with parent := deemedFather, preciselyMaternalSoleCustody1626aThree := .no }) := by decide

theorem spouseInterestsAndReplacementEffectFollowDifferentRules :
    supported (spouseConsentStillRequired spouse) ∧
    supported (courtMayReplaceSpouseConsent spouse 15) ∧
    refuted (courtMayReplaceSpouseConsent { spouse with legitimateInterestsOpposeAdoption := .yes } 15) ∧
    supported (spouseConsentDispensable { spouse with whereaboutsPermanentlyUnknown := .yes }) ∧
    refuted (spouseConsentRequirementsMet spouse 17) ∧
    supported (spouseConsentRequirementsMet spouse 18) ∧
    refuted (spouseConsentRequirementsMet { spouse with consent := {
      spouse.consent with withdrawalOrDenialOfThisAdoption := verifiedAct 19 } } 19) ∧
    unresolved (operativeReplacement { finalReplacement with finality := verifiedAct 11 } spouseReplacementId 20) ∧
    refuted (operativeReplacement emergencyReplacement parentReplaceRequiredId 14) ∧
    supported (operativeReplacement emergencyReplacement parentReplaceRequiredId 15) ∧
    refuted (operativeReplacement { emergencyReplacement with dangerInDelayLegallyAssessed := .no } parentReplaceRequiredId 15) := by decide

theorem custodySuspensionExceptionsAndRestorationHaveDistinctEffects :
    refuted (parentalCustodySuspendedByConsent custody 13) ∧
    supported (parentalCustodySuspendedByConsent custody 14) ∧
    supported (personalContactBarAfterConsent custody 14) ∧
    operativeParentalConsentAt custody.parentalConsent 20 = some 14 ∧
    supported (youthOfficeBecomesGuardian custody 20) ∧
    refuted (youthOfficeBecomesGuardian { custody with otherParentExercisesCustodyAlone := .yes } 20) ∧
    refuted (youthOfficeBecomesGuardian { custody with existingGuardian := verifiedAct 8 } 20) ∧
    supported (existingCustodianshipUnaffectedByConsent custody 20) ∧
    refuted (parentalCustodySuspendedByConsent { custody with consentingParentIsSpouseWhoseChildIsBeingAdopted := .yes } 20) ∧
    supported (dutyToRestoreCareAfterConsentLapses custody 36) ∧
    refuted (custodyRestoredByCourt custody 36) ∧
    refuted (dutyToRestoreCareAfterConsentLapses { custody with courtReturnWouldBeContraryToWelfare := .yes } 36) ∧
    supported (custodyRestoredByCourt custody 43) := by decide

theorem adoptionCarePowersAndMaintenanceAreDifferentConsequences :
    supported (adoptionCarerDecidesDailyMatter care 16) ∧
    supported (adoptionCarerManagesWages care 16) ∧
    supported (adoptionCarerClaimsAndManagesBenefits care 16) ∧
    refuted (adoptionCarerOwesNotification care 13) ∧
    supported (adoptionCarerOwesNotification care 14) ∧
    refuted (adoptionCarerDecidesDailyMatter { care with differentDirectionByCustodyHolder := verifiedAct 9 } 16) ∧
    refuted (adoptionCarerDecidesDailyMatter { care with limitation := {
      courtLimitationEffective := ⟨Event.known 14, .yes⟩, limitationStillInForce := .yes } } 16) ∧
    refuted (adoptionCarerDecidesDailyMatter care 24) ∧
    supported (adoptionCarerOwesNotification care 24) ∧
    refuted (adoptiveApplicantMaintenancePriority maintenance 15) ∧
    supported (adoptiveApplicantMaintenancePriority maintenance 16) ∧
    refuted (spousesMaintenancePriority { maintenance with spouseSeeksToAdoptOtherSpousesChild := .yes } 21) ∧
    supported (spousesMaintenancePriority { maintenance with spouseSeeksToAdoptOtherSpousesChild := .yes } 22) := by decide

theorem posthumousAdoptionSeparatesFilingPronouncementAndService :
    supported (applicationAndLifeFactsPermitPronouncement ordinaryProceeding 20) ∧
    refuted (adoptionEffectiveByService ordinaryProceeding 24) ∧
    supported (adoptionEffectiveByService ordinaryProceeding 25) ∧
    supported (applicationAndLifeFactsPermitPronouncement lateProceeding 20) ∧
    supported (posthumousAdoptionEquivalentEffects lateProceeding 25) ∧
    supported (posthumousAdoptionEquivalentEffects lateByNotary 25) ∧
    refuted (posthumousAdoptionEquivalentEffects { lateByNotary with serviceRecipient := .adopter } 25) ∧
    refuted (applicationAndLifeFactsPermitPronouncement { lateByNotary with childDied := verifiedAct 19 } 20) ∧
    refuted (posthumousAdopterApplicationException { lateByNotary with
      application := { lateByNotary.application with notaryChargedToFile := verifiedAct 3 } } 20) ∧
    unresolved (posthumousAdoptionEquivalentEffects { lateByNotary with application := {
      lateByNotary.application with pendingApplicationAtFamilyCourt := {} } } 25) := by decide

theorem childRepresentativeConsentModeRemainsReserved :
    supported (AdoptionEligibilityAndChildConsent.childConsentRequirements childContext representedChild 20) ∧
    supported (AdoptionEligibilityAndChildConsent.revocationOfEstablishedConsent revokedChild 20) ∧
    refuted (AdoptionEligibilityAndChildConsent.childConsentRequirements childContext revokedChild 20) ∧
    refuted (AdoptionEligibilityAndChildConsent.childConsentRequirements childContext { representedChild with
      applicationWithdrawnOrDenied := verifiedAct 19 } 20) ∧
    refuted (AdoptionEligibilityAndChildConsent.childConsentRequirements childContext { representedChild with
      representative := { representedChild.representative with legalAuthorizationForExactMatter := .no },
      personalDeclaration := { receiptByFamilyCourt := absentAct }, completedAgeAtDeclaration := some 13 } 20) := by decide

private def demo (id description : String) (t : Tick) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  { id := "ANNAHME-VERFAHREN-" ++ id, description, findings, asOf := some t, issues }

private def parentDemo (id description : String) (t : Tick) (f : ParentConsentFacts) : PackageCase :=
  demo id description t (parentalConsentBranches (parentResolution f) {} {} t)

private def adultDemo (id description : String) (t : Tick) (d : AdultConsentRecord)
    (k : AdultConsentKind := .parent) : PackageCase :=
  demo id description t (adultConsentBranches "Einwilligung E" k d t)

private def replaceDemo (id description : String) (t : Tick) (f : ParentalReplacementFacts)
    (d : ReplacementDecision := noReplacement) : PackageCase :=
  demo id description t (parentalReplacementBranches f d t)

private def spouseDemo (id description : String) (t : Tick) (f : SpouseConsentFacts) : PackageCase :=
  demo id description t (spouseConsentBranches "Ehegatte B" f t)

private def custodyDemo (id description : String) (t : Tick) (f : CustodyTransitionFacts) : PackageCase :=
  demo id description t (custodyTransitionBranches "Sorgebereich K" f t)

private def careDemo (id description : String) (t : Tick) (f : AdoptionCareFacts) : PackageCase :=
  demo id description t (adoptionCareBranches "Annehmender A" f t)

private def procedureDemo (id description : String) (t : Tick) (f : AdoptionProcedureFacts) : PackageCase :=
  demo id description t (adoptionProcedureBranches "Annahme des Kindes K" f t)

def cases : List PackageCase := [
  parentDemo "EIGHT-WEEKS" "M erklärt nach acht vollendeten Wochen ihre Einwilligung in die Annahme durch bereits feststehende Annehmende, die sie persönlich nicht kennt." 20 parentConsented,
  parentDemo "SEVEN-WEEKS" "M erklärt dieselbe Einwilligung bereits in der siebten vollendeten Woche." 20
    { parentConsented with legallyCompletedWeeksAtDeclaration := some 7 },
  parentDemo "UNKNOWN-WEEKS" "Das rechtlich maßgebliche Alter des Kindes bei Abgabe der Einwilligung ist unklar." 20
    { parentConsented with legallyCompletedWeeksAtDeclaration := none },
  parentDemo "ASSUMED-FATHER" "V macht die im Gesetz bezeichnete tatsächliche Voraussetzung glaubhaft. Ein anderer rechtlicher Vater ist ausgeschlossen." 20
    { parentConsented with parent := deemedFather },
  parentDemo "OTHER-LEGAL-FATHER" "Die Anspruchsperson hat dieselbe Glaubhaftmachung, aber ein anderer Mann ist als Vater festgestellt." 20
    { parentConsented with parent := { deemedFather with father := { deemedFather.father with anotherManIsTheFatherUnder1592 := .yes } } },
  parentDemo "PRENATAL-FATHER" "V erklärt bei feststehender väterlicher Position vor der Geburt. Die Eltern sind unverheiratet und sorgen nicht gemeinsam." 20 prenatalFather,
  parentDemo "PRENATAL-WITHOUT-SPECIAL-STATUS" "V ist allein für § 1747 Absatz 1 als Vater behandelt. Eine eigene Stellung für den vorgeburtlichen Sonderfall wurde verneint." 20
    { prenatalFather with parent := deemedFather },
  parentDemo "PRENATAL-MOTHER" "Bei ansonsten gleichem Zeitablauf geht die vorgeburtliche Einwilligung von M aus." 20
    { prenatalFather with parent := mother },
  demo "FATHER-WAIVER" "V erklärt den öffentlich beurkundeten Verzicht auf die beiden bezeichneten Sorgeanträge. Er geht dem Gericht bei t=9 zu." 10
    (parentalConsentBranches (parentResolution prenatalFather) waived {} 10),
  demo "FATHER-WAIVER-EXPIRED" "Die dem konkreten Verzicht zugeordnete Frist ist bei t=38 abgelaufen. Eine wirksame Annahme blieb aus." 38
    (parentalConsentBranches (parentResolution prenatalFather) waived {} 38),
  demo "FATHER-WAIVER-ONE-APPLICATION" "Der Vater verzichtete ausdrücklich nur auf den Antrag nach § 1626a Absatz 2. Der hier geprüfte gesetzliche Verzicht erfasst beide Sorgeanträge." 10
    (parentalConsentBranches (parentResolution prenatalFather) { waived with waivesApplicationUnder1671Two := .no } {} 10),
  demo "FATHER-WAIVER-SCOPE-OPEN" "Ob die Erklärung neben § 1626a Absatz 2 auch den Antrag nach § 1671 Absatz 2 erfasst, ist offen." 10
    (parentalConsentBranches (parentResolution prenatalFather) { waived with waivesApplicationUnder1671Two := .unknown } {} 10),
  demo "FATHER-REQUEST-PENDING" "Der einschlägige Sorgeantrag des Vaters liegt seit t=12 vor. Die Entscheidung erfolgt erst bei t=19." 18
    (parentalConsentBranches (parentResolution prenatalFather) {} fatherPetitioned 18),
  demo "FATHER-REQUEST-DECIDED" "Über den bei t=12 gestellten Sorgeantrag wurde bei t=19 entschieden." 19
    (parentalConsentBranches (parentResolution prenatalFather) {} fatherPetitioned 19),
  parentDemo "CONFIDENTIAL-BIRTH" "Vertrauliche Geburt bei t=4. Die rechtlich notwendigen Angaben liegen dem Familiengericht noch nicht vor." 20 confidentialBirth,
  parentDemo "CONFIDENTIAL-BIRTH-DATA-PROVIDED" "Die Mutter macht bei t=21 die erforderlichen Angaben gegenüber dem Familiengericht." 21 confidentialBirth,
  parentDemo "PARENT-CANNOT-DECLARE" "Für diese Elternposition ist dauernde Unfähigkeit zur Abgabe der betreffenden Erklärung rechtlich festgestellt." 20
    { parentConsented with declaration := noConsent, permanentlyUnableToDeclare := .yes },
  demo "ALL-PARENTS-SPECIFIED" "Die zuständige Stelle hat alle für diesen Fall relevanten Elternpositionen bestimmt. Die bezeichnete Einwilligung liegt vor." 20
    (parentConsentRequirementsBranches "Annahme K" requiredPositions 20),
  demo "PARENT-POSITIONS-OPEN" "Eine Einwilligung liegt vor. Ob alle weiteren Elternpositionen und Ausnahmen ermittelt sind, ist offen." 20
    (parentConsentRequirementsBranches "Annahme K" { requiredPositions with complete := .unknown } 20),
  adultDemo "EARLIER-THAN-RECEIPT" "E wurde bei t=10 erklärt, der rechtliche Zugang beim Familiengericht liegt erst bei t=14." 13 ordinaryConsent,
  adultDemo "ADULT-AT-RECEIPT" "Die persönliche und notariell beurkundete E einer beschränkt geschäftsfähigen Person geht bei t=14 wirksam zu." 14 ordinaryConsent,
  adultDemo "ADULT-RECEIPT-OPEN" "Die persönliche Erklärung und Beurkundung stehen fest. Der rechtliche Zugang ist offen." 20
    { ordinaryConsent with consent := { ordinaryConsent.consent with receiptByFamilyCourt := {} } },
  adultDemo "ADULT-REPRESENTATION" "E wurde bei t=10 durch einen Vertreter des einwilligenden Elternteils abgegeben." 20
    { ordinaryConsent with consent := { ordinaryConsent.consent with
        declaration := { ordinaryConsent.consent.declaration with actor := .legalRepresentative } } },
  adultDemo "ADULT-FIXED-TERM" "E wurde unter einer Zeitbestimmung erklärt. Die gerichtliche Entgegennahme ist festgestellt." 20
    { ordinaryConsent with consent := { ordinaryConsent.consent with
        declaration := { ordinaryConsent.consent.declaration with fixedTerm := .yes } } },
  adultDemo "ADULT-WITHDRAW-OR-DENY" "Nach rechtlich wirksamer Einwilligung wird genau dieser Annahmeantrag bei t=21 zurückgenommen oder versagt." 21
    { ordinaryConsent with withdrawalOrDenialOfThisAdoption := verifiedAct 21 },
  adultDemo "ADULT-REVOCATION-ATTEMPT" "E ging bei t=14 wirksam zu. Der Einwilligende versucht bei t=18, sie zu widerrufen." 19 ordinaryConsent,
  adultDemo "PARENT-THREE-YEARS" "Seit Zugang der Elterneinwilligung ist die rechtlich ermittelte Dreijahresfrist abgelaufen. Eine Annahme erfolgte nicht." 36 ordinaryConsent,
  adultDemo "PARENT-FUTURE-FRONTIER-OPEN" "Die persönliche Elterneinwilligung ist soeben bei t=14 zugegangen. Der genaue Ablauf der erst beginnenden Dreijahresfrist wurde noch nicht berechnet." 14
    { ordinaryConsent with threeYearBoundary := {} },
  adultDemo "TIMELY-ADOPTION-PARENT" "Die Annahme wird bei t=35 innerhalb der der elterlichen Einwilligung zugeordneten Frist wirksam." 40
    { ordinaryConsent with thisAdoptionBecameEffective := verifiedAct 35 },
  adultDemo "SPOUSE-NO-THREE-YEAR-LAPSE" "Die Zustimmung stammt vom anderen Ehegatten. Das für elterliche Einwilligungen maßgebliche Fristdatum ist überschritten." 36 ordinaryConsent .spouse,
  demo "MINOR-REPRESENTATION" "Der berechtigte Vormund des dreizehnjährigen Kindes erklärt die formgerechte Einwilligung nach § 1746." 20
    (childFormReferenceBranches childContext representedChild 20),
  demo "MINOR-REVOCATION" "Das nun vierzehnjährige Kind widerruft die frühere Einwilligung formgerecht nach dem Gerichtsausspruch und vor der wirksamen Zustellung." 20
    (childFormReferenceBranches childContext revokedChild 20),
  demo "MINOR-WITHDRAW-OR-DENY" "Die formgerechte Einwilligung des Kindes liegt vor. Der darauf bezogene Annahmeantrag ist bei t=19 zurückgenommen." 20
    (childFormReferenceBranches childContext { representedChild with applicationWithdrawnOrDenied := verifiedAct 19 } 20),
  replaceDemo "PERSISTENT-GROSS" "Rechtlich festgestellt sind anhaltend gröbliche Pflichtverletzung und unverhältnismäßiger Nachteil ohne Annahme. Der Antrag des Kindes liegt vor." 20
    { indifference with parentalDutyViolationPersistentAndGross := .yes, procedure := {} },
  replaceDemo "INDIFFERENCE-BEFORE-FLOOR" "Bei t=22 sind die drei Monate seit Belehrung, noch nicht aber fünf Monate nach Geburt verstrichen." 22 indifference,
  replaceDemo "INDIFFERENCE-AFTER-FLOOR" "Der Fall beruht auf Gleichgültigkeit. Beratung, Fristbelehrung und beide rechtlich bestimmten Zeitvoraussetzungen liegen vor." 23 indifference,
  replaceDemo "INDIFFERENCE-MISSING-ADDRESS" "Aufenthaltswechsel ohne neue Anschrift und erfolglose angemessene Nachforschungen sind belegt. Frist ab der ersten einschlägigen Handlung bei t=9 und Fünfmonatsgrenze sind erreicht." 23
    { indifference with procedure := searched },
  demo "INDIFFERENCE-WRONG-BOUNDARY" "Die gesetzliche Alternativfrist wird auf eine Handlung bei t=10 bezogen. Die Fallakte belegt die erste einschlägige Handlung bei t=9." 23
    (parentalReplacementBranches { indifference with procedure := { searched with alternateThreeMonthBoundary := legalEnd 10 19 } } noReplacement 23)
    ["Der Eingabebeleg ordnet die Dreimonatsfrist einem anderen Ereignis als der nachgewiesenen ersten Handlung zu."],
  replaceDemo "SEVERE-ONE-TIME-BREACH" "Eine besonders schwere, nicht anhaltende Pflichtverletzung ist belegt. Künftige Obhut durch diesen Elternteil ist auf Dauer voraussichtlich ausgeschlossen." 20 exceptionalBreach,
  replaceDemo "NONQUALIFIED-CONDITION" "Die rechtlich vorgegebene Befundgruppe fällt nicht unter die abschließend geprüften Alternativen des Absatzes 3." 23
    { lastingInability with condition := .anotherCondition },
  replaceDemo "PERMANENT-INABILITY" "Die gesetzlich bezeichnete Befundgruppe und ihre dauerhafte Auswirkung auf Pflege und Erziehung sind rechtlich festgestellt. Ohne Annahme droht aus dem fehlenden familiären Aufwachsen die qualifizierte Entwicklungsgefahr." 23 lastingInability,
  replaceDemo "SOLE-MATERNAL-CUSTODY" "Die Sorge der Mutter beruht genau auf § 1626a Absatz 3. Die väterliche Position und der unverhältnismäßige Nachteil ohne Annahme sind belegt." 23
    { indifference with parent := deemedFather, preciselyMaternalSoleCustody1626aThree := .yes },
  replaceDemo "FINAL-REPLACEMENT" "Der Ersetzungsbeschluss wurde bei t=13 erlassen und ist seit t=18 rechtskräftig." 18 indifference finalReplacement,
  replaceDemo "IMMEDIATE-REPLACEMENT" "Rechtlich festgestellte Gefahr im Verzug trägt die gerichtliche Anordnung sofortiger Wirksamkeit. Die vorgeschriebene Bekanntgabe erfolgte bei t=15." 15 indifference emergencyReplacement,
  spouseDemo "SPOUSE-PROCEDURE" "Ein Ehegatte nimmt allein an. Für den bezeichneten anderen Ehegatten ist der Ersetzungsbeschluss rechtskräftig." 18 spouse,
  spouseDemo "SPOUSE-AFTER-WITHDRAWAL" "Der Ersetzungsbeschluss ist rechtskräftig. Der konkrete Annahmeantrag wurde danach bei t=19 zurückgenommen." 19
    { spouse with consent := { spouse.consent with withdrawalOrDenialOfThisAdoption := verifiedAct 19 } },
  spouseDemo "SPOUSE-INTERESTS" "Berechtigte Belange im Sinne des § 1749 Absatz 1 Satz 3 stehen der Ersetzung entgegen." 18
    { spouse with legitimateInterestsOpposeAdoption := .yes, replacement := noReplacement },
  spouseDemo "SPOUSE-UNAVAILABLE" "Der Aufenthalt des zustimmungsberechtigten Ehegatten ist dauernd unbekannt." 18
    { spouse with whereaboutsPermanentlyUnknown := .yes, replacement := noReplacement },
  spouseDemo "SPOUSE-INTERESTS-OPEN" "Der Ehegattenantrag ist gestellt. Die gesetzliche Interessenabwägung steht noch aus." 18
    { spouse with legitimateInterestsOpposeAdoption := .unknown, replacement := noReplacement },
  custodyDemo "CUSTODY-BEFORE" "Bei t=13 ist die Einwilligung dieser Sorgeberechtigten dem Gericht noch nicht zugegangen." 13 custody,
  custodyDemo "CUSTODY-SUSPENDED" "Die Elterneinwilligung ist seit t=14 wirksam. Kein anderer Elternteil übt die Sorge allein aus. Es besteht eine Pflegschaft." 20 custody,
  custodyDemo "CUSTODY-OTHER-PARENT" "Beim Wirksamwerden der Einwilligung übt der andere Elternteil die Sorge allein aus." 20
    { custody with otherParentExercisesCustodyAlone := .yes },
  custodyDemo "CUSTODY-ORIGINAL-GUARDIAN" "Bei Erteilung der Einwilligung war bereits ein Vormund bestellt." 20
    { custody with existingGuardian := verifiedAct 8 },
  custodyDemo "CUSTODY-STEPCHILD" "Der andere Ehegatte nimmt das Kind gerade des hier geprüften Sorgeberechtigten an." 20
    { custody with consentingParentIsSpouseWhoseChildIsBeingAdopted := .yes },
  custodyDemo "CUSTODY-RESTORE-DUTY" "Die Einwilligung ist kraftlos. Kindeswohl steht der Rückübertragung für den abgegrenzten Bereich nicht entgegen. Der Beschluss ist noch nicht ergangen." 36 custody,
  custodyDemo "CUSTODY-RESTORED" "Die gerichtliche Rückübertragung wird bei t=43 wirksam." 43 custody,
  custodyDemo "CUSTODY-WELFARE-BAR" "Der Einwilligungsweg ist erschöpft. Die Rückübertragung würde für den bezeichneten Bereich dem Kindeswohl widersprechen." 36
    { custody with courtReturnWouldBeContraryToWelfare := .yes, courtRestoredCustody := absentAct },
  careDemo "CARE-ACTIVE" "Die Adoptionspflege besteht. Eine Angelegenheit des täglichen Lebens und gesetzlich bezeichnete Leistungsarten sind abgegrenzt. Der notwendige Notfallakt ist bei t=14 erfolgt." 16 care,
  careDemo "CARE-DIFFERENT-DIRECTION" "Der Sorgeinhaber hat für den geprüften Bereich eine wirksame abweichende Anordnung getroffen." 16
    { care with differentDirectionByCustodyHolder := verifiedAct 9 },
  careDemo "CARE-COURT-LIMIT" "Das Gericht begrenzt die konkrete Befugnis ab t=14 durch eine weiter wirksame Entscheidung." 16
    { care with limitation := { courtLimitationEffective := ⟨Event.known 14, .yes⟩, limitationStillInForce := .yes } },
  careDemo "CARE-ENDED" "Die Adoptionspflege ist bei t=24 nachweislich beendet." 24 care,
  careDemo "CARE-NOTIFICATION-OPEN" "Die rechtlichen Voraussetzungen der Notbefugnis sind festgestellt. Ob der zulässige Akt tatsächlich vorgenommen wurde, bleibt offen." 16
    { care with emergency := { care.emergency with actAlreadyTaken := {} } },
  demo "MAINTENANCE-ONLY-CONSENT" "Alle erforderlichen elterlichen Einwilligungen sind wirksam. Die Aufnahme in Adoptionsobhut steht noch aus." 15
    (maintenanceBranches "Unterhalt für K" maintenance 15),
  demo "MAINTENANCE-DEFAULT" "Erforderliche Elterneinwilligungen bestehen. Das Kind wird bei t=16 mit Annahmeziel in die Obhut des Annehmenden aufgenommen." 16
    (maintenanceBranches "Unterhalt für K" maintenance 16),
  demo "MAINTENANCE-BOTH-SPOUSES" "Ein Ehegatte will das Kind des anderen annehmen. Die erforderlichen Einwilligungen und die Obhut beider Ehegatten stehen fest." 22
    (maintenanceBranches "Unterhalt für K" { maintenance with spouseSeeksToAdoptOtherSpousesChild := .yes } 22),
  procedureDemo "PROCEDURE-PRONOUNCED" "Gerichtlicher Ausspruch bei t=20 auf einen persönlichen und beurkundeten Antrag. Die Zustellung an den Annehmenden erfolgt bei t=25." 20 ordinaryProceeding,
  procedureDemo "PROCEDURE-SERVED" "Der bei t=20 ausgesprochene Beschluss wurde dem lebenden Annehmenden bei t=25 wirksam zugestellt." 25 ordinaryProceeding,
  procedureDemo "PROCEDURE-WRONG-FORM" "Die konkret überprüfte Antragserklärung enthält eine Bedingung und ist nicht beurkundet." 20
    { ordinaryProceeding with application := { application with
        notariallyRecorded := .no, declaration := { application.declaration with conditional := .yes } } },
  procedureDemo "POSTHUMOUS-FILED" "Der Annehmende hatte den Antrag zu Lebzeiten eingereicht. Nach seinem Tod wurde die Annahme ausgesprochen und dem Kind wirksam zugestellt." 25 lateProceeding,
  procedureDemo "POSTHUMOUS-NOTARY" "Der Annehmende beauftragte nach Beurkundung vor seinem Tod den Notar. Der Antrag ist vor dem Ausspruch beim Familiengericht eingegangen." 25 lateByNotary,
  procedureDemo "POSTHUMOUS-NOTARY-EARLY" "Der dokumentierte Notarauftrag wurde bereits vor der notariellen Beurkundung erteilt. Eine persönliche Einreichung fehlt." 25
    { lateByNotary with application := { lateByNotary.application with notaryChargedToFile := verifiedAct 3 } },
  procedureDemo "POSTHUMOUS-CHILD-DIED" "Der Antrag war formgerecht, jedoch ist das Kind bei t=19 vor dem geplanten gerichtlichen Ausspruch verstorben." 20
    { lateByNotary with childDied := verifiedAct 19, courtPronouncement := absentAct, serviceOfPronouncement := absentAct },
  procedureDemo "POSTHUMOUS-WRONG-RECIPIENT" "Die Zustellungsurkunde nennt den bereits verstorbenen Annehmenden als Empfänger, obwohl nach dessen Tod an das Kind zuzustellen ist." 25
    { lateByNotary with serviceRecipient := .adopter },
  procedureDemo "POSTHUMOUS-PENDING-RECEIPT" "Der rechtzeitige Notarauftrag ist belegt. Ob der Antrag dem Gericht vor dem Ausspruch bereits vorlag, bleibt offen." 25
    { lateByNotary with application := { lateByNotary.application with pendingApplicationAtFamilyCourt := {} } }]

def package : Package :=
  ⟨"adoption-consents-and-procedure", "Einwilligungen, Ersetzungen, Übergang und Ausspruch der Minderjährigenannahme (§§ 1747–1753 BGB)", cases⟩

end GermanLegalLean.BGB.AdoptionConsentsAndProcedure
