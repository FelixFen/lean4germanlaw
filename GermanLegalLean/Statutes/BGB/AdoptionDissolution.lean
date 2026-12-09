import GermanLegalLean.Statutes.BGB.AdoptionStatusAndName

namespace GermanLegalLean.BGB.AdoptionDissolution

open KinshipAndParentage (Actor Capacity Event)
open AdoptionEligibilityAndChildConsent (RelatedAct)
open AdoptionStatusAndName (AdoptionContext FamilyForm)
open AdoptionConsentsAndProcedure (LegalBoundary)

private def exhaustiveId := "bgb.1759.1.exhaustive-judicial-grounds"
private def petitionMissingId := "bgb.1760.1.1.absent-or-ineffective-declaration"
private def defectiveDeclarationOnlyId := "bgb.1760.2.1.specified-defects-of-declarations"
private def incapacityId := "bgb.1760.2.1.a.incapacity-and-unconsciousness"
private def mistakeId := "bgb.1760.2.1.b.mistake-as-to-declaration-or-person"
private def fraudId := "bgb.1760.2.1.c.fraudulent-inducement"
private def threatId := "bgb.1760.2.1.d.unlawful-threat"
private def earlyConsentId := "bgb.1760.2.1.e.premature-consent"
private def curingActId := "bgb.1760.3.1.later-confirmation-after-specified-trigger"
private def curingActFormId := "bgb.1760.3.2.corresponding-declaration-mode"
private def fraudExceptionsId := "bgb.1760.4.1.special-fraud-exclusions"
private def falseDispensationId := "bgb.1760.5.1.parental-consent-after-wrong-dispensation"
private def falseDispensationFormId := "bgb.1760.5.2.corresponding-parental-declaration-mode"
private def consentReplaceabilityId := "bgb.1761.1.1.replaceability-at-adoption-or-decision"
private def noticeAndCounselExceptionId := "bgb.1761.1.1.no-hindrance-from-missing-notice-or-counseling"
private def welfareBarrierId := "bgb.1761.2.1.welfare-bar-with-overriding-interest-exception"
private def exclusiveStandingId := "bgb.1762.1.1.only-affected-applicant-or-consenting-person"
private def minorAndIncapableRepresentationId := "bgb.1762.1.2.representation-for-specified-incapacity"
private def noOrdinaryProxyId := "bgb.1762.1.3.no-ordinary-proxy"
private def limitedCapacityOwnPetitionId := "bgb.1762.1.4.limited-capacity-no-approval"
private def petitionPeriodId := "bgb.1762.2.1.one-year-and-three-year-limits"
private def incapacityClockId := "bgb.1762.2.2.a.clock-restored-capacity-or-representatives-knowledge"
private def mistakeFraudClockId := "bgb.1762.2.2.b.clock-discovery-of-mistake-or-deception"
private def threatClockId := "bgb.1762.2.2.c.clock-end-of-duress"
private def earlyConsentClockId := "bgb.1762.2.2.d.clock-end-of-1747-period"
private def omittedParentClockId := "bgb.1762.2.2.e.clock-parent-learns-of-adoption"
private def adjustmentsId := "bgb.1762.2.3.corresponding-206-and-210"
private def petitionNotarialId := "bgb.1762.3.1.notarial-petition"
private def officeProceedingId := "bgb.1763.1.1.ex-officio-dissolution-during-minority"
private def partialOfficeId := "bgb.1763.2.1.partial-dissolution-in-joint-spouses-adoption"
private def availableCarerId := "bgb.1763.3.1.a.qualifying-carer"
private def reAdoptionId := "bgb.1763.3.1.b.dissolution-to-enable-new-adoption"
private def prospectiveId := "bgb.1764.1.1.prospective-dissolution"
private def posthumousId := "bgb.1764.1.2.posthumous-dissolution-equivalent-effects"
private def lossOfAdoptiveKinshipId := "bgb.1764.2.1.adoptive-kinship-and-derived-rights-end"
private def revivalOfBirthKinshipId := "bgb.1764.3.1.revival-of-biological-kinship-except-custody"
private def reassignmentOfCustodyId := "bgb.1764.4.1.court-restores-custody-or-appoints-guardian"
private def partialRelationsId := "bgb.1764.5.1.partial-scope-no-revival"
private def lossOfAdoptiveBirthNameId := "bgb.1765.1.1.loss-of-adoptive-birth-name"
private def partialNamePreservedId := "bgb.1765.1.2.partial-dissolution-birth-name-exception"
private def marriedNamePreservedId := "bgb.1765.1.3.unchanged-married-name"
private def nameRetainedByOrderId := "bgb.1765.2.1.retain-birth-name-by-court-order"
private def applicationForNameRetentionId := "bgb.1765.2.2.corresponding-child-application-mode"
private def jointlyChangeMarriedNameId := "bgb.1765.3.1.revert-married-name-on-joint-application"
private def marriageExtinguishesLinkId := "bgb.1766.1.marriage-contrary-to-law-ends-specific-link"
private def marriageNoGeneralEffectsId := "bgb.1766.2.no-effects-under-1764-and-1765"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (least ≤ age)
  | none => fact source label .unknown

private def inOrder (earlier later : Event) (source label : String) (strict : Bool := false) : Guard :=
  match earlier.time, later.time with
  | some a, some b => .check label (if strict then a < b else a ≤ b)
  | _, _ => fact source label .unknown

private def chronology (earlier later : Event) (source label : String) : Guard :=
  match earlier.time, later.time with
  | some a, some b => if a ≤ b then .top else fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
  | _, _ => fact source label .unknown

inductive ConcernedParty where
  | adopter | child | parent | spouse | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive DefectGround where
  | missingDeclaration | mistakenParentalDispensation | unconsciousness | temporaryDisturbance
  | adopterIncapacity | childPersonalIncapacityOrAge | unawareOfAdoption | unintendedDeclaration
  | wrongAdopterOrChild | fraud | unlawfulThreat | prematureParentConsent | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure OriginalDeclarationFacts where
  concernedPerson : String
  role : ConcernedParty := .unknown
  necessaryDeclarationForThisAdoption : Evidence := .unknown
  initialStatement : RelatedAct := {}
  personWasUnconscious : Evidence := .unknown
  qualifyingTemporaryDisturbance : Evidence := .unknown
  legalCapacityAtStatement : Capacity := .unknown
  completedChildAgeAtStatement : Option Nat := none
  personallyDeclared : Evidence := .unknown
  knewTheSubjectWasAdoption : Evidence := .unknown
  intendedThatApplicationOrConsent : Evidence := .unknown
  mistakenAboutIdentityOfOther : Evidence := .unknown
  fraudulentDeceptionAboutEssentialCircumstances : Evidence := .unknown
  declarationCausedByFraud : Evidence := .unknown
  threatLegallyUnlawful : Evidence := .unknown
  declarationCausedByThreat : Evidence := .unknown
  consentBeforeEightWeeks : Evidence := .unknown
  statutoryEarlyConsentAllowed : Evidence := .unknown
  declarationOmitted : Evidence := .unknown
  treatedParentAsPermanentlyUnavailable : Evidence := .unknown
  treatedParentAsPermanentlyUnlocatable : Evidence := .unknown
  statutoryDispensationWasMistaken : Evidence := .unknown
  deriving Repr

structure DefectCase where
  context : AdoptionContext
  ground : DefectGround := .unknown
  declaration : OriginalDeclarationFacts
  deriving Repr

def roleIs (d : OriginalDeclarationFacts) (predicate : ConcernedParty → Bool) (source label : String) : Guard :=
  fact source label (match d.role with
    | .unknown => .unknown | .disputed => .disputed | role => if predicate role then .yes else .no)

private def declarationSubject (f : DefectCase) : Guard :=
  let d := f.declaration
  .all [.check "Person, deren Erklärung fehlt oder überprüft wird, ist bezeichnet" !d.concernedPerson.isEmpty,
    roleIs d (fun role => role == .adopter || role == .child || role == .parent) petitionMissingId
      "Gegenstand ist der Antrag des Annehmenden oder die erforderliche Einwilligung des Kindes oder eines Elternteils",
    fact petitionMissingId "Diese Erklärung ist genau für die betrachtete Annahme erforderlich" d.necessaryDeclarationForThisAdoption,
    match d.role with
    | .child => .check "Betroffene Einwilligung stammt vom Kind gerade dieser Annahme"
        (d.concernedPerson == f.context.child)
    | .adopter => .any [.check "Betroffene Erklärung gehört zum bezeichneten Annehmenden"
          (d.concernedPerson == f.context.adopter),
        .all [.check "Betroffene Erklärung gehört zum zweiten bezeichneten Annehmenden"
            (f.context.secondParent == some d.concernedPerson),
          AdoptionStatusAndName.familyForm f.context (· == .adoptionBySpouses) petitionMissingId
            "Die zweite Person hat das Kind gemeinsam mit dem bezeichneten Annehmenden angenommen"]]
    | _ => .top]

private def declarationByAdoptionPronouncement (f : DefectCase) : Guard :=
  match f.context.procedure.courtPronouncement.occurs.time with
  | some pronouncedAt => f.declaration.initialStatement.by defectiveDeclarationOnlyId
      "Die beanstandete Erklärung lag zum Ausspruch dieser Annahme vor" pronouncedAt
  | none => fact defectiveDeclarationOnlyId "Der Ausspruch der Annahme ist datiert" .unknown

def defectOfDeclaration (f : DefectCase) : Guard :=
  let d := f.declaration
  .all [declarationSubject f, declarationByAdoptionPronouncement f,
    match f.ground with
    | .unconsciousness => fact incapacityId "Bei Abgabe lag rechtlich festgestellte Bewusstlosigkeit vor" d.personWasUnconscious
    | .temporaryDisturbance => fact incapacityId "Bei Abgabe lag die gesetzlich bezeichnete vorübergehende Störung vor" d.qualifyingTemporaryDisturbance
    | .adopterIncapacity =>
      .all [roleIs d (· == .adopter) incapacityId "Der geschäftsunfähige Erklärende stellte den Annahmeantrag",
        KinshipAndParentage.capacityIs incapacityId "Der Annehmende war beim Antrag geschäftsunfähig" d.legalCapacityAtStatement [.incapable]]
    | .childPersonalIncapacityOrAge =>
      .all [roleIs d (· == .child) incapacityId "Gegenstand ist die eigene Einwilligung des Kindes",
        fact incapacityId "Kind hat die Einwilligung selbst abgegeben" d.personallyDeclared,
        .any [KinshipAndParentage.capacityIs incapacityId "Kind war bei Abgabe geschäftsunfähig" d.legalCapacityAtStatement [.incapable],
          .deny (ageAtLeast d.completedChildAgeAtStatement 14 incapacityId "Kind hatte bei Abgabe vierzehn Jahre vollendet")]]
    | .unawareOfAdoption => absent mistakeId "Erklärender wusste, dass es um eine Annahme als Kind ging" d.knewTheSubjectWasAdoption
    | .unintendedDeclaration => .all [
        fact mistakeId "Erklärender wusste, dass es um eine Annahme als Kind ging" d.knewTheSubjectWasAdoption,
        absent mistakeId "Erklärender wollte gerade den Annahmeantrag oder die hierfür erforderliche Einwilligung erklären"
          d.intendedThatApplicationOrConsent]
    | .wrongAdopterOrChild => .all [
        roleIs d (fun role => role == .adopter || role == .child) mistakeId
          "Annehmender oder Anzunehmender irrte über die Identität gerade der jeweils anderen Person",
        fact mistakeId "Die gesetzlich bezeichnete Personenverwechslung ist belegt" d.mistakenAboutIdentityOfOther]
    | .fraud => .all [
        fact fraudId "Arglistige Täuschung betrifft wesentliche Umstände dieser Erklärung" d.fraudulentDeceptionAboutEssentialCircumstances,
        fact fraudId "Diese Täuschung bestimmte den Erklärenden zur Abgabe" d.declarationCausedByFraud]
    | .unlawfulThreat => .all [fact threatId "Drohung ist für diese Erklärung rechtlich als widerrechtlich eingeordnet" d.threatLegallyUnlawful,
        fact threatId "Diese Drohung bestimmte den Erklärenden zur Abgabe" d.declarationCausedByThreat]
    | .prematureParentConsent => .all [
        roleIs d (· == .parent) earlyConsentId "Die beanstandete Erklärung ist die nach § 1747 erforderliche Elterneinwilligung",
        fact earlyConsentId "Einwilligung wurde vor Ablauf der gesetzlichen Achtwochenfrist erteilt" d.consentBeforeEightWeeks,
        absent earlyConsentId "Vorgezogene Einwilligung war im konkreten gesetzlichen Sonderfall zulässig" d.statutoryEarlyConsentAllowed]
    | .missingDeclaration | .mistakenParentalDispensation => .bottom
    | .unknown => fact defectiveDeclarationOnlyId "Der geprüfte Erklärungsfehler ist rechtlich bestimmt" .unknown
    | .disputed => fact defectiveDeclarationOnlyId "Der behauptete Erklärungsfehler ist widersprüchlich" .disputed]

def mistakenDispensation (f : DefectCase) : Guard :=
  .all [declarationSubject f,
    roleIs f.declaration (· == .parent) falseDispensationId "Die fehlerhaft für entbehrlich gehaltene Einwilligung stammt von einem Elternteil",
    .any [fact falseDispensationId "Gericht hielt diesen Elternteil für dauernd erklärungsunfähig" f.declaration.treatedParentAsPermanentlyUnavailable,
      fact falseDispensationId "Gericht hielt den Aufenthalt dieses Elternteils für dauernd unbekannt" f.declaration.treatedParentAsPermanentlyUnlocatable],
    fact falseDispensationId "Die hierzu angenommene gesetzliche Entbehrlichkeit war beim Ausspruch rechtlich unzutreffend"
      f.declaration.statutoryDispensationWasMistaken,
    fact falseDispensationId "Einwilligung wurde deshalb für die konkrete Annahme nicht eingeholt" f.declaration.declarationOmitted]

def allegedDefectEstablished (f : DefectCase) (t : Tick) : Guard :=
  .all [AdoptionStatusAndName.effectiveAdoption f.context t,
    match f.ground with
    | .missingDeclaration => .all [declarationSubject f,
        fact petitionMissingId "Die bezeichnete erforderliche Erklärung fehlte bei der Annahme"
          f.declaration.declarationOmitted]
    | .mistakenParentalDispensation => mistakenDispensation f
    | _ => defectOfDeclaration f]

inductive LaterConductKind where
  | suppliesDeclaration | expresslyOrOtherwisePreservesRelationship | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ConfirmationTrigger where
  | capacityRestored | consciousnessRestored | temporaryDisturbanceEnded | pressureEnded
  | discoveredMistake | statutoryConsentAgeReached | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ConfirmationFacts where
  qualifyingChange : ConfirmationTrigger := .unknown
  changeOccurred : RelatedAct := {}
  conduct : LaterConductKind := .unknown
  conductOccurred : RelatedAct := {}
  ageAtConduct : Option Nat := none
  capacityAtConduct : Capacity := .unknown
  actor : Actor := .unknown
  statutoryRepresentativeAuthorized : Evidence := .unknown
  statutoryRepresentativeApproved : Evidence := .unknown
  deriving Repr

private def normalizedLaterConduct (f : ConfirmationFacts) (source : String) : Guard :=
  fact source "Spätere Erklärung holt die fehlende Erklärung nach oder bekundet rechtlich zurechenbar die Aufrechterhaltung"
    (match f.conduct with
      | .suppliesDeclaration | .expresslyOrOtherwisePreservesRelationship => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed)

private def reservedChildRepresentativeMode (f : ConfirmationFacts) (source : String) : Guard :=
  let fourteen := ageAtLeast f.ageAtConduct 14 source "Vorliegender Sachverhalt betrifft ein Kind ab vierzehn Jahren"
  let capable := KinshipAndParentage.capacityIs source "Kind ist bei der späteren Erklärung nicht geschäftsunfähig"
    f.capacityAtConduct [.limited, .capable]
  .any [.all [.any [.deny fourteen, .deny capable],
      KinshipAndParentage.actorIs source "Zuständiger Vertreter handelt für das Kind" f.actor .legalRepresentative,
      fact source "Vertretungsrecht für genau diese spätere Erklärung ist festgestellt" f.statutoryRepresentativeAuthorized],
    .all [fourteen, capable,
      KinshipAndParentage.actorIs source "Das Kind hat persönlich erklärt" f.actor .person,
      fact source "Zustimmung zur eigenen Erklärung des Kindes ist belegt" f.statutoryRepresentativeApproved]]

private def personallyActs (f : ConfirmationFacts) (source : String) : Guard :=
  .all [KinshipAndParentage.actorIs source "Die betroffene Person handelt selbst, nicht durch einen Vertreter" f.actor .person,
    KinshipAndParentage.capacityIs source "Person ist bei ihrer späteren Erklärung nicht geschäftsunfähig"
      f.capacityAtConduct [.limited, .capable]]

def confirmationDeclarationMode (d : OriginalDeclarationFacts) (f : ConfirmationFacts) (source : String) : Guard :=
  .any [.all [roleIs d (· == .child) source "Betroffene Erklärung ist die Einwilligung des Kindes",
      reservedChildRepresentativeMode f source],
    .all [roleIs d (fun role => role == .parent || role == .adopter) source "Betroffen sind der Annehmende oder ein Elternteil",
      personallyActs f source]]

def appropriateConfirmationTrigger (ground : DefectGround) (trigger : ConfirmationTrigger) : Guard :=
  fact curingActId "Spätere Bestätigung folgt auf den für diesen Fehler gesetzlich bezeichneten Wegfall oder Kenntniserwerb"
    (match trigger with
      | .unknown => .unknown
      | .disputed => .disputed
      | known => if
          (ground == .adopterIncapacity || ground == .childPersonalIncapacityOrAge) && known == .capacityRestored ||
          ground == .unconsciousness && known == .consciousnessRestored ||
          ground == .temporaryDisturbance && known == .temporaryDisturbanceEnded ||
          ground == .unlawfulThreat && known == .pressureEnded ||
          (ground == .unawareOfAdoption || ground == .unintendedDeclaration || ground == .wrongAdopterOrChild ||
            ground == .fraud) && known == .discoveredMistake ||
          ground == .prematureParentConsent && known == .statutoryConsentAgeReached then .yes else .no)

def curedByLaterConfirmation (f : DefectCase) (c : ConfirmationFacts) (t : Tick) : Guard :=
  .all [defectOfDeclaration f, appropriateConfirmationTrigger f.ground c.qualifyingChange,
    c.changeOccurred.by curingActId "Maßgeblicher Wegfall, Fristablauf oder Entdeckung des Irrtums ist eingetreten" t,
    chronology f.declaration.initialStatement.occurs c.changeOccurred.occurs curingActId
      "Wegfall oder rechtliche Kenntnis folgt der beanstandeten Erklärung",
    c.conductOccurred.by curingActId "Die konkret zugeordnete nachgeholte oder bestätigende Handlung ist belegt" t,
    normalizedLaterConduct c curingActId,
    inOrder c.changeOccurred.occurs c.conductOccurred.occurs curingActId "Bestätigende Handlung erfolgte nach dem maßgeblichen Ereignis" true,
    confirmationDeclarationMode f.declaration c curingActFormId]

structure SpecialFraudFacts where
  concernedAdopterOrChildFinancialCircumstances : Evidence := .unknown
  deceiverEligibleToApply : Evidence := .unknown
  deceiverEligibleToConsent : Evidence := .unknown
  deceiverAuthorizedToMediate : Evidence := .unknown
  eligiblePersonKnewOfFraud : Evidence := .unknown
  deriving Repr

def excludedFraudGround (f : DefectCase) (d : SpecialFraudFacts) : Guard :=
  .all [.check "Dieser Ausschluss betrifft ausschließlich den Täuschungsgrund" (f.ground == .fraud),
    .any [fact fraudExceptionsId "Täuschung betraf Vermögensverhältnisse des Annehmenden oder des Kindes"
        d.concernedAdopterOrChildFinancialCircumstances,
      .all [absent fraudExceptionsId "Täuschender war antragsberechtigt" d.deceiverEligibleToApply,
        absent fraudExceptionsId "Täuschender war einwilligungsberechtigt" d.deceiverEligibleToConsent,
        absent fraudExceptionsId "Täuschender war zur Vermittlung dieser Annahme befugt" d.deceiverAuthorizedToMediate,
        absent fraudExceptionsId "Ein Antrags- oder Einwilligungsberechtigter wusste von der Täuschung" d.eligiblePersonKnewOfFraud]]]

def curedMistakenParentDispensation (f : DefectCase) (c : ConfirmationFacts) (t : Tick) : Guard :=
  .all [.check "Die spätere Einwilligung betrifft die irrtümlich angenommene Entbehrlichkeit" (f.ground == .mistakenParentalDispensation),
    mistakenDispensation f, c.conductOccurred.by falseDispensationId "Dieser Elternteil hat die Einwilligung nachgeholt oder die Aufrechterhaltung bekundet" t,
    normalizedLaterConduct c falseDispensationId,
    inOrder f.context.procedure.courtPronouncement.occurs c.conductOccurred.occurs falseDispensationId
      "Nachholung oder Bestätigung folgt auf den Ausspruch der Annahme" true,
    confirmationDeclarationMode f.declaration c falseDispensationFormId]

structure ReplacementObstacles where
  replaceabilityAtAdoptionPronouncement : Evidence := .unknown
  replaceabilityAtPetitionDecision : Evidence := .unknown
  petitionDecisionSnapshot : Option Tick := none
  noticeOrCounselingMissing : Evidence := .unknown
  childWelfareSeriouslyThreatened : Evidence := .unknown
  overridingAdopterInterestsRequireDissolution : Evidence := .unknown
  deriving Repr

def absentConsentCouldBeReplaced (f : DefectCase) (o : ReplacementObstacles) (t : Tick) : Guard :=
  .all [allegedDefectEstablished f t,
    roleIs f.declaration (fun role => role == .child || role == .parent) consentReplaceabilityId
      "Beanstandung betrifft eine fehlende oder unwirksame erforderliche Einwilligung",
    .any [fact consentReplaceabilityId "Die rechtlichen Voraussetzungen der Ersetzung lagen beim Ausspruch der Annahme vor"
        o.replaceabilityAtAdoptionPronouncement,
      .all [fact consentReplaceabilityId s!"Die rechtlichen Voraussetzungen der Ersetzung liegen bei der Entscheidung über den Aufhebungsantrag bei t={t} vor"
          o.replaceabilityAtPetitionDecision,
        match o.petitionDecisionSnapshot with
        | some judgedAt =>
          if judgedAt == t then .top else fact consentReplaceabilityId
            "Die rechtliche Feststellung zur Ersetzbarkeit gehört zu einem anderen Entscheidungszeitpunkt" .unknown
        | none => fact consentReplaceabilityId "Zeitpunkt der rechtlichen Feststellung zur Ersetzbarkeit ist bestimmt" .unknown]]]

def missingCounselingDoesNotRemoveBar (f : DefectCase) (o : ReplacementObstacles) (t : Tick) : Guard :=
  .all [absentConsentCouldBeReplaced f o t,
    fact noticeAndCounselExceptionId "Die in § 1748 Absatz 2 bezeichnete Belehrung oder Beratung unterblieb"
      o.noticeOrCounselingMissing]

def welfarePreventsDissolution (o : ReplacementObstacles) : Guard :=
  .all [fact welfareBarrierId "Das Kindeswohl würde durch die Aufhebung erheblich gefährdet"
      o.childWelfareSeriouslyThreatened,
    absent welfareBarrierId "Überwiegende Interessen des Annehmenden erfordern die Aufhebung"
      o.overridingAdopterInterestsRequireDissolution]

def overridingInterestsRemoveWelfareBar (o : ReplacementObstacles) : Guard :=
  .all [fact welfareBarrierId "Das Kindeswohl würde durch die Aufhebung erheblich gefährdet"
      o.childWelfareSeriouslyThreatened,
    fact welfareBarrierId "Überwiegende Interessen des Annehmenden erfordern die Aufhebung"
      o.overridingAdopterInterestsRequireDissolution]

inductive PeriodStartKind where
  | capacityAtLeastLimitedRestored | learnedByQualifiedRepresentative | learnedMistakeOrFraud
  | duressEnded | consentAgePeriodEnded | parentLearnedOfAdoptionWithoutConsent
  | separatelyLegallyDetermined | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PeriodStart where
  kind : PeriodStartKind := .unknown
  trigger : RelatedAct := {}
  meetsExactStatutoryOrExpresslyDeterminedStart : Evidence := .unknown
  deriving Repr

inductive PeriodAdjustment where
  | noneRequired | forceMajeure | legallyUnrepresented | both | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PetitionFacts where
  filedAtCourt : RelatedAct := {}
  applicantIsPersonWhoseDeclarationWasMissingOrDefective : Evidence := .unknown
  ageAtFiling : Option Nat := none
  capacityAtFiling : Capacity := .unknown
  actor : Actor := .unknown
  legalRepresentationForThisPetitionVerified : Evidence := .unknown
  notariallyRecorded : Evidence := .unknown
  yearStarts : PeriodStart := {}
  oneYearBoundary : LegalBoundary := {}
  threeYearBoundary : LegalBoundary := {}
  limitationAdjustment : PeriodAdjustment := .unknown
  deadlinesIncludeLegallyApplicableAdjustments : Evidence := .unknown
  deriving Repr

def representativeCanFilePetition (f : DefectCase) (p : PetitionFacts) : Guard :=
  let incapable := KinshipAndParentage.capacityIs minorAndIncapableRepresentationId
    "Betroffene Person ist bei Stellung des Aufhebungsantrags geschäftsunfähig" p.capacityAtFiling [.incapable]
  .any [.all [roleIs f.declaration (· == .child) minorAndIncapableRepresentationId "Aufhebungsantrag für das Kind",
      .any [incapable, .deny (ageAtLeast p.ageAtFiling 14 minorAndIncapableRepresentationId
        "Kind hat bei Antragstellung vierzehn Jahre vollendet")]],
    .all [roleIs f.declaration (· == .adopter) minorAndIncapableRepresentationId "Aufhebungsantrag für den Annehmenden",
      incapable]]

def eligiblePersonFilesPetition (f : DefectCase) (p : PetitionFacts) : Guard :=
  .all [declarationSubject f,
    fact exclusiveStandingId "Aufhebungsantrag betrifft genau die Person, ohne deren wirksamen Antrag oder Einwilligung die Annahme erfolgte"
      p.applicantIsPersonWhoseDeclarationWasMissingOrDefective,
    .any [.all [representativeCanFilePetition f p,
        KinshipAndParentage.actorIs minorAndIncapableRepresentationId "Für diesen Ausnahmefall handelt der gesetzliche Vertreter"
          p.actor .legalRepresentative,
        fact minorAndIncapableRepresentationId "Gesetzlicher Vertreter ist zur Stellung genau dieses Antrags befugt"
          p.legalRepresentationForThisPetitionVerified],
      .all [.deny (representativeCanFilePetition f p),
        KinshipAndParentage.actorIs noOrdinaryProxyId "Betroffene Person stellt den Antrag selbst" p.actor .person,
        KinshipAndParentage.capacityIs limitedCapacityOwnPetitionId
          "Persönliche Antragstellung bei voller oder beschränkter Geschäftsfähigkeit" p.capacityAtFiling [.limited, .capable]]]]

private def groundBelongsToIncapacity (ground : DefectGround) : Bool :=
  ground == .unconsciousness || ground == .temporaryDisturbance ||
    ground == .adopterIncapacity || ground == .childPersonalIncapacityOrAge

private def groundBelongsToMistakeOrFraud (ground : DefectGround) : Bool :=
  ground == .unawareOfAdoption || ground == .unintendedDeclaration ||
    ground == .wrongAdopterOrChild || ground == .fraud

private def periodStartSource (kind : PeriodStartKind) : String :=
  match kind with
  | .capacityAtLeastLimitedRestored | .learnedByQualifiedRepresentative => incapacityClockId
  | .learnedMistakeOrFraud => mistakeFraudClockId
  | .duressEnded => threatClockId
  | .consentAgePeriodEnded => earlyConsentClockId
  | .parentLearnedOfAdoptionWithoutConsent => omittedParentClockId
  | _ => petitionPeriodId

def qualifyingPetitionPeriodStart (f : DefectCase) (p : PetitionFacts) (t : Tick) : Guard :=
  let source := periodStartSource p.yearStarts.kind
  .all [p.yearStarts.trigger.by source "Das konkrete gesetzliche Startereignis der Jahresfrist ist belegt" t,
    fact source "Dieses Ereignis erfüllt die Sondervoraussetzungen für den Beginn der Jahresfrist"
      p.yearStarts.meetsExactStatutoryOrExpresslyDeterminedStart,
    if f.ground == .missingDeclaration || f.ground == .mistakenParentalDispensation then
      chronology f.context.procedure.serviceOfPronouncement.occurs p.yearStarts.trigger.occurs source
        "Kenntnis oder anderer rechtlich bestimmter Fristbeginn folgt der wirksamen Annahme"
    else chronology f.declaration.initialStatement.occurs p.yearStarts.trigger.occurs source
      "Maßgebliches Ereignis für den Fristbeginn folgt der beanstandeten Erklärung",
    match p.yearStarts.kind with
    | .capacityAtLeastLimitedRestored =>
      .check "Erwerb zumindest beschränkter Geschäftsfähigkeit betrifft die Fallgruppe Buchstabe a"
        (groundBelongsToIncapacity f.ground)
    | .learnedByQualifiedRepresentative => .all [
        .check "Kenntnis eines qualifizierten gesetzlichen Vertreters betrifft die Fallgruppe Buchstabe a"
          (groundBelongsToIncapacity f.ground),
        roleIs f.declaration (fun role => role == .adopter || role == .child) source
          "Kenntnisträger vertrat den hier betroffenen Annehmenden oder das hier betroffene Kind"]
    | .learnedMistakeOrFraud =>
      .check "Erklärender hat den im einschlägigen Zweig maßgeblichen Irrtum oder die Täuschung erkannt"
        (groundBelongsToMistakeOrFraud f.ground)
    | .duressEnded =>
      .check "Das Ende der Zwangslage setzt den hierzu einschlägigen Drohungsfall voraus" (f.ground == .unlawfulThreat)
    | .consentAgePeriodEnded =>
      .check "Ablauf der Frist nach § 1747 Absatz 2 Satz 1 betrifft die vorzeitige Einwilligung" (f.ground == .prematureParentConsent)
    | .parentLearnedOfAdoptionWithoutConsent => .all [
        .check "Die Kenntnis betrifft den qualifiziert falsch angenommenen Dispens" (f.ground == .mistakenParentalDispensation),
        roleIs f.declaration (· == .parent) source "Betroffener Elternteil erfährt von der Annahme ohne seine Einwilligung"]
    | .separatelyLegallyDetermined =>
      .check "Ausdrücklich anderweitig bestimmter Fristbeginn betrifft hier das gänzliche Fehlen einer Erklärung" (f.ground == .missingDeclaration)
    | .other => .bottom
    | .unknown => fact source "Maßgebliches Ereignis für den Jahresfristbeginn ist rechtlich offen" .unknown
    | .disputed => fact source "Eingaben zum maßgeblichen Startereignis widersprechen sich" .disputed]

def applicableLimitationAdjustmentsVerified (p : PetitionFacts) : Guard :=
  .all [fact adjustmentsId "Die Beachtung einer Hemmung oder eines späteren frühesten Ablaufs ist fallbezogen rechtlich beurteilt"
      (match p.limitationAdjustment with
        | .noneRequired | .forceMajeure | .legallyUnrepresented | .both => .yes
        | .unknown => .unknown | .disputed => .disputed),
    fact adjustmentsId "Die angegebenen Grenzen berücksichtigen §§ 206 und 210, soweit sie entsprechend anwendbar sind"
      p.deadlinesIncludeLegallyApplicableAdjustments]

private def withinLegalPeriod (b : LegalBoundary) (start : Event) (filingTime : Tick) (label : String) : Guard :=
  .all [AdoptionConsentsAndProcedure.boundaryBelongsTo b start petitionPeriodId label,
    match start.time, b.firstAtOrAfterEnd with
    | some startsAt, some excludedAt =>
      .check s!"Der Antrag liegt im rechtlich bestimmten Zeitraum ab t={startsAt} vor erstem ausgeschlossenen t={excludedAt}"
        (startsAt ≤ filingTime && filingTime < excludedAt)
    | _, _ => fact petitionPeriodId "Rechtlich berechnete Fristgrenzen sind vollständig bestimmt" .unknown]

def petitionWasTimely (f : DefectCase) (p : PetitionFacts) (t : Tick) : Guard :=
  .all [p.filedAtCourt.by petitionPeriodId "Der konkret bezeichnete Aufhebungsantrag liegt beim Familiengericht vor" t,
    applicableLimitationAdjustmentsVerified p,
    match p.filedAtCourt.occurs.time with
    | some filedAt => .all [qualifyingPetitionPeriodStart f p filedAt,
        AdoptionStatusAndName.effectiveAdoption f.context filedAt,
        withinLegalPeriod p.oneYearBoundary p.yearStarts.trigger.occurs filedAt
          "Rechtlich ermittelter Beginn und Ausschlussgrenze der Jahresfrist",
        withinLegalPeriod p.threeYearBoundary f.context.procedure.serviceOfPronouncement.occurs filedAt
          "Rechtlich ermittelter Beginn und Ausschlussgrenze der Frist seit der Annahme"]
    | none => fact petitionPeriodId "Zeitpunkt der Antragstellung ist festgestellt" .unknown]

structure PetitionAssessment where
  defect : DefectCase
  confirmation : ConfirmationFacts := {}
  fraudExceptions : SpecialFraudFacts := {}
  obstacles : ReplacementObstacles := {}
  petition : PetitionFacts := {}
  deriving Repr

def mayDissolveOnPetition (f : PetitionAssessment) (t : Tick) : Guard :=
  .all [allegedDefectEstablished f.defect t, eligiblePersonFilesPetition f.defect f.petition,
    petitionWasTimely f.defect f.petition t,
    fact petitionNotarialId "Gerichtlich eingereichter Aufhebungsantrag ist notariell beurkundet" f.petition.notariallyRecorded,
    .deny (curedByLaterConfirmation f.defect f.confirmation t),
    .deny (curedMistakenParentDispensation f.defect f.confirmation t),
    .deny (excludedFraudGround f.defect f.fraudExceptions),
    .deny (absentConsentCouldBeReplaced f.defect f.obstacles t),
    .deny (welfarePreventsDissolution f.obstacles)]

inductive DissolutionScope where
  | wholeAdoption | oneAdoptingSpouse (person : String) | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def wasJointSpousesAdoption (c : AdoptionContext) (source : String) : Guard :=
  AdoptionStatusAndName.familyForm c (· == .adoptionBySpouses) source
    "Genau das Ehepaar hat dieses Kind gemeinschaftlich angenommen"

private def adoptingSpouseIsNamed (c : AdoptionContext) (spouse : String) : Guard :=
  .check "Betroffener Ehegatte ist einer der konkret bezeichneten Annehmenden"
    (!spouse.isEmpty && (spouse == c.adopter || c.secondParent == some spouse))

def dissolutionScopeQualified (c : AdoptionContext) (s : DissolutionScope) (source : String) : Guard :=
  match s with
  | .wholeAdoption => .top
  | .oneAdoptingSpouse spouse => .all [wasJointSpousesAdoption c source, adoptingSpouseIsNamed c spouse]
  | .unknown => fact source "Umfang der geprüften Aufhebung ist rechtlich bestimmt" .unknown
  | .disputed => fact source "Die geprüften Angaben zum Aufhebungsumfang widersprechen sich" .disputed

structure CarerFacts where
  person : String := ""
  matchesRequiredCarerRole : Evidence := .unknown
  willingToCareAndEducate : Evidence := .unknown
  exerciseWouldContradictChildWelfare : Evidence := .unknown
  deriving Repr

structure OfficeAssessment where
  context : AdoptionContext
  scope : DissolutionScope := .unknown
  childMinorAtDecision : Evidence := .unknown
  severeReasonsMakeDissolutionNecessaryForWelfare : Evidence := .unknown
  biologicalParent : CarerFacts := {}
  remainingAdoptingSpouse : CarerFacts := {}
  aimsToEnableFurtherAdoption : Evidence := .unknown
  deriving Repr

private def suitableCarer (p : CarerFacts) (role : String) : Guard :=
  .all [fact availableCarerId role p.matchesRequiredCarerRole,
    .check "Die zur Verantwortung bereite Person ist eindeutig bezeichnet" !p.person.isEmpty,
    fact availableCarerId "Person ist zur Übernahme der Pflege und Erziehung des Kindes bereit" p.willingToCareAndEducate,
    absent availableCarerId "Die Ausübung der elterlichen Sorge durch diese Person widerspricht dem Kindeswohl"
      p.exerciseWouldContradictChildWelfare]

def qualifyingCarerForOfficeDissolution (f : OfficeAssessment) : Guard :=
  .any [suitableCarer f.biologicalParent "Betroffene Person ist leiblicher Elternteil genau dieses Kindes",
    match f.scope with
    | .oneAdoptingSpouse leaving =>
      .all [wasJointSpousesAdoption f.context partialOfficeId,
        adoptingSpouseIsNamed f.context leaving,
        adoptingSpouseIsNamed f.context f.remainingAdoptingSpouse.person,
        .check "Zur Sorge bereiter Ehegatte ist der verbleibende und nicht der ausscheidende Annehmende"
          (f.remainingAdoptingSpouse.person != leaving),
        suitableCarer f.remainingAdoptingSpouse "Person ist der andere annehmende Ehegatte"]
    | .wholeAdoption => .bottom
    | .unknown => fact availableCarerId "Für die Ehegattenalternative ist die Teilaufhebung bestimmt" .unknown
    | .disputed => fact availableCarerId "Teilaufhebung ist widersprüchlich angegeben" .disputed]

def officeDissolutionMayEnableNewAdoption (f : OfficeAssessment) : Guard :=
  fact reAdoptionId "Das konkrete Aufhebungsverfahren soll eine erneute Annahme des Kindes ermöglichen"
    f.aimsToEnableFurtherAdoption

def mayDissolveOnCourtsOwnMotion (f : OfficeAssessment) (t : Tick) : Guard :=
  .all [AdoptionStatusAndName.effectiveAdoption f.context t,
    fact officeProceedingId "Kind ist im Entscheidungszeitpunkt minderjährig" f.childMinorAtDecision,
    fact officeProceedingId "Aufhebung ist aus schwerwiegenden Gründen zum Wohl des Kindes erforderlich"
      f.severeReasonsMakeDissolutionNecessaryForWelfare,
    dissolutionScopeQualified f.context f.scope partialOfficeId,
    .any [qualifyingCarerForOfficeDissolution f, officeDissolutionMayEnableNewAdoption f]]

inductive JudicialBasis where
  | petition | officeMotion | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DissolutionOrder where
  context : AdoptionContext
  scope : DissolutionScope := .unknown
  basis : JudicialBasis := .unknown
  pronounced : RelatedAct := {}
  finality : RelatedAct := {}
  deriving Repr

def validJudicialBasis (d : DissolutionOrder) : Guard :=
  fact exhaustiveId "Gerichtliche Aufhebung beruht auf dem gesetzlichen Antrags- oder Amtsweg"
    (match d.basis with
      | .petition | .officeMotion => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)

def effectiveJudicialDissolution (d : DissolutionOrder) (t : Tick) : Guard :=
  .all [validJudicialBasis d, dissolutionScopeQualified d.context d.scope partialRelationsId,
    d.pronounced.by prospectiveId "Familiengericht hat dieses Annahmeverhältnis im geprüften Umfang aufgehoben" t,
    d.finality.by prospectiveId "Derselbe gerichtliche Aufhebungsbeschluss ist rechtskräftig" t,
    chronology d.pronounced.occurs d.finality.occurs prospectiveId "Rechtskraft folgt dem gerichtlichen Beschluss",
    match d.pronounced.occurs.time with
    | some orderedAt => AdoptionStatusAndName.effectiveAdoption d.context orderedAt
    | none => fact prospectiveId "Aufhebungsbeschluss und vorangegangene Annahme sind datiert" .unknown]

structure PosthumousDissolutionFacts where
  petitionerRole : ConcernedParty := .unknown
  deathOfPetitioner : RelatedAct := {}
  legallyAttributedOwnPetition : RelatedAct := {}
  deriving Repr

def posthumousDissolutionEquivalentEffects (d : DissolutionOrder) (f : PosthumousDissolutionFacts)
    (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution d t,
    fact posthumousId "Gerichtlich aufgehoben wird auf Antrag der inzwischen verstorbenen Person"
      (match d.basis with | .petition => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
    fact posthumousId "Die Person ist beim eigenen Antrag der Annehmende oder das angenommene Kind"
      (match f.petitionerRole with
        | .adopter | .child => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
    f.deathOfPetitioner.by posthumousId "Der konkret bezeichnete Antragsteller ist gestorben" t,
    f.legallyAttributedOwnPetition.by posthumousId "Gerichtlich gestellt wurde zu Lebzeiten ein rechtlich eigener Antrag genau dieses Betroffenen" t,
    inOrder f.legallyAttributedOwnPetition.occurs f.deathOfPetitioner.occurs posthumousId
      "Eigener Aufhebungsantrag wurde zu Lebzeiten gestellt" true,
    match f.deathOfPetitioner.occurs.time, d.pronounced.occurs.time, d.finality.occurs.time with
    | some death, some pronounced, some finalAt =>
      if pronounced < death && death < finalAt then
        fact posthumousId "Der Beschluss erging vor dem Tod und erlangte erst danach Rechtskraft. Reichweite des Sonderfalls ist hierfür rechtlich zu klären"
          .unknown
      else .check "Der gerichtliche Aufhebungsbeschluss wurde nach dem Tod erlassen" (death < pronounced)
    | _, _, _ => fact posthumousId "Tod, Entscheidungszeitpunkt und Wirksamwerden sind gespeichert" .unknown]

def ordinaryProspectiveDissolutionEffects (d : DissolutionOrder) (f : PosthumousDissolutionFacts) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution d t, .deny (posthumousDissolutionEquivalentEffects d f t)]

inductive KinshipKind where
  | adoptiveLink | originallyExtinguishedBiologicalLink | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DissolutionLinkFacts where
  order : DissolutionOrder
  subject : String
  counterpart : String
  subjectIsAdopteeOrItsDescendant : Evidence := .unknown
  legalLinkKind : KinshipKind := .unknown
  relationToSelectedAdoptingSpouseOrRelatives : Evidence := .unknown
  deriving Repr

private def preciseDissolutionLink (f : DissolutionLinkFacts) (wanted : KinshipKind) (source : String) : Guard :=
  .all [.check "Der geprüfte Verwandtschaftslink gehört zu zwei bezeichneten verschiedenen Personen"
      (!f.subject.isEmpty && !f.counterpart.isEmpty && f.subject != f.counterpart),
    fact source "Der Link betrifft gerade den Angenommenen oder einen seiner Abkömmlinge"
      f.subjectIsAdopteeOrItsDescendant,
    fact source "Der rechtlich maßgebliche Verwandtschaftslink ist nach Zustand vor und nach Annahme eingeordnet"
      (match f.legalLinkKind with
        | .unknown => .unknown | .disputed => .disputed | actual => if actual == wanted then .yes else .no)]

def adoptiveLinkEnds (f : DissolutionLinkFacts) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, preciseDissolutionLink f .adoptiveLink lossOfAdoptiveKinshipId,
    match f.order.scope with
    | .wholeAdoption => .top
    | .oneAdoptingSpouse spouse =>
      fact partialRelationsId s!"Die durch Annahme begründete Verwandtschaft besteht gerade zu {spouse} oder dessen Verwandten"
        f.relationToSelectedAdoptingSpouseOrRelatives
    | .unknown => fact partialRelationsId "Aufhebungsumfang bestimmt die betroffene Linie" .unknown
    | .disputed => fact partialRelationsId "Angaben zur betroffenen Linie widersprechen sich" .disputed]

def fullDissolution (d : DissolutionOrder) (source : String) : Guard :=
  fact source "Das gerichtliche Verfahren hebt das gesamte Annahmeverhältnis auf"
    (match d.scope with
      | .wholeAdoption => .yes | .oneAdoptingSpouse _ => .no | .unknown => .unknown | .disputed => .disputed)

def biologicalKinshipRevives (f : DissolutionLinkFacts) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, fullDissolution f.order partialRelationsId,
    preciseDissolutionLink f .originallyExtinguishedBiologicalLink revivalOfBirthKinshipId]

structure CustodyAfterDissolution where
  order : DissolutionOrder
  exactBiologicalParentAndScope : Evidence := .unknown
  transferWouldContradictWelfare : Evidence := .unknown
  transferredByCourt : RelatedAct := {}
  guardianOrCustodianAppointedByCourt : RelatedAct := {}
  deriving Repr

def courtMustTransferCustody (f : CustodyAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, fullDissolution f.order reassignmentOfCustodyId,
    fact reassignmentOfCustodyId "Geprüft ist die Rückübertragung an die leiblichen Eltern im konkret bezeichneten Sorgebereich"
      f.exactBiologicalParentAndScope,
    absent reassignmentOfCustodyId "Rückübertragung im bezeichneten Umfang widerspricht dem Kindeswohl"
      f.transferWouldContradictWelfare]

def courtMustAppointGuardianOrCustodian (f : CustodyAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, fullDissolution f.order reassignmentOfCustodyId,
    fact reassignmentOfCustodyId "Rückübertragung im bezeichneten Umfang ist geprüft und widerspricht dem Kindeswohl"
      f.transferWouldContradictWelfare]

def custodyActuallyTransferred (f : CustodyAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, fullDissolution f.order reassignmentOfCustodyId,
    fact reassignmentOfCustodyId "Gerichtlicher Sorgeumfang betrifft die bezeichneten leiblichen Eltern"
      f.exactBiologicalParentAndScope,
    f.transferredByCourt.by reassignmentOfCustodyId "Gerichtliche Rückübertragung in diesem Umfang ist im Bezugszeitpunkt wirksam" t,
    inOrder f.order.finality.occurs f.transferredByCourt.occurs reassignmentOfCustodyId
      "Rückübertragung nach § 1764 Absatz 4 wirkt frühestens mit Wirksamkeit der Aufhebung"]

def actualGuardianOrCustodianAppointment (f : CustodyAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, fullDissolution f.order reassignmentOfCustodyId,
    f.guardianOrCustodianAppointedByCourt.by reassignmentOfCustodyId
      "Gericht hat einen Vormund oder Pfleger für genau diesen Sorgebereich wirksam bestellt" t,
    inOrder f.order.finality.occurs f.guardianOrCustodianAppointedByCourt.occurs reassignmentOfCustodyId
      "Bestellung nach § 1764 Absatz 4 wirkt frühestens mit Wirksamkeit der Aufhebung"]

structure NamesAfterDissolution where
  order : DissolutionOrder
  currentBirthName : String
  birthNameAcquiredByAdoption : Evidence := .unknown
  hasBirthNameUnder1757One : Evidence := .unknown
  adoptedBirthNameBecameMarriedName : Evidence := .unknown
  originalBirthName : Option String := none
  childRequestsRetention : RelatedAct := {}
  childApplicationMode : ConfirmationFacts := {}
  legitimateInterestInRetainingBirthName : Evidence := .unknown
  nameRetentionOrderedByCourt : RelatedAct := {}
  spousesJointlyRequestedMarriedNameChange : RelatedAct := {}
  courtChangedMarriedName : RelatedAct := {}
  deriving Repr

private def adoptiveBirthNameFact (f : NamesAfterDissolution) : Guard :=
  .all [.check "Der während der Annahme geführte Geburtsname ist bezeichnet" !f.currentBirthName.isEmpty,
    fact lossOfAdoptiveBirthNameId "Das Kind hat diesen Familiennamen durch die Annahme als Geburtsnamen erworben"
      f.birthNameAcquiredByAdoption]

def partialDissolutionPreservesBirthName (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, adoptiveBirthNameFact f,
    AdoptionStatusAndName.sharedAdoptiveChildStatus f.order.context t,
    fact partialNamePreservedId "Kind führt einen Geburtsnamen unmittelbar nach § 1757 Absatz 1" f.hasBirthNameUnder1757One,
    .deny (fullDissolution f.order partialNamePreservedId)]

private def ancillaryRequestAtOrder (d : DissolutionOrder) (a : RelatedAct) (source label : String) (t : Tick) : Guard :=
  match d.pronounced.occurs.time with
  | some decidedAt => a.by source label (min decidedAt t)
  | none => fact source "Datum des Aufhebungsbeschlusses ist festgestellt" .unknown

private def ancillaryOrderWithDissolution (d : DissolutionOrder) (a : RelatedAct) (source label : String) (t : Tick) : Guard :=
  .all [a.by source label t, match d.pronounced.occurs.time, a.occurs.time with
    | some dissolvedAt, some changedAt => .check "Namensfolge wurde mit der gerichtlichen Aufhebung angeordnet" (dissolvedAt == changedAt)
    | _, _ => fact source "Zeitpunkte der Aufhebung und der zusätzlichen gerichtlichen Namensentscheidung liegen vor" .unknown]

def childAppliedToRetainName (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [ancillaryRequestAtOrder f.order f.childRequestsRetention applicationForNameRetentionId
      "Der zugeordnete Antrag des Kindes auf Namensbeibehaltung liegt spätestens bei der Aufhebungsentscheidung vor" t,
    reservedChildRepresentativeMode f.childApplicationMode applicationForNameRetentionId]

def courtMayOrderRetentionOfBirthName (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [AdoptionStatusAndName.caseParties f.order.context, adoptiveBirthNameFact f, childAppliedToRetainName f t,
    fact nameRetainedByOrderId "Das Kind hat ein berechtigtes Interesse, den durch Annahme erworbenen Familiennamen weiterzuführen"
      f.legitimateInterestInRetainingBirthName]

def birthNameRetainedByCourt (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, courtMayOrderRetentionOfBirthName f t,
    ancillaryOrderWithDissolution f.order f.nameRetentionOrderedByCourt nameRetainedByOrderId
      "Gericht hat die beantragte Beibehaltung des Geburtsnamens angeordnet" t]

def adoptedBirthNameRightLost (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, adoptiveBirthNameFact f,
    .deny (partialDissolutionPreservesBirthName f t), .deny (birthNameRetainedByCourt f t)]

def dissolutionDoesNotDirectlyChangeMarriedName (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [effectiveJudicialDissolution f.order t, adoptiveBirthNameFact f,
    fact marriedNamePreservedId "Durch Annahme erworbener Geburtsname ist zum Ehenamen des Kindes geworden"
      f.adoptedBirthNameBecameMarriedName]

def courtMustChangeMarriedName (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [dissolutionDoesNotDirectlyChangeMarriedName f t,
    ancillaryRequestAtOrder f.order f.spousesJointlyRequestedMarriedNameChange jointlyChangeMarriedNameId
      "Beide Ehegatten haben den gerichtlichen Wechsel des Ehenamens mit der Aufhebung gemeinsam beantragt" t,
    match f.originalBirthName with
    | some name => .check "Der Geburtsname vor der Annahme ist festgestellt" !name.isEmpty
    | none => fact jointlyChangeMarriedNameId "Der Geburtsname des Kindes vor der Annahme ist festgestellt" .unknown]

def marriedNameChangedByCourt (f : NamesAfterDissolution) (t : Tick) : Guard :=
  .all [courtMustChangeMarriedName f t,
    ancillaryOrderWithDissolution f.order f.courtChangedMarriedName jointlyChangeMarriedNameId
      "Gericht hat den früheren Geburtsnamen des Kindes als Ehenamen für beide Ehegatten festgesetzt" t]

inductive MarriedOtherParty where
  | adoptedChild | itsDescendant | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure MarriageDissolutionFacts where
  context : AdoptionContext
  adoptingSpouse : String
  otherSpouse : String
  otherSpouseRole : MarriedOtherParty := .unknown
  descendantRelationVerified : Evidence := .unknown
  marriageConcluded : RelatedAct := {}
  marriageContraryToRelevantMarriageLaw : Evidence := .unknown
  specificAdoptionLinkExistedUntilMarriage : Evidence := .unknown
  deriving Repr

def specificLinkDissolvedByMarriage (f : MarriageDissolutionFacts) (t : Tick) : Guard :=
  .all [.check "Konkrete Personen der Eheschließung sind bestimmt und verschieden"
      (!f.adoptingSpouse.isEmpty && !f.otherSpouse.isEmpty && f.adoptingSpouse != f.otherSpouse),
    .any [.check "Eheschließender ist der Annehmende" (f.context.adopter == f.adoptingSpouse),
      .all [wasJointSpousesAdoption f.context marriageExtinguishesLinkId,
        .check "Eheschließender ist die weitere annehmende Person in dieser Ehe" (f.context.secondParent == some f.adoptingSpouse)]],
    (match f.otherSpouseRole with
      | .adoptedChild => .check "Andere Person ist das angenommene Kind" (f.otherSpouse == f.context.child)
      | .itsDescendant => .all [.check "Abkömmling ist vom unmittelbar Angenommenen verschieden" (f.otherSpouse != f.context.child),
          fact marriageExtinguishesLinkId "Andere Person ist Abkömmling gerade des Angenommenen" f.descendantRelationVerified]
      | .other => .bottom
      | .unknown => fact marriageExtinguishesLinkId "Eheschließende Person ist als Angenommene oder Abkömmling identifiziert" .unknown
      | .disputed => fact marriageExtinguishesLinkId "Rolle der eheschließenden Person ist widersprüchlich eingegeben" .disputed),
    f.marriageConcluded.by marriageExtinguishesLinkId "Die bezeichneten Personen haben tatsächlich die Ehe geschlossen" t,
    fact marriageExtinguishesLinkId "Die Eheschließung erfolgte den für dieses Paar einschlägigen eherechtlichen Vorschriften zuwider"
      f.marriageContraryToRelevantMarriageLaw,
    fact marriageExtinguishesLinkId "Genau das zwischen den Ehepartnern durch die Annahme begründete Verhältnis bestand bis zur Eheschließung"
      f.specificAdoptionLinkExistedUntilMarriage,
    match f.marriageConcluded.occurs.time with
    | some marriedAt => AdoptionStatusAndName.effectiveAdoption f.context marriedAt
    | none => fact marriageExtinguishesLinkId "Gesetzlicher Zeitpunkt der Eheschließung ist festgestellt" .unknown]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

private def legislativeDefectSource (g : DefectGround) : String :=
  if groundBelongsToIncapacity g then incapacityId
  else match g with
    | .unawareOfAdoption | .unintendedDeclaration | .wrongAdopterOrChild => mistakeId
    | .fraud => fraudId
    | .unlawfulThreat => threatId
    | .prematureParentConsent => earlyConsentId
    | .mistakenParentalDispensation => falseDispensationId
    | _ => petitionMissingId

def petitionBranches (f : PetitionAssessment) (t : Tick) : List (Branch String) :=
  let person := f.defect.declaration.concernedPerson
  let p := f.petition
  let clockSource := periodStartSource p.yearStarts.kind
  let groundSource := legislativeDefectSource f.defect.ground
  let requestedAt := p.filedAtCourt.occurs.time
  [branch person "defect-supports-dissolution-petition-ground" ([petitionMissingId, groundSource].eraseDups)
      "Der genau bezeichnete fehlende oder unwirksame rechtlich notwendige Erklärungsbeitrag erfüllt einen Aufhebungsgrund."
      (allegedDefectEstablished f.defect t),
    branch person "declaration-defective-under-specific-ground" [defectiveDeclarationOnlyId, groundSource]
      "Antrag oder Einwilligung leidet an dem konkret bezeichneten gesetzlichen Erklärungsfehler."
      (defectOfDeclaration f.defect) f.defect.declaration.initialStatement.occurs.time,
    branch person "later-confirmation-bars-dissolution-for-specific-defect" [curingActId, curingActFormId]
      "Die nach dem gesetzlichen Ereignis rechtlich wirksam nachgeholte oder bestätigende Erklärung sperrt diesen Aufhebungsgrund."
      (curedByLaterConfirmation f.defect f.confirmation t) f.confirmation.conductOccurred.occurs.time,
    branch person "fraud-ground-excluded" [fraudExceptionsId]
      "Für den geltend gemachten Täuschungsgrund greift einer der besonderen Ausschlüsse."
      (excludedFraudGround f.defect f.fraudExceptions),
    branch person "parent-confirmed-after-wrong-dispensation" [falseDispensationId, falseDispensationFormId]
      "Nach der zu Unrecht angenommenen Entbehrlichkeit hat gerade dieser Elternteil die erforderliche spätere Erklärung wirksam abgegeben."
      (curedMistakenParentDispensation f.defect f.confirmation t) f.confirmation.conductOccurred.occurs.time,
    branch person "consent-replaceability-bars-dissolution" [consentReplaceabilityId]
      "Die erforderliche Einwilligung hätte beim Annahmeausspruch ersetzt werden können oder kann es im Aufhebungsentscheidungszeitpunkt."
      (absentConsentCouldBeReplaced f.defect f.obstacles t),
    branch person "missing-notice-counseling-does-not-remove-replaceability-bar" [noticeAndCounselExceptionId]
      "Ausbleibende Belehrung oder Beratung nach § 1748 Absatz 2 hindert die bezeichnete Aufhebungssperre nicht."
      (missingCounselingDoesNotRemoveBar f.defect f.obstacles t),
    branch person "welfare-bars-dissolution" [welfareBarrierId]
      "Die erhebliche Kindeswohlgefährdung schließt die Aufhebung im geprüften Zweig aus."
      (welfarePreventsDissolution f.obstacles),
    branch person "adopter-interests-remove-welfare-bar" [welfareBarrierId]
      "Die gesetzliche Gegenausnahme setzt überwiegende, die Aufhebung erfordernde Interessen des Annehmenden voraus und greift hier."
      (overridingInterestsRemoveWelfareBar f.obstacles),
    branch person "exclusive-petitioner-properly-acts" [exclusiveStandingId, noOrdinaryProxyId]
      "Nur die von dem fehlenden oder unwirksamen Erklärungsbeitrag betroffene berechtigte Person stellt den qualifizierten Aufhebungsantrag."
      (.all [p.filedAtCourt.by exclusiveStandingId "Ein Aufhebungsantrag liegt vor" t, eligiblePersonFilesPetition f.defect p])
      requestedAt,
    branch person "exceptional-legal-representative-files" [minorAndIncapableRepresentationId]
      "Der Antrag durch den gesetzlichen Vertreter fällt unter die ausdrücklich geregelte Vertretungsausnahme."
      (.all [p.filedAtCourt.by minorAndIncapableRepresentationId "Ein Aufhebungsantrag liegt vor" t, eligiblePersonFilesPetition f.defect p,
        KinshipAndParentage.actorIs minorAndIncapableRepresentationId "Gesetzlicher Vertreter hat erklärt" p.actor .legalRepresentative])
      requestedAt,
    branch person "limited-capacity-petitioner-needs-no-approval" [limitedCapacityOwnPetitionId]
      "Für diesen persönlich gestellten Antrag wird bei beschränkter Geschäftsfähigkeit keine Zustimmung des gesetzlichen Vertreters verlangt."
      (.all [p.filedAtCourt.by limitedCapacityOwnPetitionId "Ein Aufhebungsantrag liegt vor" t, eligiblePersonFilesPetition f.defect p,
        KinshipAndParentage.actorIs limitedCapacityOwnPetitionId "Antragsteller hat persönlich erklärt" p.actor .person,
        KinshipAndParentage.capacityIs limitedCapacityOwnPetitionId "Antragsteller ist beschränkt geschäftsfähig" p.capacityAtFiling [.limited]])
      requestedAt,
    branch person "statutory-event-starts-petition-period" [clockSource]
      "Der konkret bezeichnete gesetzliche oder rechtlich gesondert bestätigte Beginn der Jahresfrist ist belegt."
      (qualifyingPetitionPeriodStart f.defect p t) p.yearStarts.trigger.occurs.time,
    branch person "petition-filed-in-both-deadlines" [petitionPeriodId]
      "Der Aufhebungsantrag ging innerhalb beider rechtlich bestimmten Fristen beim Familiengericht ein."
      (petitionWasTimely f.defect p t) requestedAt,
    branch person "limitation-adjustments-legally-checked" [adjustmentsId]
      "Die rechtlich bestimmten Grenzen berücksichtigen die entsprechende Anwendung von §§ 206 und 210."
      (applicableLimitationAdjustmentsVerified p),
    branch person "petition-notarially-recorded" [petitionNotarialId]
      "Der beim Familiengericht eingereichte Aufhebungsantrag ist notariell beurkundet."
      (.all [p.filedAtCourt.by petitionNotarialId "Ein Aufhebungsantrag liegt vor" t,
        fact petitionNotarialId "Notarielle Beurkundung des konkreten Aufhebungsantrags ist belegt" p.notariallyRecorded])
      requestedAt,
    branch person "court-may-dissolve-on-qualified-petition" [exhaustiveId, petitionMissingId]
      "Nach Prüfung des konkreten Grundes, der Antragstellung, der Zeitgrenzen und der Hindernisse darf das Gericht die Aufhebung aussprechen."
      (mayDissolveOnPetition f t)]

def officeBranches (f : OfficeAssessment) (t : Tick) : List (Branch String) :=
  [branch f.context.child "court-may-dissolve-on-its-own-motion" [exhaustiveId, officeProceedingId]
      "Das Gericht darf die Annahme während der Minderjährigkeit im geprüften Umfang von Amts wegen aufheben."
      (mayDissolveOnCourtsOwnMotion f t),
    branch f.context.child "partial-dissolution-with-one-adopting-spouse" [partialOfficeId]
      "Bei der gemeinschaftlichen Annahme durch ein Ehepaar umfasst die gerichtliche Befugnis auch die bezeichnete Teilaufhebung."
      (.all [mayDissolveOnCourtsOwnMotion f t,
        fact partialOfficeId "Der geprüfte Beschluss würde nur einen der beiden annehmenden Ehegatten betreffen"
          (match f.scope with | .oneAdoptingSpouse _ => .yes | .wholeAdoption => .no | .unknown => .unknown | .disputed => .disputed)]),
    branch f.context.child "qualified-carer-supports-ex-officio-dissolution" [availableCarerId]
      "Ein zulässiger leiblicher Elternteil oder beim gesetzlich vorgesehenen Teilfall der übrige Ehegatte ist zur Betreuung bereit und dem Kindeswohl steht die Sorgeausübung nicht entgegen."
      (.all [AdoptionStatusAndName.effectiveAdoption f.context t, qualifyingCarerForOfficeDissolution f]),
    branch f.context.child "new-adoption-purpose-supports-ex-officio-dissolution" [reAdoptionId]
      "Die beabsichtigte Aufhebung soll eine erneute Annahme ermöglichen."
      (.all [AdoptionStatusAndName.effectiveAdoption f.context t, officeDissolutionMayEnableNewAdoption f])]

def orderBranches (d : DissolutionOrder) (f : PosthumousDissolutionFacts) (t : Tick) : List (Branch String) :=
  [branch d.context.child "judicial-dissolution-effective" [prospectiveId, exhaustiveId]
      "Die gerichtlich ausgesprochene Aufhebung ist tatsächlich mit ihrer Rechtskraft wirksam geworden."
      (effectiveJudicialDissolution d t) d.finality.occurs.time,
    branch d.context.child "ordinary-judicial-dissolution-prospective" [prospectiveId]
      "Die Aufhebung entfaltet in diesem regulären Zweig nur für die Zukunft Wirkung."
      (ordinaryProspectiveDissolutionEffects d f t) d.finality.occurs.time,
    branch d.context.child "posthumous-dissolution-equivalent-effects" [posthumousId]
      "Die auf eigenen Antrag nach dem Tod ausgesprochene Aufhebung hat in diesem gesetzlichen Sonderfall die gleichen Wirkungen wie vor dem Tod."
      (posthumousDissolutionEquivalentEffects d f t) d.finality.occurs.time]

def linkBranches (f : DissolutionLinkFacts) (t : Tick) : List (Branch String) :=
  let subject := f.subject ++ " zu " ++ f.counterpart
  [branch subject "adoptive-kinship-and-derived-rights-end" [lossOfAdoptiveKinshipId, partialRelationsId]
      "Der genau bezeichnete durch die Annahme geschaffene Link und seine Rechte und Pflichten erlöschen im Umfang der Aufhebung."
      (adoptiveLinkEnds f t) f.order.finality.occurs.time,
    branch subject "prior-biological-kinship-revives-except-custody" [revivalOfBirthKinshipId]
      "Der frühere biologische Verwandtschaftslink und seine Rechte und Pflichten leben wieder auf. Die elterliche Sorge bedarf einer gerichtlichen Entscheidung."
      (biologicalKinshipRevives f t) f.order.finality.occurs.time,
    branch subject "partial-dissolution-does-not-revive-biological-line" [partialRelationsId]
      "Die Aufhebung gegenüber nur einem annehmenden Ehegatten lässt die frühere biologische Linie nicht nach § 1764 Absatz 3 wiederaufleben."
      (.all [effectiveJudicialDissolution f.order t, .deny (fullDissolution f.order partialRelationsId),
        preciseDissolutionLink f .originallyExtinguishedBiologicalLink revivalOfBirthKinshipId])
      f.order.finality.occurs.time]

def custodyBranches (f : CustodyAfterDissolution) (t : Tick) : List (Branch String) :=
  let subject := f.order.context.child
  [branch subject "court-must-transfer-custody-after-dissolution" [reassignmentOfCustodyId]
      "Gericht muss die Sorge im geprüften Umfang auf die leiblichen Eltern übertragen."
      (courtMustTransferCustody f t),
    branch subject "court-must-appoint-guardian-or-custodian" [reassignmentOfCustodyId]
      "Gericht muss im bezeichneten Umfang einen Vormund oder Pfleger bestellen."
      (courtMustAppointGuardianOrCustodian f t),
    branch subject "custody-transfer-established-after-dissolution" [reassignmentOfCustodyId]
      "Gerichtliche Rückübertragung der Sorge ist im geprüften Umfang wirksam."
      (custodyActuallyTransferred f t) f.transferredByCourt.occurs.time,
    branch subject "guardian-or-custodian-appointment-established" [reassignmentOfCustodyId]
      "Eine gerichtliche Bestellung des Vormunds oder Pflegers ist für diesen Bereich wirksam."
      (actualGuardianOrCustodianAppointment f t) f.guardianOrCustodianAppointedByCourt.occurs.time]

def nameBranches (f : NamesAfterDissolution) (t : Tick) : List (Branch String) :=
  let child := f.order.context.child
  let old := f.originalBirthName.getD "der rechtlich noch zu bestimmende Geburtsname"
  [branch child "adoptive-birth-name-right-lost" [lossOfAdoptiveBirthNameId, partialNamePreservedId]
      s!"Das Recht, {f.currentBirthName} als den bei der Annahme erworbenen Geburtsnamen weiterzuführen, erlischt."
      (adoptedBirthNameRightLost f t) f.order.finality.occurs.time,
    branch child "partial-dissolution-preserves-qualified-birth-name" [partialNamePreservedId]
      "Die Teilaufhebung lässt den im gesetzlich bezeichneten Zweig gebildeten Geburtsnamen bestehen."
      (partialDissolutionPreservesBirthName f t) f.order.finality.occurs.time,
    branch child "adoptive-name-as-married-name-unaffected-by-dissolution" [marriedNamePreservedId]
      "Die Wirkung der Aufhebung auf den Geburtsnamen erfasst den inzwischen daraus gebildeten Ehenamen nicht."
      (dissolutionDoesNotDirectlyChangeMarriedName f t) f.order.finality.occurs.time,
    branch child "mode-of-child-retention-request-established" [applicationForNameRetentionId]
      "Der Antrag des Kindes auf Namensbeibehaltung ist in der entsprechend geltenden Erklärungs- oder Vertretungsform gestellt."
      (childAppliedToRetainName f t) f.childRequestsRetention.occurs.time,
    branch child "court-may-order-retention-of-adoptive-birth-name" [nameRetainedByOrderId]
      "Der qualifizierte Antrag und das berechtigte Interesse tragen die gerichtliche Befugnis zur Namensbeibehaltung."
      (courtMayOrderRetentionOfBirthName f t),
    branch child "court-ordered-retention-of-adoptive-birth-name" [nameRetainedByOrderId]
      s!"Das Gericht hat mit der Aufhebung die Weiterführung des durch Annahme erworbenen Namens {f.currentBirthName} angeordnet."
      (birthNameRetainedByCourt f t) f.order.finality.occurs.time,
    branch child "court-must-change-married-name-on-joint-request" [jointlyChangeMarriedNameId]
      s!"Auf gemeinsamen Antrag muss das Gericht den Geburtsnamen vor der Annahme, {old}, als Ehenamen bestimmen."
      (courtMustChangeMarriedName f t),
    branch child "married-name-changed-by-ancillary-court-order" [jointlyChangeMarriedNameId]
      s!"Der besondere gerichtliche Beschluss bestimmt {old} als Ehenamen."
      (marriedNameChangedByCourt f t) f.order.finality.occurs.time]

def marriageEffectBranches (f : MarriageDissolutionFacts) (t : Tick) : List (Branch String) :=
  let subject := f.adoptingSpouse ++ " zu " ++ f.otherSpouse
  [branch subject "opposed-marriage-dissolves-specific-adoptive-link" [marriageExtinguishesLinkId]
      "Mit der Eheschließung erlischt genau das durch die Annahme zwischen den Eheschließenden begründete Rechtsverhältnis."
      (specificLinkDissolvedByMarriage f t) f.marriageConcluded.occurs.time,
    branch subject "excluded-general-dissolution-and-name-effects-on-marriage" [marriageNoGeneralEffectsId]
      "Für diese Aufhebung kraft Eheschließung greifen die Rechtsfolgen der §§ 1764 und 1765 nicht."
      (specificLinkDissolvedByMarriage f t) f.marriageConcluded.occurs.time]

private def verifiedAct (t : Tick) : RelatedAct := ⟨Event.known t, .yes⟩
private def absentAct : RelatedAct := ⟨{ occurred := .no }, .no⟩
private def legalEnd (start excluded : Tick) : LegalBoundary := ⟨some start, some excluded, .yes⟩

private def adopted : AdoptionContext := {
  child := "K", adopter := "A", subjectToMinorAdoptionRules := .yes, form := .otherSoleAdoption,
  procedure := {
    courtPronouncement := verifiedAct 20, serviceOfPronouncement := verifiedAct 25,
    adopterDied := absentAct, serviceRecipient := .adopter } }

private def joint : AdoptionContext := { adopted with form := .adoptionBySpouses, secondParent := some "B" }

private def earlierParent : OriginalDeclarationFacts := {
  concernedPerson := "P", role := .parent, necessaryDeclarationForThisAdoption := .yes,
  initialStatement := verifiedAct 10, legalCapacityAtStatement := .capable, personallyDeclared := .yes,
  knewTheSubjectWasAdoption := .yes, intendedThatApplicationOrConsent := .yes,
  declarationOmitted := .no }

private def earlierChild : OriginalDeclarationFacts := {
  earlierParent with
  concernedPerson := "K", role := .child, legalCapacityAtStatement := .limited,
  completedChildAgeAtStatement := some 13 }

private def earlierAdopter : OriginalDeclarationFacts := {
  earlierParent with concernedPerson := "A", role := .adopter }

private def fraudulent : DefectCase := {
  context := adopted, ground := .fraud, declaration := {
    earlierParent with fraudulentDeceptionAboutEssentialCircumstances := .yes, declarationCausedByFraud := .yes } }

private def allegedThreat : DefectCase := {
  fraudulent with ground := .unlawfulThreat, declaration := {
    earlierParent with threatLegallyUnlawful := .yes, declarationCausedByThreat := .yes } }

private def premature : DefectCase := {
  fraudulent with ground := .prematureParentConsent, declaration := {
    earlierParent with consentBeforeEightWeeks := .yes, statutoryEarlyConsentAllowed := .no } }

private def wrongDispenser : DefectCase := {
  fraudulent with
  ground := .mistakenParentalDispensation, declaration := {
    earlierParent with
    initialStatement := absentAct, treatedParentAsPermanentlyUnavailable := .no, treatedParentAsPermanentlyUnlocatable := .yes,
    statutoryDispensationWasMistaken := .yes, declarationOmitted := .yes } }

private def missingAdopterRequest : DefectCase := {
  fraudulent with ground := .missingDeclaration, declaration := {
    earlierAdopter with initialStatement := absentAct, declarationOmitted := .yes } }

private def childTooYoung : DefectCase :=
  { fraudulent with ground := .childPersonalIncapacityOrAge, declaration := earlierChild }

private def noConfirmation : ConfirmationFacts :=
  { changeOccurred := absentAct, conductOccurred := absentAct, conduct := .other }

private def confirmed : ConfirmationFacts := {
  qualifyingChange := .discoveredMistake, changeOccurred := verifiedAct 28,
  conduct := .suppliesDeclaration, conductOccurred := verifiedAct 34, capacityAtConduct := .limited, actor := .person }

private def exemptFraud : SpecialFraudFacts := {
  concernedAdopterOrChildFinancialCircumstances := .no, deceiverEligibleToApply := .no, deceiverEligibleToConsent := .yes,
  deceiverAuthorizedToMediate := .no, eligiblePersonKnewOfFraud := .no }

private def unblocked : ReplacementObstacles := {
  replaceabilityAtAdoptionPronouncement := .no, replaceabilityAtPetitionDecision := .no,
  noticeOrCounselingMissing := .no, childWelfareSeriouslyThreatened := .no, overridingAdopterInterestsRequireDissolution := .no }

private def requested : PetitionFacts := {
  filedAtCourt := verifiedAct 32, applicantIsPersonWhoseDeclarationWasMissingOrDefective := .yes,
  ageAtFiling := some 27, capacityAtFiling := .limited, actor := .person,
  legalRepresentationForThisPetitionVerified := .no, notariallyRecorded := .yes,
  yearStarts := ⟨.learnedMistakeOrFraud, verifiedAct 28, .yes⟩,
  oneYearBoundary := legalEnd 28 42, threeYearBoundary := legalEnd 25 61,
  limitationAdjustment := .noneRequired, deadlinesIncludeLegallyApplicableAdjustments := .yes }

private def challenge : PetitionAssessment := ⟨fraudulent, noConfirmation, exemptFraud, unblocked, requested⟩

private def missingRequestChallenge : PetitionAssessment := {
  challenge with defect := missingAdopterRequest, petition := {
    requested with yearStarts := ⟨.separatelyLegallyDetermined, verifiedAct 28, .yes⟩ } }

private def unavailabilityChallenge : PetitionAssessment := {
  challenge with defect := wrongDispenser, petition := {
    requested with yearStarts := ⟨.parentLearnedOfAdoptionWithoutConsent, verifiedAct 28, .yes⟩ } }

private def onOwnMotion : OfficeAssessment := {
  context := adopted, scope := .wholeAdoption, childMinorAtDecision := .yes,
  severeReasonsMakeDissolutionNecessaryForWelfare := .yes,
  biologicalParent := ⟨"P", .yes, .yes, .no⟩, aimsToEnableFurtherAdoption := .no }

private def partialMotion : OfficeAssessment := {
  onOwnMotion with
  context := joint, scope := .oneAdoptingSpouse "A",
  biologicalParent := ⟨"P", .yes, .no, .no⟩, remainingAdoptingSpouse := ⟨"B", .yes, .yes, .no⟩ }

private def dissolved : DissolutionOrder := {
  context := adopted, scope := .wholeAdoption, basis := .petition,
  pronounced := verifiedAct 42, finality := verifiedAct 45 }

private def partialOrder : DissolutionOrder :=
  { dissolved with context := joint, scope := .oneAdoptingSpouse "A", basis := .officeMotion }

private def deceasedRequest : PosthumousDissolutionFacts := {
  petitionerRole := .adopter, deathOfPetitioner := verifiedAct 40, legallyAttributedOwnPetition := verifiedAct 34 }

private def noPosthumousRequest : PosthumousDissolutionFacts := { deathOfPetitioner := absentAct }

private def deceasedOrder : DissolutionOrder :=
  { dissolved with context := { adopted with procedure := { adopted.procedure with adopterDied := verifiedAct 40 } } }

private def adoptiveLink : DissolutionLinkFacts := {
  order := dissolved, subject := "K", counterpart := "R", subjectIsAdopteeOrItsDescendant := .yes,
  legalLinkKind := .adoptiveLink, relationToSelectedAdoptingSpouseOrRelatives := .yes }

private def bloodLink : DissolutionLinkFacts :=
  { adoptiveLink with counterpart := "P", legalLinkKind := .originallyExtinguishedBiologicalLink }

private def restoredCare : CustodyAfterDissolution := {
  order := dissolved, exactBiologicalParentAndScope := .yes, transferWouldContradictWelfare := .no,
  transferredByCourt := verifiedAct 48, guardianOrCustodianAppointedByCourt := absentAct }

private def names : NamesAfterDissolution := {
  order := dissolved, currentBirthName := "Nord", birthNameAcquiredByAdoption := .yes,
  hasBirthNameUnder1757One := .yes, adoptedBirthNameBecameMarriedName := .no, originalBirthName := some "West",
  childRequestsRetention := absentAct, legitimateInterestInRetainingBirthName := .no,
  nameRetentionOrderedByCourt := absentAct, spousesJointlyRequestedMarriedNameChange := absentAct, courtChangedMarriedName := absentAct }

private def retainedName : NamesAfterDissolution := {
  names with
  childRequestsRetention := verifiedAct 38,
  childApplicationMode := {
    ageAtConduct := some 15, capacityAtConduct := .limited, actor := .person,
    statutoryRepresentativeApproved := .yes },
  legitimateInterestInRetainingBirthName := .yes, nameRetentionOrderedByCourt := verifiedAct 42 }

private def marriedName : NamesAfterDissolution :=
  { names with adoptedBirthNameBecameMarriedName := .yes }

private def jointlyAskedName : NamesAfterDissolution := {
  marriedName with spousesJointlyRequestedMarriedNameChange := verifiedAct 36, courtChangedMarriedName := verifiedAct 42 }

private def opposingMarriage : MarriageDissolutionFacts := {
  context := adopted, adoptingSpouse := "A", otherSpouse := "K", otherSpouseRole := .adoptedChild,
  marriageConcluded := verifiedAct 40, marriageContraryToRelevantMarriageLaw := .yes,
  specificAdoptionLinkExistedUntilMarriage := .yes }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def unresolved (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (unresolved g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem distinctDeclarationDefectsAndRoles :
    yes (allegedDefectEstablished missingAdopterRequest 40) ∧
    no (allegedDefectEstablished { missingAdopterRequest with declaration := { missingAdopterRequest.declaration with role := .spouse } } 40) ∧
    yes (defectOfDeclaration { fraudulent with ground := .unconsciousness, declaration := { earlierParent with personWasUnconscious := .yes } }) ∧
    yes (defectOfDeclaration { fraudulent with ground := .temporaryDisturbance, declaration := { earlierParent with qualifyingTemporaryDisturbance := .yes } }) ∧
    yes (defectOfDeclaration { fraudulent with ground := .adopterIncapacity, declaration := { earlierAdopter with legalCapacityAtStatement := .incapable } }) ∧
    no (defectOfDeclaration { fraudulent with ground := .adopterIncapacity, declaration := { earlierParent with legalCapacityAtStatement := .incapable } }) ∧
    yes (defectOfDeclaration childTooYoung) ∧
    no (defectOfDeclaration { childTooYoung with declaration := { earlierChild with concernedPerson := "F" } }) ∧
    no (defectOfDeclaration { childTooYoung with declaration := { earlierChild with personallyDeclared := .no } }) ∧
    yes (defectOfDeclaration { fraudulent with ground := .unawareOfAdoption, declaration := { earlierParent with knewTheSubjectWasAdoption := .no } }) ∧
    yes (defectOfDeclaration { fraudulent with ground := .unintendedDeclaration, declaration := { earlierParent with intendedThatApplicationOrConsent := .no } }) ∧
    no (defectOfDeclaration { fraudulent with ground := .wrongAdopterOrChild, declaration := { earlierParent with mistakenAboutIdentityOfOther := .yes } }) ∧
    yes (defectOfDeclaration { fraudulent with ground := .wrongAdopterOrChild, declaration := { earlierAdopter with mistakenAboutIdentityOfOther := .yes } }) ∧
    no (defectOfDeclaration { fraudulent with declaration := { fraudulent.declaration with declarationCausedByFraud := .no } }) ∧
    yes (defectOfDeclaration allegedThreat) ∧
    yes (defectOfDeclaration premature) ∧
    no (defectOfDeclaration { premature with declaration := { premature.declaration with statutoryEarlyConsentAllowed := .yes } }) := by decide

theorem confirmationAndFraudExclusionsRequireTheRightFacts :
    yes (mayDissolveOnPetition challenge 40) ∧
    yes (curedByLaterConfirmation fraudulent confirmed 40) ∧
    no (curedByLaterConfirmation fraudulent { confirmed with conductOccurred := verifiedAct 21 } 40) ∧
    no (curedByLaterConfirmation fraudulent { confirmed with actor := .legalRepresentative } 40) ∧
    no (mayDissolveOnPetition { challenge with confirmation := confirmed } 40) ∧
    yes (excludedFraudGround fraudulent { exemptFraud with concernedAdopterOrChildFinancialCircumstances := .yes }) ∧
    yes (excludedFraudGround fraudulent { exemptFraud with deceiverEligibleToConsent := .no }) ∧
    no (excludedFraudGround fraudulent { exemptFraud with deceiverEligibleToConsent := .no, eligiblePersonKnewOfFraud := .yes }) ∧
    yes (curedMistakenParentDispensation wrongDispenser confirmed 40) ∧
    no (curedMistakenParentDispensation wrongDispenser { confirmed with actor := .legalRepresentative } 40) ∧
    no (mayDissolveOnPetition { unavailabilityChallenge with confirmation := confirmed } 40) := by decide

theorem replacementAndWelfareAreDistinctDissolutionBars :
    yes (absentConsentCouldBeReplaced fraudulent { unblocked with replaceabilityAtAdoptionPronouncement := .yes } 40) ∧
    yes (missingCounselingDoesNotRemoveBar fraudulent {
      unblocked with replaceabilityAtAdoptionPronouncement := .yes, noticeOrCounselingMissing := .yes } 40) ∧
    yes (absentConsentCouldBeReplaced fraudulent {
      unblocked with replaceabilityAtPetitionDecision := .yes, petitionDecisionSnapshot := some 40 } 40) ∧
    unresolved (absentConsentCouldBeReplaced fraudulent {
      unblocked with replaceabilityAtPetitionDecision := .yes, petitionDecisionSnapshot := some 41 } 40) ∧
    no (absentConsentCouldBeReplaced missingAdopterRequest { unblocked with replaceabilityAtAdoptionPronouncement := .yes } 40) ∧
    no (mayDissolveOnPetition { challenge with obstacles := { unblocked with childWelfareSeriouslyThreatened := .yes } } 40) ∧
    yes (mayDissolveOnPetition { challenge with obstacles := {
      unblocked with childWelfareSeriouslyThreatened := .yes, overridingAdopterInterestsRequireDissolution := .yes } } 40) := by decide

theorem petitionerAndRepresentativeAreQualifiedPerRole :
    yes (eligiblePersonFilesPetition fraudulent requested) ∧
    no (eligiblePersonFilesPetition fraudulent { requested with applicantIsPersonWhoseDeclarationWasMissingOrDefective := .no }) ∧
    no (eligiblePersonFilesPetition fraudulent { requested with actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes }) ∧
    yes (eligiblePersonFilesPetition childTooYoung { requested with
      ageAtFiling := some 13, actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes }) ∧
    no (eligiblePersonFilesPetition { childTooYoung with declaration := { earlierChild with concernedPerson := "F" } } {
      requested with ageAtFiling := some 13, actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes }) ∧
    no (eligiblePersonFilesPetition childTooYoung { requested with ageAtFiling := some 13, actor := .person }) ∧
    yes (eligiblePersonFilesPetition childTooYoung { requested with ageAtFiling := some 14, actor := .person }) ∧
    yes (eligiblePersonFilesPetition missingAdopterRequest { requested with
      capacityAtFiling := .incapable, actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes }) ∧
    no (mayDissolveOnPetition { challenge with petition := { requested with notariallyRecorded := .no } } 40) := by decide

theorem deadlinesRequireTheirStatutoryAnchorAndBothLimits :
    yes (petitionWasTimely fraudulent requested 40) ∧
    no (petitionWasTimely fraudulent { requested with filedAtCourt := verifiedAct 42 } 42) ∧
    no (petitionWasTimely fraudulent { requested with
      filedAtCourt := verifiedAct 40, threeYearBoundary := legalEnd 25 40 } 40) ∧
    unresolved (petitionWasTimely fraudulent { requested with oneYearBoundary := legalEnd 27 42 } 40) ∧
    unresolved (petitionWasTimely fraudulent { requested with deadlinesIncludeLegallyApplicableAdjustments := .unknown } 40) ∧
    no (qualifyingPetitionPeriodStart fraudulent { requested with yearStarts := ⟨.duressEnded, verifiedAct 28, .yes⟩ } 40) ∧
    yes (qualifyingPetitionPeriodStart allegedThreat { requested with yearStarts := ⟨.duressEnded, verifiedAct 28, .yes⟩ } 40) ∧
    yes (qualifyingPetitionPeriodStart premature { requested with yearStarts := ⟨.consentAgePeriodEnded, verifiedAct 28, .yes⟩ } 40) ∧
    yes (qualifyingPetitionPeriodStart wrongDispenser unavailabilityChallenge.petition 40) ∧
    yes (qualifyingPetitionPeriodStart childTooYoung { requested with yearStarts := ⟨.learnedByQualifiedRepresentative, verifiedAct 28, .yes⟩ } 40) ∧
    yes (qualifyingPetitionPeriodStart childTooYoung { requested with yearStarts := ⟨.capacityAtLeastLimitedRestored, verifiedAct 28, .yes⟩ } 40) ∧
    unresolved (qualifyingPetitionPeriodStart missingAdopterRequest { requested with yearStarts := {} } 40) ∧
    yes (mayDissolveOnPetition missingRequestChallenge 40) := by decide

theorem exOfficioRoutesRequireMinorityAndOneStatutoryAlternative :
    yes (mayDissolveOnCourtsOwnMotion onOwnMotion 40) ∧
    no (mayDissolveOnCourtsOwnMotion { onOwnMotion with childMinorAtDecision := .no } 40) ∧
    yes (mayDissolveOnCourtsOwnMotion partialMotion 40) ∧
    no (mayDissolveOnCourtsOwnMotion { partialMotion with context := adopted } 40) ∧
    no (mayDissolveOnCourtsOwnMotion { partialMotion with remainingAdoptingSpouse := ⟨"A", .yes, .yes, .no⟩ } 40) ∧
    no (mayDissolveOnCourtsOwnMotion { onOwnMotion with biologicalParent := ⟨"P", .yes, .yes, .yes⟩ } 40) ∧
    yes (mayDissolveOnCourtsOwnMotion { onOwnMotion with
      biologicalParent := ⟨"P", .yes, .no, .no⟩, aimsToEnableFurtherAdoption := .yes } 40) := by decide

theorem judicialEffectsAreTimedAndSelective :
    no (effectiveJudicialDissolution dissolved 44) ∧
    yes (effectiveJudicialDissolution dissolved 45) ∧
    unresolved (effectiveJudicialDissolution { dissolved with finality := verifiedAct 41 } 45) ∧
    no (effectiveJudicialDissolution { dissolved with basis := .other } 45) ∧
    yes (adoptiveLinkEnds adoptiveLink 45) ∧
    yes (adoptiveLinkEnds { adoptiveLink with order := partialOrder } 45) ∧
    no (adoptiveLinkEnds { adoptiveLink with order := partialOrder, relationToSelectedAdoptingSpouseOrRelatives := .no } 45) ∧
    yes (biologicalKinshipRevives bloodLink 45) ∧
    no (biologicalKinshipRevives { bloodLink with order := partialOrder } 45) ∧
    yes (courtMustTransferCustody restoredCare 45) ∧
    no (custodyActuallyTransferred restoredCare 45) ∧
    yes (custodyActuallyTransferred restoredCare 48) ∧
    no (custodyActuallyTransferred { restoredCare with transferredByCourt := verifiedAct 41 } 48) ∧
    yes (courtMustAppointGuardianOrCustodian { restoredCare with transferWouldContradictWelfare := .yes } 45) ∧
    no (actualGuardianOrCustodianAppointment { restoredCare with
      transferWouldContradictWelfare := .yes, guardianOrCustodianAppointedByCourt := verifiedAct 41 } 48) := by decide

theorem posthumousEffectRequiresEarlierOwnApplicationAndLaterDecision :
    yes (posthumousDissolutionEquivalentEffects deceasedOrder deceasedRequest 45) ∧
    no (ordinaryProspectiveDissolutionEffects deceasedOrder deceasedRequest 45) ∧
    yes (ordinaryProspectiveDissolutionEffects dissolved noPosthumousRequest 45) ∧
    no (posthumousDissolutionEquivalentEffects deceasedOrder { deceasedRequest with petitionerRole := .parent } 45) ∧
    no (posthumousDissolutionEquivalentEffects deceasedOrder { deceasedRequest with legallyAttributedOwnPetition := verifiedAct 41 } 45) ∧
    unresolved (posthumousDissolutionEquivalentEffects deceasedOrder { deceasedRequest with deathOfPetitioner := verifiedAct 43 } 45) := by decide

theorem nameAndMarriageConsequencesRemainSpecific :
    yes (adoptedBirthNameRightLost names 45) ∧
    yes (partialDissolutionPreservesBirthName { names with order := partialOrder } 45) ∧
    no (adoptedBirthNameRightLost { names with order := partialOrder } 45) ∧
    yes (birthNameRetainedByCourt retainedName 45) ∧
    no (adoptedBirthNameRightLost retainedName 45) ∧
    no (birthNameRetainedByCourt { retainedName with childApplicationMode := {
      retainedName.childApplicationMode with statutoryRepresentativeApproved := .no } } 45) ∧
    yes (dissolutionDoesNotDirectlyChangeMarriedName marriedName 45) ∧
    no (courtMustChangeMarriedName marriedName 45) ∧
    yes (marriedNameChangedByCourt jointlyAskedName 45) ∧
    yes (specificLinkDissolvedByMarriage opposingMarriage 40) ∧
    yes (specificLinkDissolvedByMarriage { opposingMarriage with
      otherSpouse := "D", otherSpouseRole := .itsDescendant, descendantRelationVerified := .yes } 40) ∧
    no (specificLinkDissolvedByMarriage { opposingMarriage with marriageContraryToRelevantMarriageLaw := .no } 40) ∧
    unresolved (specificLinkDissolvedByMarriage { opposingMarriage with marriageContraryToRelevantMarriageLaw := .unknown } 40) := by decide

private def demo (id description : String) (t : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "ANNAHME-AUFHEBUNG-" ++ id, description, findings, asOf := some t }

private def requestDemo (id description : String) (f : PetitionAssessment) (t : Tick := 40) : PackageCase :=
  demo id description t (petitionBranches f t)

private def defectDemo (id description : String) (f : DefectCase) : PackageCase :=
  requestDemo id description { challenge with defect := f }

private def officeDemo (id description : String) (f : OfficeAssessment) (t : Tick := 40) : PackageCase :=
  demo id description t (officeBranches f t)

private def orderDemo (id description : String) (d : DissolutionOrder)
    (t : Tick := 45) (f : PosthumousDissolutionFacts := noPosthumousRequest) : PackageCase :=
  demo id description t (orderBranches d f t)

private def linkDemo (id description : String) (f : DissolutionLinkFacts) (t : Tick := 45) : PackageCase :=
  demo id description t (linkBranches f t)

private def nameDemo (id description : String) (f : NamesAfterDissolution) (t : Tick := 45) : PackageCase :=
  demo id description t (nameBranches f t)

private def marriageDemo (id description : String) (f : MarriageDissolutionFacts) (t : Tick := 40) : PackageCase :=
  demo id description t (marriageEffectBranches f t)

def cases : List PackageCase := [
  requestDemo "PETITION-ESTABLISHED" "Die frühere Elterneinwilligung beruht auf einer arglistigen Täuschung über Wesentliches. Die betroffene Person stellt form- und fristgerechten Antrag." challenge,
  requestDemo "PETITION-MISSING-ADOPTER-DECLARATION" "Der gesetzlich notwendige Antrag des Annehmenden fehlte. Ein gesondert rechtlich bestimmter Fristbeginn und die Antragstellung sind belegt." missingRequestChallenge,
  requestDemo "PETITION-MISSING-DECLARATION-CLOCK-OPEN" "Der notwendige Annahmeantrag fehlte vollständig. Der für diesen Fall maßgebliche Beginn der Jahresfrist bleibt offen."
    { missingRequestChallenge with petition := { missingRequestChallenge.petition with yearStarts := {} } },
  defectDemo "DEFECT-UNCONSCIOUS" "Bei Abgabe der Elternzustimmung lag rechtlich festgestellte Bewusstlosigkeit vor."
    { fraudulent with ground := .unconsciousness, declaration := { earlierParent with personWasUnconscious := .yes } },
  defectDemo "DEFECT-TEMPORARY-DISTURBANCE" "Bei Abgabe der maßgeblichen Erklärung liegt der gesetzlich bezeichnete vorübergehende Zustand als rechtlich eingeordnete Tatsache vor."
    { fraudulent with ground := .temporaryDisturbance, declaration := { earlierParent with qualifyingTemporaryDisturbance := .yes } },
  defectDemo "DEFECT-INCAPABLE-ADOPTER" "Der damals geschäftsunfähige Annehmende stellte den Annahmeantrag persönlich."
    { fraudulent with ground := .adopterIncapacity, declaration := { earlierAdopter with legalCapacityAtStatement := .incapable } },
  defectDemo "DEFECT-CHILD-THIRTEEN" "Das dreizehnjährige Kind gab die Einwilligung selbst ab." childTooYoung,
  defectDemo "DEFECT-OTHER-CHILD" "Die beanstandete Einwilligung stammt von einem anderen Kind als der gerichtliche Annahmebeschluss."
    { childTooYoung with declaration := { earlierChild with concernedPerson := "F" } },
  defectDemo "DEFECT-CHILD-DECLARED-BY-REPRESENTATIVE" "Die vorherige Erklärung stammte nicht vom dreizehnjährigen Kind persönlich."
    { childTooYoung with declaration := { earlierChild with personallyDeclared := .no } },
  defectDemo "DEFECT-PURPOSE" "Der Erklärende kannte den Gegenstand einer Annahme als Kind nicht."
    { fraudulent with ground := .unawareOfAdoption, declaration := { earlierParent with knewTheSubjectWasAdoption := .no } },
  defectDemo "DEFECT-INTENT" "Der Elternteil kannte den Gegenstand der Annahme, wollte aber die erklärte Einwilligung nicht abgeben."
    { fraudulent with ground := .unintendedDeclaration, declaration := { earlierParent with intendedThatApplicationOrConsent := .no } },
  defectDemo "DEFECT-IDENTITY-ADOPTER" "Der Annehmende irrte über die Identität des Kindes."
    { fraudulent with ground := .wrongAdopterOrChild, declaration := { earlierAdopter with mistakenAboutIdentityOfOther := .yes } },
  defectDemo "DEFECT-IDENTITY-PARENT" "Ein Elternteil trägt einen Identitätsirrtum vor. Der bezeichnete gesetzliche Identitätsirrtum betrifft hingegen Annehmenden oder angenommenes Kind."
    { fraudulent with ground := .wrongAdopterOrChild, declaration := { earlierParent with mistakenAboutIdentityOfOther := .yes } },
  defectDemo "DEFECT-UNLAWFUL-THREAT" "Eine widerrechtliche Drohung bestimmte die Person zur Erklärung, beides ist rechtlich festgestellt." allegedThreat,
  defectDemo "DEFECT-PREMATURE-CONSENT" "Die erforderliche Elterneinwilligung wurde vor Ablauf der gesetzlichen Frist und außerhalb einer vorgezogenen Ausnahme erklärt." premature,
  defectDemo "DEFECT-EARLY-FATHER-EXCEPTION" "Ein gesetzlich rechtmäßig vorgezogener Ausnahmefall von § 1747 liegt vor."
    { premature with declaration := { premature.declaration with statutoryEarlyConsentAllowed := .yes } },
  requestDemo "CURE-LATER-CONFIRMATION" "Die betroffene Person entdeckt den rechtlich qualifizierten Irrtum und reicht danach eine persönliche Bestätigung ein."
    { challenge with confirmation := confirmed },
  requestDemo "CURE-BEFORE-DISCOVERY" "Die behauptete Bestätigung erfolgte vor der maßgeblichen Entdeckung des Irrtums."
    { challenge with confirmation := { confirmed with conductOccurred := verifiedAct 21 } },
  requestDemo "CURE-WRONG-DISPENSATION" "Die elterliche Einwilligung wurde irrtümlich für entbehrlich gehalten. Der Elternteil holt sie nach Ausspruch persönlich nach."
    { unavailabilityChallenge with confirmation := confirmed },
  requestDemo "CURE-WRONG-DISPENSATION-PROXY" "Die im Dispensfall behauptete Nachholung stammt nur von einem Vertreter des Elternteils."
    { unavailabilityChallenge with confirmation := { confirmed with actor := .legalRepresentative } },
  requestDemo "FRAUD-ESTATE" "Die Täuschung betraf Vermögensverhältnisse des Annehmenden."
    { challenge with fraudExceptions := { exemptFraud with concernedAdopterOrChildFinancialCircumstances := .yes } },
  requestDemo "FRAUD-AUTHORITY-AND-KNOWLEDGE" "Eine weder antrags- noch einwilligungs- noch vermittlungsberechtigte Person täuschte ohne Wissen der Berechtigten."
    { challenge with fraudExceptions := { exemptFraud with deceiverEligibleToConsent := .no } },
  requestDemo "FRAUD-ELIGIBLE-AWARE" "Eine nicht berechtigte Person täuschte mit Wissen eines rechtlich Berechtigten."
    { challenge with fraudExceptions := { exemptFraud with deceiverEligibleToConsent := .no, eligiblePersonKnewOfFraud := .yes } },
  requestDemo "REPLACEABLE-AT-PRONOUNCEMENT" "Die Ersetzung der erforderlichen Elterneinwilligung war beim Ausspruch rechtlich möglich, obwohl die Belehrung oder Beratung ausblieb."
    { challenge with obstacles := { unblocked with replaceabilityAtAdoptionPronouncement := .yes, noticeOrCounselingMissing := .yes } },
  requestDemo "REPLACEABLE-AT-DECISION" "Eine rechtliche Feststellung für den konkreten Aufhebungsentscheidungszeitpunkt belegt die Ersetzbarkeit."
    { challenge with obstacles := { unblocked with replaceabilityAtPetitionDecision := .yes, petitionDecisionSnapshot := some 40 } },
  requestDemo "REPLACEABILITY-WRONG-SNAPSHOT" "Die angebotene Feststellung zur Ersetzbarkeit betrifft t=41. Geprüft wird die Entscheidung bei t=40."
    { challenge with obstacles := { unblocked with replaceabilityAtPetitionDecision := .yes, petitionDecisionSnapshot := some 41 } },
  requestDemo "WELFARE-BARRIER" "Die Aufhebung würde das Kindeswohl erheblich gefährden. Überwiegende Interessen des Annehmenden sind ausgeschlossen."
    { challenge with obstacles := { unblocked with childWelfareSeriouslyThreatened := .yes } },
  requestDemo "WELFARE-OVERRIDING-INTEREST" "Kindeswohlgefährdung liegt vor, überwiegende Interessen des Annehmenden erfordern dennoch die Aufhebung."
    { challenge with obstacles := { unblocked with childWelfareSeriouslyThreatened := .yes, overridingAdopterInterestsRequireDissolution := .yes } },
  requestDemo "PETITION-STRANGER" "Der notarielle Antrag stammt von einer anderen Person als der Inhaberin des fehlenden Einwilligungsrechts."
    { challenge with petition := { requested with applicantIsPersonWhoseDeclarationWasMissingOrDefective := .no } },
  requestDemo "PETITION-UNAUTHORIZED-PROXY" "Für den beschränkt geschäftsfähigen Elternteil tritt ein Vertreter bei der Antragstellung auf."
    { challenge with petition := { requested with actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes } },
  requestDemo "PETITION-CHILD-WITH-REPRESENTATIVE" "Für das noch nicht vierzehnjährige Kind handelt der für den Antrag zuständige gesetzliche Vertreter."
    { challenge with defect := childTooYoung, petition := {
      requested with
      ageAtFiling := some 13, actor := .legalRepresentative, legalRepresentationForThisPetitionVerified := .yes,
      yearStarts := ⟨.learnedByQualifiedRepresentative, verifiedAct 28, .yes⟩ } },
  requestDemo "PETITION-FORM-MISSING" "Der Aufhebungsantrag wurde beim Gericht eingereicht, ist aber ausdrücklich nicht notariell beurkundet."
    { challenge with petition := { requested with notariallyRecorded := .no } },
  requestDemo "CLOCK-ANNUAL-END" "Der Antrag wird genau am gesetzlich bestimmten ersten ausgeschlossenen Zeitpunkt der Jahresfrist bei t=42 eingereicht."
    { challenge with petition := { requested with filedAtCourt := verifiedAct 42 } } 42,
  requestDemo "CLOCK-OUTER-END" "Die Jahresfrist läuft noch. Der Antrag wird aber bei t=40 am ersten ausgeschlossenen Zeitpunkt seit Annahme eingereicht."
    { challenge with petition := { requested with filedAtCourt := verifiedAct 40, threeYearBoundary := legalEnd 25 40 } },
  requestDemo "CLOCK-WRONG-ANCHOR" "Der behauptete Beginn der berechneten Jahresfrist passt nicht zum belegten gesetzlichen Startereignis."
    { challenge with petition := { requested with oneYearBoundary := legalEnd 27 42 } },
  requestDemo "CLOCK-ADJUSTMENT-OPEN" "Es fehlt die rechtliche Einordnung und Berücksichtigung einer möglichen Hemmung oder Ablaufbeeinflussung."
    { challenge with petition := {
      requested with limitationAdjustment := .unknown, deadlinesIncludeLegallyApplicableAdjustments := .unknown } },
  requestDemo "CLOCK-ADJUSTMENTS-INCLUDED" "Die rechtlich bestimmten Fristgrenzen berücksichtigen einen qualifiziert festgestellten Fall ohne gesetzliche Vertretung."
    { challenge with petition := { requested with limitationAdjustment := .legallyUnrepresented } },
  requestDemo "CLOCK-AT-RECOVERED-CAPACITY" "Der frühere geschäftsunfähige Annehmende hat die rechtlich maßgebliche Geschäftsfähigkeit bei t=28 wiedererlangt."
    { challenge with
      defect := { fraudulent with ground := .adopterIncapacity, declaration := { earlierAdopter with legalCapacityAtStatement := .incapable } },
      petition := { requested with yearStarts := ⟨.capacityAtLeastLimitedRestored, verifiedAct 28, .yes⟩ } },
  requestDemo "CLOCK-AT-THREAT-END" "Bei der gesetzlich festgestellten widerrechtlichen Drohung endet die Zwangslage bei t=28."
    { challenge with defect := allegedThreat, petition := { requested with yearStarts := ⟨.duressEnded, verifiedAct 28, .yes⟩ } },
  requestDemo "CLOCK-AT-AGE-PERIOD-END" "Die gesetzliche Erklärungssperre aus der Achtwochenfrist endet nach frühzeitiger Elternzustimmung bei t=28."
    { challenge with defect := premature, petition := { requested with yearStarts := ⟨.consentAgePeriodEnded, verifiedAct 28, .yes⟩ } },
  requestDemo "CLOCK-PARENT-LEARNS" "Die Einwilligung des Elternteils wurde zu Unrecht als entbehrlich angenommen. Der betroffene Elternteil erfährt bei t=28 von der bereits wirksamen Annahme ohne seine Einwilligung." unavailabilityChallenge,
  officeDemo "OFFICE-BIOLOGICAL-PARENT" "Erhebliche Gründe erfordern die Aufhebung während der Minderjährigkeit. Ein geeigneter leiblicher Elternteil übernimmt die Betreuung." onOwnMotion,
  officeDemo "OFFICE-NO-LONGER-MINOR" "Der Angenommene ist bei Entscheidung von Amts wegen bereits volljährig."
    { onOwnMotion with childMinorAtDecision := .no },
  officeDemo "OFFICE-PARTIAL-SPOUSE" "Beide Ehegatten hatten adoptiert. Aufgehoben werden soll allein die Annahme zu A. B ist zur geeigneten Betreuung bereit." partialMotion,
  officeDemo "OFFICE-PARTIAL-NOT-JOINT" "Die ursprüngliche Annahme war eine Einzelannahme und wird als Teilaufhebung nur gegen einen Ehegatten beantragt."
    { partialMotion with context := adopted },
  officeDemo "OFFICE-CARER-CONTRADICTS-WELFARE" "Betreuung durch den bereiten leiblichen Elternteil würde dem Kindeswohl widersprechen. Eine erneute Annahme ist nicht beabsichtigt."
    { onOwnMotion with biologicalParent := ⟨"P", .yes, .yes, .yes⟩ },
  officeDemo "OFFICE-NEW-ADOPTION" "Die Aufhebung soll im eigenständigen gesetzlichen Alternativzweig eine erneute Annahme ermöglichen."
    { onOwnMotion with biologicalParent := ⟨"P", .yes, .no, .no⟩, aimsToEnableFurtherAdoption := .yes },
  orderDemo "ORDER-BEFORE-FINALITY" "Die Aufhebung wurde bei t=42 beschlossen. Ihre Rechtskraft tritt erst bei t=45 ein." dissolved 44,
  orderDemo "ORDER-FINALITY" "Die gerichtliche Aufhebung ist bei t=45 rechtskräftig und wirkt für die Zukunft." dissolved,
  orderDemo "ORDER-WRONG-GROUNDS" "Die gerichtliche Aufhebung wird in der Akte ausschließlich einem anderen als den beiden gesetzlichen Aufhebungswegen zugeordnet."
    { dissolved with basis := .other },
  orderDemo "ORDER-RETRO-SPECIAL" "Der Annehmende beantragte die Aufhebung zu Lebzeiten. Das Gericht hob nach dessen Tod auf." deceasedOrder 45 deceasedRequest,
  orderDemo "ORDER-FINALITY-ONLY-AFTER-DEATH" "Der Beschluss erging zu Lebzeiten. Die Rechtskraft liegt nach dem Tod. Die Zuordnung zum gesetzlichen Sonderfall bleibt offen."
    deceasedOrder 45 { deceasedRequest with deathOfPetitioner := verifiedAct 43 },
  linkDemo "LINK-ADOPTIVE-ENDS" "Der durch Annahme begründete Verwandtschaftslink und seine Rechte und Pflichten erlöschen mit wirksamer gerichtlicher Aufhebung." adoptiveLink,
  linkDemo "LINK-PARTIAL-OTHER-SIDE" "Der durch Annahme begründete Link betrifft die Seite des beteiligten Ehegatten, dessen Annahmeverhältnis nicht aufgehoben wurde."
    { adoptiveLink with order := partialOrder, relationToSelectedAdoptingSpouseOrRelatives := .no },
  linkDemo "LINK-PARTIAL-AFFECTED-SIDE" "Der durch Annahme begründete Link betrifft gerade den mit der Teilaufhebung ausscheidenden Ehegatten oder dessen Verwandte."
    { adoptiveLink with order := partialOrder },
  linkDemo "LINK-BIOLOGICAL-REVIVAL" "Die alte biologische Beziehung war durch die Annahme erloschen. Bei Gesamtaufhebung lebt sie wieder auf." bloodLink,
  linkDemo "LINK-PARTIAL-NO-BIOLOGICAL-REVIVAL" "Die Annahme ist nur im Verhältnis zu einem Ehegatten aufgehoben, nicht insgesamt."
    { bloodLink with order := partialOrder },
  demo "CUSTODY-DECISION-DUTY" "Der geeignete bisherige leibliche Elternteil soll die Sorge zurückerhalten. Die gerichtliche Rückübertragung wird erst bei t=48 wirksam." 45
    (linkBranches bloodLink 45 ++ custodyBranches restoredCare 45),
  demo "CUSTODY-TRANSFER-EFFECTIVE" "Die gerichtliche Rückübertragung des bezeichneten Bereichs ist bei t=48 wirksam geworden." 48
    (custodyBranches restoredCare 48),
  demo "CUSTODY-RECORD-BEFORE-FINALITY" "Die Wirksamkeit einer Sorgeentscheidung nach § 1764 Absatz 4 wird bereits für t=41 behauptet. Die Aufhebung ist erst bei t=45 rechtskräftig." 48
    (custodyBranches { restoredCare with
       transferWouldContradictWelfare := .unknown, transferredByCourt := verifiedAct 41,
       guardianOrCustodianAppointedByCourt := verifiedAct 41 } 48),
  demo "CUSTODY-GUARDIAN-ALTERNATIVE" "Für den geprüften Bereich widerspricht eine Rückübertragung dem Kindeswohl. Eine gerichtliche Vormund- oder Pflegerbestellung ist als wirksam belegt." 48
    (custodyBranches { restoredCare with
       transferWouldContradictWelfare := .yes, transferredByCourt := absentAct,
       guardianOrCustodianAppointedByCourt := verifiedAct 48 } 48),
  nameDemo "NAME-LOSS" "Die wirksame Gesamtaufhebung lässt das Recht am durch Annahme erworbenen Geburtsnamen entfallen." names,
  nameDemo "NAME-PARTIAL-PRESERVATION" "Es wird gegenüber einem Ehegatten allein aufgehoben. Der Geburtsname beruht auf § 1757 Absatz 1."
    { names with order := partialOrder },
  nameDemo "NAME-PARTIAL-DIFFERENT-ORIGIN" "Der in Teilaufhebung geprüfte adoptiert erworbene Geburtsname beruht auf einem anderen Namenszweig als § 1757 Absatz 1."
    { names with order := partialOrder, hasBirthNameUnder1757One := .no },
  nameDemo "NAME-RETAINED-ORDER" "Das beschränkt geschäftsfähige Kind beantragte selbst mit Zustimmung seines Vertreters den Erhalt seines Namens. Ein berechtigtes Interesse und die gerichtlich angeordnete Beibehaltung liegen vor."
    retainedName,
  nameDemo "NAME-RETAINED-APPROVAL-MISSING" "Bei persönlichem Antrag eines beschränkt geschäftsfähigen Kindes ab vierzehn ist die erforderliche Vertreterzustimmung ausgeschlossen."
    { retainedName with childApplicationMode := { retainedName.childApplicationMode with statutoryRepresentativeApproved := .no } },
  nameDemo "NAME-MARRIED-NAME-CONTINUES" "Der Geburtsname ist inzwischen Ehename. Der gerichtliche Aufhebungsbeschluss betrifft den Geburtsnamen." marriedName,
  nameDemo "NAME-MARRIED-JOINT-REQUEST" "Beide Ehegatten beantragten gemeinsam die Anordnung mit der Aufhebung. Der frühere Geburtsname vor der Annahme wurde als Ehename festgesetzt." jointlyAskedName,
  marriageDemo "MARRIAGE-ADOPTED-PERSON" "Annehmender und Angenommener schließen trotz rechtlich bestätigter eherechtlicher Sperre die Ehe. Das Verhältnis bestand bis dahin." opposingMarriage,
  marriageDemo "MARRIAGE-DESCENDANT" "Der Annehmende und ein belegter Abkömmling des Angenommenen schließen die gesetzlich bezeichnete Ehe."
    { opposingMarriage with otherSpouse := "D", otherSpouseRole := .itsDescendant, descendantRelationVerified := .yes },
  marriageDemo "MARRIAGE-REQUIREMENT-DENIED" "Der Vorgang ist eine Eheschließung, die rechtliche Einordnung als den eherechtlichen Vorschriften zuwider ist ausdrücklich verneint."
    { opposingMarriage with marriageContraryToRelevantMarriageLaw := .no },
  marriageDemo "MARRIAGE-REQUIREMENT-OPEN" "Die Eheschließung ist belegt. Ob sie den einschlägigen eherechtlichen Vorschriften widerspricht, ist offen."
    { opposingMarriage with marriageContraryToRelevantMarriageLaw := .unknown }]

def package : Package :=
  ⟨"adoption-dissolution", "Aufhebung des Annahmeverhältnisses und Rechtsfolgen (§§ 1759–1766 BGB)", cases⟩

end GermanLegalLean.BGB.AdoptionDissolution
