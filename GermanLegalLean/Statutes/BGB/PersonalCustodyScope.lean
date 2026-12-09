import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.PersonalCustodyScope

open KinshipAndParentage (Event)

private def appointedCustodianId := "bgb.1630.1.1.custodian-scope"
private def courtMixedMatterId := "bgb.1630.2.1.mixed-matter-dispute"
private def fosterTransferId := "bgb.1630.3.1.foster-transfer"
private def consentToFosterTransferId := "bgb.1630.3.2.parents-consent"
private def fosterCustodianPowersId := "bgb.1630.3.3.custodian-rights-duties"
private def personalCareId := "bgb.1631.1.1.personal-care-activities"
private def nonViolentCareId := "bgb.1631.2.1.protected-upbringing"
private def supportParentsId := "bgb.1631.3.1.court-assistance"
private def educationalConsiderationId := "bgb.1631a.1.consider-aptitude-and-inclination"
private def educationalAdviceId := "bgb.1631a.2.seek-qualified-advice"
private def placementApprovalId := "bgb.1631b.1.1.placement-approval"
private def placementNecessityId := "bgb.1631b.1.2.current-necessity"
private def delayDangerId := "bgb.1631b.1.3.danger-from-delay"
private def subsequentApprovalId := "bgb.1631b.1.3.obtain-approval-promptly"
private def institutionRestrictionId := "bgb.1631b.2.1.institutional-restriction"
private def correspondingSafeguardsId := "bgb.1631b.2.2.corresponding-safeguards"
private def sterilisationParentId := "bgb.1631c.1.parent-cannot-consent"
private def sterilisationChildId := "bgb.1631c.2.child-cannot-consent"
private def sterilisationNoCustodianId := "bgb.1631c.3.no-1809"
private def limitedConsentId := "bgb.1631d.1.1.qualified-consent-power"
private def welfareBoundaryId := "bgb.1631d.1.2.welfare-boundary"
private def professionalExceptionId := "bgb.1631d.2.1.qualified-religious-designee"
private def forbiddenTreatmentId := "bgb.1631e.1.1.no-alignment-only-authority"
private def noDeferralId := "bgb.1631e.2.1.no-deferral-until-own-decision"
private def treatmentNoCustodianId := "bgb.1631e.2.2.no-1809"
private def treatmentApprovalId := "bgb.1631e.3.1.court-approval"
private def treatmentUrgencyId := "bgb.1631e.3.1.urgent-hazard-to-life-or-health"
private def treatmentApprovalDutyId := "bgb.1631e.3.2.best-for-child"
private def treatmentPresumptionId := "bgb.1631e.3.3.welfare-presumption"
private def advisoryBodyId := "bgb.1631e.4.1.interdisciplinary-composition"
private def treatingMemberId := "bgb.1631e.4.1.1.treating-member"
private def secondDoctorId := "bgb.1631e.4.1.2.additional-medical-member"
private def psychologicalMemberId := "bgb.1631e.4.1.3.psychological-qualification"
private def ethicalMemberId := "bgb.1631e.4.1.4.ethics-qualification"
private def specializationsId := "bgb.1631e.4.2.distinct-specializations"
private def pediatricSpecialistId := "bgb.1631e.4.3.designated-pediatric-specialist"
private def outsideMemberId := "bgb.1631e.4.4.independent-employment"
private def membersExperienceId := "bgb.1631e.4.5.members-experience"
private def optionalAdvisorId := "bgb.1631e.4.6.requested-advisor"
private def opinionContentId := "bgb.1631e.5.1.opinion-content"
private def identifiesMembersId := "bgb.1631e.5.1.1.members-and-qualifications"
private def describesAgeVariantId := "bgb.1631e.5.1.2.age-and-variant"
private def recordsSubjectId := "bgb.1631e.5.1.3.subject-and-indication"
private def explainsWelfareId := "bgb.1631e.5.1.4.reason-and-risks"
private def describesDiscussionId := "bgb.1631e.5.1.5.discussion-and-counseling"
private def advisorConversationId := "bgb.1631e.5.1.6.advisor-conversation"
private def child'sViewId := "bgb.1631e.5.1.7.child-view"
private def advisorPositionId := "bgb.1631e.5.1.8.advisor-position"
private def allSignId := "bgb.1631e.5.2.all-signatures"
private def archiveId := "bgb.1631e.6.1.retention-to-age48"
private def returnClaimId := "bgb.1632.1.1.child-return-claim"
private def determineContactId := "bgb.1632.2.1.determine-contact"
private def courtReturnContactId := "bgb.1632.3.1.court-dispute"
private def temporaryStayId := "bgb.1632.4.1.stay-while-at-risk"
private def durableStayId := "bgb.1632.4.2.durable-stay"
private def prognosisId := "bgb.1632.4.2.1.sustained-improvement-and-prognosis"
private def durableNecessityId := "bgb.1632.4.2.2.necessary-for-welfare"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

structure CustodianFacts where
  custodianAppointed : Event := {}
  appointmentStillInForce : Evidence := .unknown
  authorityContinuesForMatter : Evidence := .unknown
  parentalCustodyOtherwiseApplies : Evidence := .unknown
  custodianHoldsPersonalCare : Evidence := .unknown
  custodianHoldsPropertyCare : Evidence := .unknown
  matterAffectsPersonalCare : Evidence := .unknown
  matterAffectsPropertyCare : Evidence := .unknown
  parentsAndCustodianCannotAgree : Evidence := .unknown
  deriving Repr

def custodianDisplacesParents (f : CustodianFacts) (t : Tick) : Guard :=
  .all [f.custodianAppointed.byCutoff appointedCustodianId "Pfleger für das betreffende Kind ist bestellt" t,
    fact appointedCustodianId "Pflegerbestellung besteht weiter" f.appointmentStillInForce,
    fact appointedCustodianId "Bestellung erfasst die konkrete Angelegenheit weiterhin" f.authorityContinuesForMatter]

def parentsRetainMatter (f : CustodianFacts) (t : Tick) : Guard :=
  .all [fact appointedCustodianId "Angelegenheit liegt im Ausgangsbereich der elterlichen Sorge"
      f.parentalCustodyOtherwiseApplies, .deny (custodianDisplacesParents f t)]

def familyCourtDecidesMixedMatter (f : CustodianFacts) (t : Tick) : Guard :=
  .all [f.custodianAppointed.byCutoff courtMixedMatterId "Pfleger ist bestellt" t,
    fact courtMixedMatterId "Pflegerbestellung besteht weiter" f.appointmentStillInForce,
    .any [fact courtMixedMatterId "Dem Pfleger steht die einschlägige Personensorge zu" f.custodianHoldsPersonalCare,
      fact courtMixedMatterId "Dem Pfleger steht die einschlägige Vermögenssorge zu" f.custodianHoldsPropertyCare],
    fact courtMixedMatterId "Angelegenheit betrifft die Person des Kindes" f.matterAffectsPersonalCare,
    fact courtMixedMatterId "Angelegenheit betrifft das Vermögen des Kindes" f.matterAffectsPropertyCare,
    fact courtMixedMatterId "Eltern und Pfleger können sich in dieser Angelegenheit nicht einigen"
      f.parentsAndCustodianCannotAgree]

structure FosterTransferFacts where
  parentsPlacedInFamilyCareForLongPeriod : Evidence := .unknown
  applicationByParents : Evidence := .unknown
  applicationByFosterCarer : Evidence := .unknown
  parentsConsentToCarerApplication : Evidence := .unknown
  transferEffectiveAt : Event := {}
  transferIncludesMatter : Evidence := .unknown
  deriving Repr

def carerApplication (f : FosterTransferFacts) : Guard :=
  .all [fact fosterTransferId "Pflegeperson stellt Antrag in dieser Sache" f.applicationByFosterCarer,
    fact consentToFosterTransferId "Maßgeblich sorgeberechtigte Eltern stimmen der Übertragung zu"
      f.parentsConsentToCarerApplication]

def courtMayTransferFosterCareScope (f : FosterTransferFacts) : Guard :=
  .all [fact fosterTransferId "Eltern haben das Kind für längere Zeit in Familienpflege gegeben"
      f.parentsPlacedInFamilyCareForLongPeriod,
    .any [fact fosterTransferId "Maßgeblich antragsberechtigte Eltern stellen Antrag" f.applicationByParents,
      carerApplication f]]

def carerHasCustodianRole (f : FosterTransferFacts) (t : Tick) : Guard :=
  .all [f.transferEffectiveAt.byCutoff fosterCustodianPowersId "Gerichtliche Übertragung auf die Pflegeperson ist wirksam" t,
    fact fosterCustodianPowersId "Übertragung umfasst diese Sorgeangelegenheit" f.transferIncludesMatter]

inductive PersonalActivity where
  | care | upbringing | supervision | residenceDetermination
  deriving BEq, DecidableEq, Repr

inductive ForbiddenUpbringing where
  | violence | corporalPunishment | emotionalHarm | degradingMeasure
  deriving BEq, DecidableEq, Repr

def PersonalActivity.description : PersonalActivity → String
  | .care => "Pflege" | .upbringing => "Erziehung" | .supervision => "Beaufsichtigung"
  | .residenceDetermination => "Aufenthaltsbestimmung"

def ForbiddenUpbringing.description : ForbiddenUpbringing → String
  | .violence => "Gewalt" | .corporalPunishment => "körperliche Bestrafungen"
  | .emotionalHarm => "seelische Verletzungen" | .degradingMeasure => "andere entwürdigende Maßnahmen"

structure CareScopeFacts where
  relevantPersonalCareEntitlement : Evidence := .unknown
  affectedChildIsMinor : Evidence := .unknown
  careOrUpbringingContext : Evidence := .unknown
  parentsAppliedForAssistance : Evidence := .unknown
  suitableForFamilyCourtAssistance : Evidence := .unknown
  vocationalMatter : Evidence := .unknown
  doubtsInVocationalMatter : Evidence := .unknown
  deriving Repr

def personalCareResponsibilities (f : CareScopeFacts) : Guard :=
  .all [fact personalCareId "Personensorge steht der betrachteten Person für diesen Bereich zu"
      f.relevantPersonalCareEntitlement,
    fact personalCareId "Betroffen ist das minderjährige Kind" f.affectedChildIsMinor]

def childProtectedInUpbringing (f : CareScopeFacts) : Guard :=
  .all [fact nonViolentCareId "Betroffen ist das minderjährige Kind" f.affectedChildIsMinor,
    fact nonViolentCareId "Maßnahme gehört zum Kontext von Pflege oder Erziehung" f.careOrUpbringingContext]

def courtAssistanceRequired (f : CareScopeFacts) : Guard :=
  .all [personalCareResponsibilities f,
    fact supportParentsId "Eltern beantragen Unterstützung bei der Ausübung der Personensorge" f.parentsAppliedForAssistance,
    fact supportParentsId "Die konkrete Angelegenheit ist für gerichtliche Unterstützung geeignet"
      f.suitableForFamilyCourtAssistance]

def accountForAptitudeAndPreference (f : CareScopeFacts) : Guard :=
  .all [personalCareResponsibilities f,
    fact educationalConsiderationId "Die Angelegenheit betrifft Ausbildung oder Beruf des Kindes" f.vocationalMatter]

def adviceShouldBeSought (f : CareScopeFacts) : Guard :=
  .all [accountForAptitudeAndPreference f,
    fact educationalAdviceId "In der bezeichneten Ausbildungs- oder Berufsfrage bestehen Zweifel" f.doubtsInVocationalMatter]

inductive RestrictionKind where
  | deprivationInPlacement | institutionalMeasure | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure RestrictionFacts where
  childAffected : Evidence := .unknown
  restrictionKind : RestrictionKind := .unknown
  legalDeprivationOfLiberty : Evidence := .unknown
  qualifyingInstitution : Evidence := .unknown
  prolonged : Evidence := .unknown
  regular : Evidence := .unknown
  inappropriateForAge : Evidence := .unknown
  necessaryForChildWelfareNow : Evidence := .unknown
  availableOtherAdequateResponse : Evidence := .unknown
  substantialDangerExample : Evidence := .unknown
  approvalEffective : Event := {}
  orderCoversThisCaseAndTime : Evidence := .unknown
  facesDangerFromDelayNow : Evidence := .unknown
  restrictionBegunWithoutApproval : Event := {}
  subsequentApprovalPromptlyObtained : Evidence := .unknown
  deriving Repr

def restrictionKindIs (f : RestrictionFacts) (expected : RestrictionKind) (source : String) : Guard :=
  fact source "Konkrete Maßnahme fällt unter die bezeichnete rechtliche Kategorie"
    (match f.restrictionKind with
      | .unknown => .unknown | .disputed => .disputed | _ => if f.restrictionKind == expected then .yes else .no)

def placementCovered (f : RestrictionFacts) : Guard :=
  .all [fact placementApprovalId "Die Person ist das betroffene Kind" f.childAffected,
    restrictionKindIs f .deprivationInPlacement placementApprovalId,
    fact placementApprovalId "Unterbringung ist rechtlich mit Freiheitsentziehung verbunden" f.legalDeprivationOfLiberty]

def institutionalMeasureCovered (f : RestrictionFacts) : Guard :=
  .all [fact institutionRestrictionId "Die Person ist das betroffene Kind" f.childAffected,
    restrictionKindIs f .institutionalMeasure institutionRestrictionId,
    fact institutionRestrictionId "Kind hält sich in einer vom Gesetz erfassten Einrichtung auf" f.qualifyingInstitution,
    fact institutionRestrictionId "Maßnahme ist rechtlich freiheitsentziehend" f.legalDeprivationOfLiberty,
    .any [fact institutionRestrictionId "Es handelt sich um einen längeren Zeitraum" f.prolonged,
      fact institutionRestrictionId "Die Maßnahme ist regelmäßig" f.regular],
    fact institutionRestrictionId "Die Maßnahme erfolgt in nicht altersgerechter Weise" f.inappropriateForAge]

def restrictionCovered (f : RestrictionFacts) : Guard := .any [placementCovered f, institutionalMeasureCovered f]

def continuedProtectionNeed (f : RestrictionFacts) : Guard :=
  .all [restrictionCovered f,
    fact placementNecessityId "Die Maßnahme ist jetzt zum Kindeswohl erforderlich" f.necessaryForChildWelfareNow,
    absent placementNecessityId "Der Gefahr kann auf andere Weise oder durch andere öffentliche Hilfe begegnet werden"
      f.availableOtherAdequateResponse]

def approvalEffectiveForRestriction (f : RestrictionFacts) (t : Tick) : Guard :=
  .all [f.approvalEffective.byCutoff placementApprovalId "Familiengerichtliche Genehmigung ist bereits wirksam" t,
    fact placementApprovalId "Genehmigung erfasst gerade diese Maßnahme und den rechtlich zulässigen Zeitraum"
      f.orderCoversThisCaseAndTime]

def restrictionUnderApproval (f : RestrictionFacts) (t : Tick) : Guard :=
  .all [continuedProtectionNeed f, approvalEffectiveForRestriction f t]

def restrictionDuringDangerFromDelay (f : RestrictionFacts) (t : Tick) : Guard :=
  .all [continuedProtectionNeed f, .deny (approvalEffectiveForRestriction f t),
    fact delayDangerId "Mit dem Aufschub der bezeichneten Maßnahme ist jetzt Gefahr verbunden" f.facesDangerFromDelayNow]

def subsequentApprovalDuty (f : RestrictionFacts) (t : Tick) : Guard :=
  .all [restrictionCovered f,
    f.restrictionBegunWithoutApproval.byCutoff subsequentApprovalId
      "Die Maßnahme wurde im gesetzlich erfassten Eilfall ohne Genehmigung begonnen" t]

structure SterilisationScopeFacts where
  concernsTheChild : Evidence := .unknown
  legallyWithinProhibitedCategory : Evidence := .unknown
  deriving Repr

def sterilisationConsentExcluded (f : SterilisationScopeFacts) : Guard :=
  .all [fact sterilisationParentId "Betroffen ist das Kind" f.concernsTheChild,
    fact sterilisationParentId "Die Handlung fällt in die rechtlich bezeichnete verbotene Kategorie" f.legallyWithinProhibitedCategory]

structure LimitedConsentFacts where
  relevantParentalPersonalCare : Evidence := .unknown
  applicableChildStatus : Evidence := .unknown
  medicalNecessity : Evidence := .unknown
  childHasUnderstandingAndJudgment : Evidence := .unknown
  professionallyCompliantAsLegallyAssessed : Evidence := .unknown
  welfareEndangeredDespitePurpose : Evidence := .unknown
  consentForTheCaseWasGiven : Evidence := .unknown
  withinLegallyDeterminedFirstSixMonths : Evidence := .unknown
  designatedByReligiousSociety : Evidence := .unknown
  prescribedSpecificQualification : Evidence := .unknown
  isDoctor : Evidence := .unknown
  comparableQualificationLegallyEstablished : Evidence := .unknown
  deriving Repr

def limitedConsentScope (f : LimitedConsentFacts) : Guard :=
  .all [fact limitedConsentId "Der betrachteten Person steht einschlägige Personensorge zu" f.relevantParentalPersonalCare,
    fact limitedConsentId "Betroffen ist das in § 1631d Absatz 1 bezeichnete minderjährige Kind" f.applicableChildStatus,
    absent limitedConsentId "Medizinische Erforderlichkeit liegt vor" f.medicalNecessity,
    absent limitedConsentId "Kind ist hinreichend einsichts- und urteilsfähig" f.childHasUnderstandingAndJudgment,
    fact limitedConsentId "Einhaltung der gesetzlich vorgesehenen fachlichen Standards ist extern beurteilt"
      f.professionallyCompliantAsLegallyAssessed]

def limitedConsentPower (f : LimitedConsentFacts) : Guard :=
  .all [limitedConsentScope f,
    absent welfareBoundaryId "Kindeswohl ist auch unter Berücksichtigung des Zwecks gefährdet"
      f.welfareEndangeredDespitePurpose]

def limitedConsentBlockedByWelfare (f : LimitedConsentFacts) : Guard :=
  .all [limitedConsentScope f,
    fact welfareBoundaryId "Kindeswohl ist auch unter Berücksichtigung des Zwecks gefährdet"
      f.welfareEndangeredDespitePurpose]

def eligibleReligiousDesignee (f : LimitedConsentFacts) : Guard :=
  .all [limitedConsentPower f, fact professionalExceptionId "Auf den konkreten Fall bezogene Einwilligung wurde erteilt"
      f.consentForTheCaseWasGiven,
    fact professionalExceptionId "Die rechtlich bestimmten ersten sechs Monate nach der Geburt sind noch nicht verstrichen"
      f.withinLegallyDeterminedFirstSixMonths,
    fact professionalExceptionId "Religionsgesellschaft hat die betrachtete Person hierfür vorgesehen" f.designatedByReligiousSociety,
    fact professionalExceptionId "Besondere Ausbildung in der gesetzlich verlangten Form ist festgestellt" f.prescribedSpecificQualification,
    absent professionalExceptionId "Diese Person ist Arzt" f.isDoctor,
    fact professionalExceptionId "Vergleichbare Befähigung ist extern festgestellt" f.comparableQualificationLegallyEstablished]

structure CommissionFacts where
  includesTreatingParty630a : Evidence := .unknown
  hasFurtherMedicalMember : Evidence := .unknown
  includesQualifiedPsychologicalMember : Evidence := .unknown
  includesEthicsQualifiedMember : Evidence := .unknown
  distinctPediatricSpecializations : Evidence := .unknown
  includesDesignatedSpecialist : Evidence := .unknown
  extraMedicalMemberOutsideFacility : Evidence := .unknown
  allMembersHaveRequiredExperience : Evidence := .unknown
  parentsRequestedAdvisor : Evidence := .unknown
  requestedAdvisorInvolvedAsPrescribed : Evidence := .unknown
  lawfulDeviationFromAdvisoryStandards : Evidence := .unknown
  deriving Repr

def commissionRecommendedMembers (f : CommissionFacts) : List Guard := [
  fact treatingMemberId "Behandelnde Person im Sinne des § 630a ist beteiligt" f.includesTreatingParty630a,
  fact secondDoctorId "Mindestens eine zusätzliche ärztliche Person ist beteiligt" f.hasFurtherMedicalMember,
  fact psychologicalMemberId "Mindestens eine Person mit einer der gesetzlich vorgesehenen psychologischen Qualifikationen ist beteiligt"
    f.includesQualifiedPsychologicalMember,
  fact ethicalMemberId "Mindestens eine Person mit der gesetzlich vorgesehenen Ethikqualifikation ist beteiligt"
    f.includesEthicsQualifiedMember]

def commissionBindingConditions (f : CommissionFacts) : List Guard := [
  fact specializationsId "Ärztliche Mitglieder weisen verschiedene kinderheilkundliche Spezialisierungen auf"
    f.distinctPediatricSpecializations,
  fact pediatricSpecialistId "Die gesetzlich bezeichnete fachärztliche Schwerpunktqualifikation ist unter den Mitgliedern vertreten"
    f.includesDesignatedSpecialist,
  fact outsideMemberId "Die gesetzlich bezeichnete zusätzliche ärztliche Person arbeitet nicht in der vorgesehenen Einrichtung"
    f.extraMedicalMemberOutsideFacility,
  fact membersExperienceId "Alle Mitglieder verfügen über die gesetzlich vorausgesetzte Erfahrung"
    f.allMembersHaveRequiredExperience]

def advisoryInvolvementShouldOccur (f : CommissionFacts) : Guard :=
  fact optionalAdvisorId "Eltern wünschen Beteiligung der gesetzlich bezeichneten Beratungsperson" f.parentsRequestedAdvisor

def commissionQualifies (f : CommissionFacts) : Guard :=
  let recommended := .all (commissionRecommendedMembers f ++
    [.any [.deny (advisoryInvolvementShouldOccur f),
      fact optionalAdvisorId "Die gewünschte Beratungsperson wurde in gesetzlich vorgesehener Weise beteiligt"
        f.requestedAdvisorInvolvedAsPrescribed]])
  .all [.all (commissionBindingConditions f),
    .any [recommended, fact advisoryBodyId "Abweichung allein von Sollvorgaben ist im Einzelfall rechtlich gerechtfertigt"
      f.lawfulDeviationFromAdvisoryStandards]]

structure OpinionFacts where
  addressesConcreteProposal : Evidence := .unknown
  supportsProposal : Evidence := .unknown
  submittedToCourt : Event := {}
  identifiesMembersAndQualifications : Evidence := .unknown
  describesAgeAndVariant : Evidence := .unknown
  recordsSubjectAndIndication : Evidence := .unknown
  explainsWelfareAndRiskAssessment : Evidence := .unknown
  describesDiscussionsAndCounseling : Evidence := .unknown
  statesWhetherAdvisorCounseled : Evidence := .unknown
  describesChildsAbilityAndView : Evidence := .unknown
  statesWhetherAdvisorSupports : Evidence := .unknown
  allMembersSigned : Evidence := .unknown
  otherRequiredContentReviewed : Evidence := .unknown
  deriving Repr

def opinionRequiredTopics (f : OpinionFacts) : List Guard := [
  fact identifiesMembersId "Mitglieder und jeweilige Befähigung sind im Dokument angegeben" f.identifiesMembersAndQualifications,
  fact describesAgeVariantId "Alter und das gesetzlich erforderliche Merkmal sind im Dokument angegeben"
    f.describesAgeAndVariant,
  fact recordsSubjectId "Bezeichnung und Indikation des geprüften Gegenstands sind im Dokument angegeben"
    f.recordsSubjectAndIndication,
  fact explainsWelfareId "Kindeswohlbegründung, Alternativen und Risiken sind vergleichend dokumentiert"
    f.explainsWelfareAndRiskAssessment,
  fact describesDiscussionId "Dokument weist aus, ob und durch wen Gespräche, Aufklärung und Beratung erfolgten"
    f.describesDiscussionsAndCounseling,
  fact advisorConversationId "Dokument weist aus, ob die bezeichnete Beratungsperson beraten hat"
    f.statesWhetherAdvisorCounseled,
  fact child'sViewId "Möglichkeit der Willensbildung und Stellungnahme sowie Übereinstimmung mit Kindeswillen sind dokumentiert"
    f.describesChildsAbilityAndView,
  fact advisorPositionId "Dokument weist die Position einer beteiligten Beratungsperson oder deren Nichtbeteiligung aus"
    f.statesWhetherAdvisorSupports]

def opinionFormAndContents (f : OpinionFacts) : Guard :=
  .all (opinionRequiredTopics f ++ [fact allSignId "Alle Kommissionsmitglieder haben unterschrieben" f.allMembersSigned,
    fact opinionContentId "Weitere erforderliche Angaben sind fachlich geprüft" f.otherRequiredContentReviewed])

structure TreatmentProtectionFacts where
  protectedMinorWithVariant : Evidence := .unknown
  childCanConsent : Evidence := .unknown
  aimsToAlignAppearance : Evidence := .unknown
  additionalReasonForTreatment : Evidence := .unknown
  qualifyingOperativeCategory : Evidence := .unknown
  possibleAlignmentEffect : Evidence := .unknown
  canWaitForSelfDeterminedDecision : Evidence := .unknown
  qualifyingParentalAuthority : Evidence := .unknown
  approvalEffective : Event := {}
  approvalCoversThisProposal : Evidence := .unknown
  lifeOrHealthDanger : Evidence := .unknown
  necessaryToAvertDanger : Evidence := .unknown
  canWaitForCourtApproval : Evidence := .unknown
  parentsAppliedForApproval : Evidence := .unknown
  proposalBestForChildWelfare : Evidence := .unknown
  commission : CommissionFacts := {}
  opinion : OpinionFacts := {}
  deriving Repr

def protectedTreatmentContext (f : TreatmentProtectionFacts) : Guard :=
  .all [fact forbiddenTreatmentId "Minderjähriges Kind fällt unter die gesetzlich bezeichnete Fallgruppe"
      f.protectedMinorWithVariant,
    absent forbiddenTreatmentId "Das Kind kann selbst wirksam einwilligen" f.childCanConsent]

def consentAndSelfPerformanceProhibited (f : TreatmentProtectionFacts) : Guard :=
  .all [protectedTreatmentContext f,
    fact forbiddenTreatmentId "Absicht der Behandlung ist die gesetzlich bezeichnete alleinige Angleichung"
      f.aimsToAlignAppearance,
    absent forbiddenTreatmentId "Ein weiterer Grund für die Behandlung liegt vor" f.additionalReasonForTreatment]

def operativeConsentContext (f : TreatmentProtectionFacts) : Guard :=
  .all [protectedTreatmentContext f,
    fact noDeferralId "Der Fall erfüllt die gesetzlich bezeichnete Eingriffskategorie" f.qualifyingOperativeCategory,
    fact noDeferralId "Die gesetzlich bezeichnete mögliche Angleichungswirkung ist beurteilt" f.possibleAlignmentEffect,
    .deny (consentAndSelfPerformanceProhibited f)]

def cannotDeferUntilOwnDecision (f : TreatmentProtectionFacts) : Guard :=
  .all [operativeConsentContext f,
    absent noDeferralId "Aufschub bis zu einer selbstbestimmten Entscheidung des Kindes ist möglich"
      f.canWaitForSelfDeterminedDecision]

def urgentTreatmentException (f : TreatmentProtectionFacts) : Guard :=
  .all [cannotDeferUntilOwnDecision f,
    fact treatmentUrgencyId "Gefahr für Leben oder Gesundheit des Kindes ist rechtlich festgestellt" f.lifeOrHealthDanger,
    fact treatmentUrgencyId "Gerade diese Maßnahme ist zur Gefahrenabwehr erforderlich" f.necessaryToAvertDanger,
    absent treatmentUrgencyId "Aufschub bis zur Erteilung der Genehmigung ist möglich" f.canWaitForCourtApproval]

def approvalRequiredForTreatment (f : TreatmentProtectionFacts) : Guard :=
  .all [cannotDeferUntilOwnDecision f, .deny (urgentTreatmentException f)]

def compliantCommissionOpinion (f : TreatmentProtectionFacts) (t : Tick) : Guard :=
  .all [commissionQualifies f.commission, opinionFormAndContents f.opinion,
    fact treatmentPresumptionId "Stellungnahme betrifft genau den Antrag und befürwortet ihn" f.opinion.addressesConcreteProposal,
    fact treatmentPresumptionId "Befürwortung ist in der Stellungnahme festgestellt" f.opinion.supportsProposal,
    f.opinion.submittedToCourt.byCutoff treatmentPresumptionId "Eltern haben die Stellungnahme dem Familiengericht vorgelegt" t]

def welfarePresumptionForTreatment (f : TreatmentProtectionFacts) (t : Tick) : Guard :=
  let notRebutted := match f.proposalBestForChildWelfare with
    | .unknown | .yes => .top
    | .no => .bottom
    | .disputed => fact treatmentPresumptionId "Entgegenstehende Einzelfallwürdigung ist widersprüchlich" .disputed
  .all [approvalRequiredForTreatment f,
    fact treatmentApprovalDutyId "Eltern haben gerichtliche Genehmigung beantragt" f.parentsAppliedForApproval,
    compliantCommissionOpinion f t, notRebutted]

def familyCourtMustApproveTreatment (f : TreatmentProtectionFacts) (t : Tick) : Guard :=
  .all [approvalRequiredForTreatment f,
    fact treatmentApprovalDutyId "Eltern haben gerichtliche Genehmigung beantragt" f.parentsAppliedForApproval,
    .any [fact treatmentApprovalDutyId "Die bezeichnete Entscheidung entspricht dem Wohl des Kindes am besten"
        f.proposalBestForChildWelfare, welfarePresumptionForTreatment f t]]

def parentalTreatmentConsentPermitted (f : TreatmentProtectionFacts) (t : Tick) : Guard :=
  .all [cannotDeferUntilOwnDecision f,
    fact noDeferralId "Handelnde Eltern haben die sonst erforderliche elterliche Befugnis" f.qualifyingParentalAuthority,
    .any [.all [f.approvalEffective.byCutoff treatmentApprovalId "Wirksame familiengerichtliche Genehmigung liegt bereits vor" t,
        fact treatmentApprovalId "Genehmigung erfasst gerade diesen Fall" f.approvalCoversThisProposal],
      urgentTreatmentException f]]

structure RetentionFacts where
  legallyIdentifiedTreatingParty : Evidence := .unknown
  completedTreatmentInStatutoryCategory : Event := {}
  reachedStatutoryAge48End : Event := {}
  deriving Repr

def retentionDutyTriggered (f : RetentionFacts) (t : Tick) : Guard :=
  .all [fact archiveId "Behandelnde Person im Sinne des § 630a ist festgestellt" f.legallyIdentifiedTreatingParty,
    f.completedTreatmentInStatutoryCategory.byCutoff archiveId "Gesetzlich bezeichnete Behandlung ist erfolgt" t]

def retentionDutyContinues (f : RetentionFacts) (t : Tick) : Guard :=
  .all [retentionDutyTriggered f t,
    .deny (f.reachedStatutoryAge48End.byCutoff archiveId "Rechtlich ermittelter Aufbewahrungsendpunkt bei Vollendung des 48. Lebensjahres ist erreicht" t)]

inductive ReturnOrContactMatter where
  | returnOfChild | contact | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ReturnContactFacts where
  hasPersonalCustodyInThisMatter : Evidence := .unknown
  childWithheldFromParent : Evidence := .unknown
  withholdingIsWrongful : Evidence := .unknown
  activeStayOrderCoversWithholding : Evidence := .unknown
  contactMatterWithinRights : Evidence := .unknown
  characterizationOfDispute : ReturnOrContactMatter := .unknown
  legalParentPetition : Evidence := .unknown
  deriving Repr

def returnClaimBasis (f : ReturnContactFacts) : Guard :=
  .all [fact returnClaimId "Personensorge steht dem betrachteten Elternteil für diese Frage zu" f.hasPersonalCustodyInThisMatter,
    fact returnClaimId "Kind wird gerade einem Elternteil vorenthalten" f.childWithheldFromParent,
    fact returnClaimId "Vorenthaltung wäre außerhalb der gesondert geprüften Verbleibensanordnung widerrechtlich"
      f.withholdingIsWrongful]

def returnClaim (f : ReturnContactFacts) : Guard :=
  .all [returnClaimBasis f,
    absent temporaryStayId "Für das Kind und die Pflegeperson greift eine fortgeltende gerichtliche Verbleibensanordnung"
      f.activeStayOrderCoversWithholding]

def contactDeterminationPower (f : ReturnContactFacts) : Guard :=
  .all [fact determineContactId "Personensorge steht dem betrachteten Elternteil zu" f.hasPersonalCustodyInThisMatter,
    fact determineContactId "Konkrete Umgangsbestimmung liegt im rechtlich bestimmten Sorgerechtsumfang"
      f.contactMatterWithinRights]

def familyCourtDecidesReturnOrContact (f : ReturnContactFacts) : Guard :=
  .all [fact courtReturnContactId "Ein Elternteil hat einen maßgeblichen Antrag gestellt" f.legalParentPetition,
    fact courtReturnContactId "Streit betrifft Kindesherausgabe oder Umgangsbestimmung nach § 1632 Absatz 1 oder 2"
      (match f.characterizationOfDispute with
      | .returnOfChild | .contact => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)]

structure StayFacts where
  actuallyLivedInFamilyCareLongPeriod : Evidence := .unknown
  parentsWantRemovalFromCarer : Evidence := .unknown
  courtProceedsExOfficio : Evidence := .unknown
  carerApplies : Evidence := .unknown
  removalThreatensChildWelfareNow : Evidence := .unknown
  temporaryOrderEffective : Event := {}
  temporaryOrderCoversCaseAndTime : Evidence := .unknown
  proceedingsUnderTemporaryProvision : Evidence := .unknown
  offeredAppropriateCounselingAndSupport : Evidence := .unknown
  allowedDevelopmentalPeriodElapsed : Evidence := .unknown
  sustainableImprovementWithinPeriod : Evidence := .unknown
  highProbabilityOfNoFutureImprovement : Evidence := .unknown
  durableOrderRequiredForWelfare : Evidence := .unknown
  durableOrderEffective : Event := {}
  durableOrderStillInForceInThisCase : Evidence := .unknown
  deriving Repr

def stayProceedingsContext (f : StayFacts) : Guard :=
  .all [fact temporaryStayId "Das Kind lebt bereits seit längerer Zeit in Familienpflege"
      f.actuallyLivedInFamilyCareLongPeriod,
    fact temporaryStayId "Die Eltern wollen das Kind von dieser Pflegeperson wegnehmen" f.parentsWantRemovalFromCarer,
    .any [fact temporaryStayId "Das Gericht handelt von Amts wegen" f.courtProceedsExOfficio,
      fact temporaryStayId "Die Pflegeperson hat den Antrag gestellt" f.carerApplies]]

def courtMayOrderTemporaryStay (f : StayFacts) : Guard :=
  .all [stayProceedingsContext f,
    fact temporaryStayId "Die beabsichtigte Wegnahme gefährdet gegenwärtig das Kindeswohl" f.removalThreatensChildWelfareNow]

def courtMayOrderDurableStay (f : StayFacts) : Guard :=
  .all [courtMayOrderTemporaryStay f,
    fact durableStayId "Betroffen ist das Verfahren nach § 1632 Absatz 4 Satz 1" f.proceedingsUnderTemporaryProvision,
    fact prognosisId "Geeignete Beratungs- und Unterstützungsmaßnahmen wurden angeboten" f.offeredAppropriateCounselingAndSupport,
    fact prognosisId "Ein für die Entwicklung dieses Kindes vertretbarer Zeitraum ist verstrichen"
      f.allowedDevelopmentalPeriodElapsed,
    absent prognosisId "Die elterlichen Erziehungsverhältnisse haben sich innerhalb des Zeitraums nachhaltig verbessert"
      f.sustainableImprovementWithinPeriod,
    fact prognosisId "Nachhaltige Verbesserung ist mit hoher Wahrscheinlichkeit auch künftig nicht zu erwarten"
      f.highProbabilityOfNoFutureImprovement,
    fact durableNecessityId "Gerade die Daueranordnung ist zum Wohl des Kindes erforderlich" f.durableOrderRequiredForWelfare]

def temporaryStayInForce (f : StayFacts) (t : Tick) : Guard :=
  .all [f.temporaryOrderEffective.byCutoff temporaryStayId "Gerichtliche Anordnung zum vorläufigen Verbleib ist wirksam" t,
    fact temporaryStayId "Vorläufige Anordnung umfasst diese Situation" f.temporaryOrderCoversCaseAndTime,
    fact temporaryStayId "Die Gefahr durch Wegnahme dauert an" f.removalThreatensChildWelfareNow]

def durableStayInForce (f : StayFacts) (t : Tick) : Guard :=
  .all [f.durableOrderEffective.byCutoff durableStayId "Gerichtliche Daueranordnung ist wirksam" t,
    fact durableStayId "Gerichtliche Daueranordnung besteht im konkreten Fall weiterhin"
      f.durableOrderStillInForceInThisCase]

def actualStayOrder (f : StayFacts) (t : Tick) : Guard :=
  .any [temporaryStayInForce f t, durableStayInForce f t]

def returnClaimWithStayAssessment (f : ReturnContactFacts) (s : StayFacts) (t : Tick) : Guard :=
  .all [returnClaimBasis f, .deny (actualStayOrder s t)]

theorem establishedStayRefutesReturnClaim (f : ReturnContactFacts) (s : StayFacts) (t : Tick) :
    (actualStayOrder s t).Holds true → (returnClaimWithStayAssessment f s t).Holds false := by
  intro stay
  exact Or.inr stay

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String := { id, sources, subject, outcome, guard }

def custodianBranches (s : String) (f : CustodianFacts) (t : Tick) : List (Branch String) :=
  [branch s "appointed-custodian-exclusive-scope" [appointedCustodianId]
      "Die elterliche Sorge erstreckt sich wegen der Pflegerbestellung nicht auf diesen zugewiesenen Bereich"
      (custodianDisplacesParents f t),
    branch s "parents-retain-scope" [appointedCustodianId] "Elterliche Sorge für den betrachteten Bereich ist von der Pflegerbestellung unberührt"
      (parentsRetainMatter f t),
    branch s "mixed-scope-dispute" [courtMixedMatterId] "Das Familiengericht entscheidet über die gemischte Sorgefrage bei fehlender Einigung"
      (familyCourtDecidesMixedMatter f t)]

def fosterTransferBranches (s : String) (f : FosterTransferFacts) (t : Tick) : List (Branch String) :=
  [branch s "foster-transfer-possible" [fosterTransferId, consentToFosterTransferId]
      "Das Familiengericht kann die bezeichnete Sorgeangelegenheit auf die Pflegeperson übertragen"
      (courtMayTransferFosterCareScope f),
    branch s "consented-carer-application" [consentToFosterTransferId]
      "Die Pflegeperson hat den Antrag mit der erforderlichen elterlichen Zustimmung gestellt" (carerApplication f),
    branch s "foster-carer-custodian-rights" [fosterCustodianPowersId]
      "Die Pflegeperson hat in dieser übertragenen Angelegenheit die Rechte eines Pflegers" (carerHasCustodianRole f t),
    branch s "foster-carer-custodian-duties" [fosterCustodianPowersId]
      "Die Pflegeperson hat in dieser übertragenen Angelegenheit die Pflichten eines Pflegers" (carerHasCustodianRole f t)]

def upbringingBranches (s : String) (f : CareScopeFacts) : List (Branch String) :=
  let fields := [PersonalActivity.care, .upbringing, .supervision, .residenceDetermination].zipIdx
  let protections := [ForbiddenUpbringing.violence, .corporalPunishment, .emotionalHarm, .degradingMeasure].zipIdx
  fields.flatMap (fun (item, i) =>
    [branch s s!"personal-care-right-{i}" [personalCareId] s!"Recht des Sorgeberechtigten auf {item.description}"
        (personalCareResponsibilities f),
      branch s s!"personal-care-duty-{i}" [personalCareId] s!"Pflicht des Sorgeberechtigten zur {item.description}"
        (personalCareResponsibilities f)]) ++
  protections.map (fun (item, i) => branch s s!"protected-upbringing-{i}" [nonViolentCareId]
    s!"Pflege und Erziehung des Kindes müssen {item.description} ausschließen" (childProtectedInUpbringing f)) ++
  [branch s "court-assistance" [supportParentsId] "Das Familiengericht hat die Eltern bei dieser Personensorge zu unterstützen"
      (courtAssistanceRequired f),
    branch s "aptitude-and-preference" [educationalConsiderationId] "Die Eltern berücksichtigen insbesondere Eignung und Neigung des Kindes"
      (accountForAptitudeAndPreference f),
    branch s "qualified-advice" [educationalAdviceId] "Bei den Zweifeln soll der Rat einer Lehrkraft oder anderen geeigneten Person eingeholt werden"
      (adviceShouldBeSought f)]

def restrictionBranches (s : String) (f : RestrictionFacts) (t : Tick) : List (Branch String) :=
  [branch s "placement-approval-baseline" [placementApprovalId]
      "Die bezeichnete Unterbringung unterliegt grundsätzlich der Genehmigung des Familiengerichts" (placementCovered f),
    branch s "institutional-approval-baseline" [institutionRestrictionId]
      "Die bezeichnete Maßnahme in der Einrichtung unterliegt grundsätzlich der Genehmigung des Familiengerichts"
      (institutionalMeasureCovered f),
    branch s "institutional-safeguards" [correspondingSafeguardsId, placementNecessityId, delayDangerId, subsequentApprovalId]
      "Bei dieser Maßnahme gelten Notwendigkeit, Eilausnahme und Nachholpflicht entsprechend"
      (institutionalMeasureCovered f),
    branch s "substantial-danger-example" [placementNecessityId]
      "Festgestellte erhebliche Gefährdung ist ein gesetzlich genannter Anlass für die Kindeswohlprüfung"
      (.all [restrictionCovered f, fact placementNecessityId "Erhebliche Gefahr im Sinne des gesetzlichen Beispiels liegt vor"
        f.substantialDangerExample]),
    branch s "continued-necessity" [placementNecessityId]
      "Der derzeitige Kindeswohlgrund und das Fehlen anderer geeigneter Abhilfe sind festgestellt"
      (continuedProtectionNeed f),
    branch s "current-approved-protection" [placementApprovalId, placementNecessityId, institutionRestrictionId]
      "In der konkret genehmigten Zeit und nur solange die Voraussetzungen fortbestehen liegt der rechtliche Genehmigungszweig vor"
      (restrictionUnderApproval f t),
    branch s "urgent-restriction-exception" [delayDangerId, placementNecessityId, correspondingSafeguardsId]
      "Die Voraussetzung der Eilausnahme von der vorgängigen Genehmigung ist aktuell belegt"
      (restrictionDuringDangerFromDelay f t),
    branch s "prompt-subsequent-approval-required" [subsequentApprovalId, correspondingSafeguardsId]
      "Nach diesem genehmigungslosen Eilbeginn ist die Genehmigung unverzüglich nachzuholen"
      (subsequentApprovalDuty f t),
    branch s "prompt-subsequent-approval-obtained" [subsequentApprovalId]
      "Die Genehmigung wurde im Eilfall unverzüglich nachgeholt"
      (.all [subsequentApprovalDuty f t, approvalEffectiveForRestriction f t,
        fact subsequentApprovalId "Genehmigung wurde rechtlich unverzüglich nachgeholt" f.subsequentApprovalPromptlyObtained])]

def sterilisationBranches (s : String) (f : SterilisationScopeFacts) : List (Branch String) :=
  [branch s "sterilisation-no-parent-consent" [sterilisationParentId] "Eltern haben keine Einwilligungsbefugnis"
      (sterilisationConsentExcluded f),
    branch s "sterilisation-no-child-consent" [sterilisationChildId] "Das Kind selbst kann in die bezeichnete Handlung nicht einwilligen"
      (sterilisationConsentExcluded f),
    branch s "sterilisation-no-1809" [sterilisationNoCustodianId] "Die Ergänzungspflegschaft nach § 1809 ist hier ausgeschlossen"
      (sterilisationConsentExcluded f)]

def limitedConsentBranches (s : String) (f : LimitedConsentFacts) : List (Branch String) :=
  [branch s "limited-scope-consent" [limitedConsentId, welfareBoundaryId]
      "Eine Einwilligungsbefugnis besteht in diesem genau bezeichneten Personensorgebereich" (limitedConsentPower f),
    branch s "limited-scope-welfare-bar" [welfareBoundaryId]
      "Die Gefahr für das Kindeswohl schließt die besondere Einwilligungsbefugnis aus" (limitedConsentBlockedByWelfare f),
    branch s "qualifying-designee" [professionalExceptionId]
      "Für die bezeichnete Person ist allein der besondere rechtliche Ausnahmebereich nach Absatz 2 belegt"
      (eligibleReligiousDesignee f)]

private def commissionBranches (s : String) (f : CommissionFacts) : List (Branch String) :=
  let recommended := [
    (treatingMemberId, "Behandelnde Person"), (secondDoctorId, "Weitere ärztliche Person"),
    (psychologicalMemberId, "Person mit gesetzlich bezeichneter psychologischer Qualifikation"),
    (ethicalMemberId, "Person mit gesetzlich bezeichneter Ethikqualifikation")]
  let binding := [
    (specializationsId, "Unterschiedliche kinderheilkundliche Spezialisierungen"),
    (pediatricSpecialistId, "Gesetzlich bestimmte Schwerpunktqualifikation"),
    (outsideMemberId, "Zusätzliche ärztliche Person nicht in der vorgesehenen Einrichtung beschäftigt"),
    (membersExperienceId, "Gesetzlich erwartete Erfahrung sämtlicher Mitglieder")]
  (recommended.zip (commissionRecommendedMembers f)).map (fun ((id, title), guard) =>
    branch s id [advisoryBodyId, id] ("Sollbesetzung festgestellt · " ++ title) guard) ++
  (binding.zip (commissionBindingConditions f)).map (fun ((id, title), guard) =>
    branch s id [id] ("Verbindliches Merkmal belegt · " ++ title) guard) ++
  [branch s "advisor-should-be-involved" [optionalAdvisorId] "Auf den Elternwunsch soll die bezeichnete Beratungsperson beteiligt werden"
      (advisoryInvolvementShouldOccur f),
    branch s "advisory-body-qualifies" [advisoryBodyId, optionalAdvisorId] "Gremium erfüllt die geprüften personellen Anforderungen"
      (commissionQualifies f)]

def writtenOpinionBranches (s : String) (f : OpinionFacts) : List (Branch String) :=
  let topics := [
    (identifiesMembersId, "Mitglieder und Befähigung"), (describesAgeVariantId, "Alter und betroffenes gesetzliches Merkmal"),
    (recordsSubjectId, "Bezeichneter Gegenstand und Indikation"), (explainsWelfareId, "Kindeswohlbegründung und vergleichende Risikobeurteilung"),
    (describesDiscussionId, "Gespräche, Aufklärung und Beratung"), (advisorConversationId, "Beratung durch die Beratungsperson"),
    (child'sViewId, "Willensbildung und Wille des Kindes"), (advisorPositionId, "Stellung der beteiligten Beratungsperson")]
  (topics.zip (opinionRequiredTopics f)).map (fun ((id, title), guard) =>
    branch s id [opinionContentId, id] ("Pflichtangabe dokumentiert · " ++ title) guard) ++
  [branch s "opinion-signed-by-all" [allSignId] "Alle Mitglieder haben die Stellungnahme unterschrieben"
      (fact allSignId "Alle Mitglieder haben unterschrieben" f.allMembersSigned),
    branch s "opinion-form-and-content" [opinionContentId, allSignId] "Geschriebene Stellungnahme erfüllt die geprüften Inhalts- und Unterschriftserfordernisse"
      (opinionFormAndContents f)]

def treatmentBranches (s : String) (f : TreatmentProtectionFacts) (t : Tick) : List (Branch String) :=
  [branch s "no-consent-authority" [forbiddenTreatmentId] "Personensorge umfasst keine Einwilligung in die gesetzlich verbotene Fallgestaltung"
      (consentAndSelfPerformanceProhibited f),
    branch s "no-self-performance-authority" [forbiddenTreatmentId] "Personensorge umfasst keine eigene Durchführung in dieser Fallgestaltung"
      (consentAndSelfPerformanceProhibited f),
    branch s "cannot-defer-consent" [noDeferralId] "Aufschub bis zur selbstbestimmten Entscheidung ist im bezeichneten rechtlichen Ausnahmebereich ausgeschlossen"
      (cannotDeferUntilOwnDecision f),
    branch s "treatment-no-1809" [treatmentNoCustodianId] "Ergänzungspflegschaft nach § 1809 ist im bezeichneten Fall nicht anwendbar"
      (operativeConsentContext f),
    branch s "treatment-approval-required" [treatmentApprovalId] "Elterliche Einwilligung bedarf der familiengerichtlichen Genehmigung"
      (approvalRequiredForTreatment f),
    branch s "treatment-urgent-exception" [treatmentUrgencyId] "Die Gefahr für Leben oder Gesundheit trägt die Ausnahme von der gerichtlichen Genehmigung"
      (urgentTreatmentException f),
    branch s "court-must-approve-treatment" [treatmentApprovalDutyId, treatmentPresumptionId]
      "Bei den geprüften Voraussetzungen ist auf Antrag der Eltern die gerichtliche Genehmigung zu erteilen"
      (familyCourtMustApproveTreatment f t),
    branch s "welfare-presumption-for-treatment" [treatmentPresumptionId, advisoryBodyId, opinionContentId, allSignId]
      "Die vorgelegte Stellungnahme stützt die widerlegliche Vermutung der besten Entscheidung für das Kindeswohl"
      (welfarePresumptionForTreatment f t),
    branch s "parental-treatment-consent" [noDeferralId, treatmentApprovalId, treatmentUrgencyId]
      "Die gesetzlichen rechtlichen Voraussetzungen der elterlichen Einwilligung sind im betrachteten Bereich belegt"
      (parentalTreatmentConsentPermitted f t)]

def retentionBranches (s : String) (f : RetentionFacts) (t : Tick) : List (Branch String) :=
  [branch s "retention-to-statutory-age" [archiveId] "Behandelnde Person hat die Akte bis zum gesetzlich bestimmten Tag der Vollendung des 48. Lebensjahrs aufzubewahren"
      (retentionDutyTriggered f t),
    branch s "retention-still-current" [archiveId] "Aufbewahrungsfrist ist zum Beurteilungszeitpunkt noch nicht abgelaufen" (retentionDutyContinues f t)]

def returnContactBranches (s : String) (f : ReturnContactFacts) : List (Branch String) :=
  [branch s "return-claim" [returnClaimId] "Sorgeberechtigter hat im bezeichneten Fall einen Herausgabeanspruch"
      (returnClaim f),
    branch s "determine-contact" [determineContactId] "Personensorgeberechtigter kann in der bezeichneten Frage den Umgang mit Wirkung für und gegen Dritte bestimmen"
      (contactDeterminationPower f),
    branch s "return-contact-court" [courtReturnContactId] "Das Familiengericht entscheidet auf Antrag über den bezeichneten Streit"
      (familyCourtDecidesReturnOrContact f)]

def stayBranches (s : String) (f : StayFacts) (t : Tick) : List (Branch String) :=
  [branch s "temporary-stay-order-available" [temporaryStayId]
      "Das Familiengericht kann den Verbleib anordnen, solange die Wegnahmegefährdung besteht" (courtMayOrderTemporaryStay f),
    branch s "temporary-stay-order-effective" [temporaryStayId] "Vorläufige Verbleibensanordnung gilt in diesem Gefährdungszeitraum"
      (temporaryStayInForce f t),
    branch s "durable-order-available" [durableStayId, prognosisId, durableNecessityId]
      "Das Familiengericht kann im gleichen Verfahren zusätzlich einen Verbleib auf Dauer anordnen" (courtMayOrderDurableStay f),
    branch s "durable-order-effective" [durableStayId] "Daueranordnung besteht für das bezeichnete Kind weiterhin" (durableStayInForce f t)]

private def exactCustodianScope : CustodianFacts := {
  custodianAppointed := Event.known 8, appointmentStillInForce := .yes, authorityContinuesForMatter := .yes,
  parentalCustodyOtherwiseApplies := .yes, custodianHoldsPersonalCare := .yes,
  custodianHoldsPropertyCare := .no, matterAffectsPersonalCare := .yes, matterAffectsPropertyCare := .yes,
  parentsAndCustodianCannotAgree := .yes }

private def beyondCustodian : CustodianFacts := {
  exactCustodianScope with
  authorityContinuesForMatter := .no, custodianHoldsPersonalCare := .no, matterAffectsPropertyCare := .no }

private def mixedWithSeparateScopes : CustodianFacts := {
  exactCustodianScope with authorityContinuesForMatter := .no }

private def settledMixedMatter : CustodianFacts := { exactCustodianScope with parentsAndCustodianCannotAgree := .no }

private def carerTransfer : FosterTransferFacts := {
  parentsPlacedInFamilyCareForLongPeriod := .yes, applicationByParents := .no, applicationByFosterCarer := .yes,
  parentsConsentToCarerApplication := .yes, transferEffectiveAt := Event.known 12, transferIncludesMatter := .yes }

private def disallowedTransfer : FosterTransferFacts := {
  carerTransfer with parentsConsentToCarerApplication := .no, transferEffectiveAt := noEvent }

private def parentsTransfer : FosterTransferFacts := {
  disallowedTransfer with applicationByParents := .yes, applicationByFosterCarer := .no }

private def ordinaryCare : CareScopeFacts := {
  relevantPersonalCareEntitlement := .yes, affectedChildIsMinor := .yes, careOrUpbringingContext := .yes,
  parentsAppliedForAssistance := .yes, suitableForFamilyCourtAssistance := .yes,
  vocationalMatter := .yes, doubtsInVocationalMatter := .yes }

private def adviceOpen : CareScopeFacts := {
  ordinaryCare with doubtsInVocationalMatter := .unknown, suitableForFamilyCourtAssistance := .no }

private def ordinaryRestriction : RestrictionFacts := {
  childAffected := .yes, restrictionKind := .deprivationInPlacement, legalDeprivationOfLiberty := .yes,
  necessaryForChildWelfareNow := .yes, availableOtherAdequateResponse := .no, substantialDangerExample := .yes,
  approvalEffective := Event.known 9, orderCoversThisCaseAndTime := .yes, facesDangerFromDelayNow := .no,
  restrictionBegunWithoutApproval := noEvent }

private def alternativeRemedy : RestrictionFacts := { ordinaryRestriction with availableOtherAdequateResponse := .yes }

private def threatGone : RestrictionFacts := { ordinaryRestriction with necessaryForChildWelfareNow := .no }

private def approvalExpired : RestrictionFacts := { ordinaryRestriction with orderCoversThisCaseAndTime := .no }

private def urgentRestriction : RestrictionFacts := {
  ordinaryRestriction with
  approvalEffective := Event.known 12, facesDangerFromDelayNow := .yes,
  restrictionBegunWithoutApproval := Event.known 7, subsequentApprovalPromptlyObtained := .yes }

private def urgencyUnknown : RestrictionFacts := { urgentRestriction with facesDangerFromDelayNow := .unknown }

private def institutional : RestrictionFacts := {
  ordinaryRestriction with
  restrictionKind := .institutionalMeasure, qualifyingInstitution := .yes,
  prolonged := .no, regular := .yes, inappropriateForAge := .yes }

private def ageAppropriate : RestrictionFacts := { institutional with inappropriateForAge := .no }

private def narrowLegalCategory : LimitedConsentFacts := {
  relevantParentalPersonalCare := .yes, applicableChildStatus := .yes, medicalNecessity := .no,
  childHasUnderstandingAndJudgment := .no, professionallyCompliantAsLegallyAssessed := .yes,
  welfareEndangeredDespitePurpose := .no, consentForTheCaseWasGiven := .yes,
  withinLegallyDeterminedFirstSixMonths := .yes, designatedByReligiousSociety := .yes,
  prescribedSpecificQualification := .yes, isDoctor := .no, comparableQualificationLegallyEstablished := .yes }

private def fullCommission : CommissionFacts := {
  includesTreatingParty630a := .yes, hasFurtherMedicalMember := .yes, includesQualifiedPsychologicalMember := .yes,
  includesEthicsQualifiedMember := .yes, distinctPediatricSpecializations := .yes, includesDesignatedSpecialist := .yes,
  extraMedicalMemberOutsideFacility := .yes, allMembersHaveRequiredExperience := .yes,
  parentsRequestedAdvisor := .yes, requestedAdvisorInvolvedAsPrescribed := .yes,
  lawfulDeviationFromAdvisoryStandards := .no }

private def lawfulCommissionDeviation : CommissionFacts := {
  fullCommission with
  includesEthicsQualifiedMember := .no, requestedAdvisorInvolvedAsPrescribed := .no,
  lawfulDeviationFromAdvisoryStandards := .yes }

private def bindingCommissionDefect : CommissionFacts := {
  lawfulCommissionDeviation with extraMedicalMemberOutsideFacility := .no }

private def completeOpinion : OpinionFacts := {
  addressesConcreteProposal := .yes, supportsProposal := .yes, submittedToCourt := Event.known 12,
  identifiesMembersAndQualifications := .yes, describesAgeAndVariant := .yes, recordsSubjectAndIndication := .yes,
  explainsWelfareAndRiskAssessment := .yes, describesDiscussionsAndCounseling := .yes, statesWhetherAdvisorCounseled := .yes,
  describesChildsAbilityAndView := .yes, statesWhetherAdvisorSupports := .yes,
  allMembersSigned := .yes, otherRequiredContentReviewed := .yes }

private def qualifiedApproval : TreatmentProtectionFacts := {
  protectedMinorWithVariant := .yes, childCanConsent := .no,
  aimsToAlignAppearance := .yes, additionalReasonForTreatment := .yes,
  qualifyingOperativeCategory := .yes, possibleAlignmentEffect := .yes,
  canWaitForSelfDeterminedDecision := .no, qualifyingParentalAuthority := .yes,
  approvalEffective := Event.known 16, approvalCoversThisProposal := .yes,
  lifeOrHealthDanger := .no, necessaryToAvertDanger := .no, canWaitForCourtApproval := .yes,
  parentsAppliedForApproval := .yes, proposalBestForChildWelfare := .unknown,
  commission := fullCommission, opinion := completeOpinion }

private def urgentProtection : TreatmentProtectionFacts := {
  qualifiedApproval with
  approvalEffective := noEvent, lifeOrHealthDanger := .yes, necessaryToAvertDanger := .yes, canWaitForCourtApproval := .no }

private def exclusiveProhibitedPurpose : TreatmentProtectionFacts := { urgentProtection with additionalReasonForTreatment := .no }

private def possibleDeferral : TreatmentProtectionFacts := { urgentProtection with canWaitForSelfDeterminedDecision := .yes }

private def missingSignature : TreatmentProtectionFacts := {
  qualifiedApproval with approvalEffective := noEvent, opinion := { completeOpinion with allMembersSigned := .no } }

private def missingTopic : TreatmentProtectionFacts := {
  qualifiedApproval with approvalEffective := noEvent, opinion := { completeOpinion with describesChildsAbilityAndView := .no } }

private def assessmentRefutesOpinion : TreatmentProtectionFacts := {
  qualifiedApproval with approvalEffective := noEvent, proposalBestForChildWelfare := .no }

private def paperworkOutsideProcedure : RetentionFacts := {
  legallyIdentifiedTreatingParty := .yes, completedTreatmentInStatutoryCategory := Event.known 10,
  reachedStatutoryAge48End := Event.known 48 }

private def wrongfulWithholding : ReturnContactFacts := {
  hasPersonalCustodyInThisMatter := .yes, childWithheldFromParent := .yes, withholdingIsWrongful := .yes,
  activeStayOrderCoversWithholding := .no, contactMatterWithinRights := .yes,
  characterizationOfDispute := .returnOfChild, legalParentPetition := .yes }

private def onlyContact : ReturnContactFacts := {
  wrongfulWithholding with childWithheldFromParent := .no, characterizationOfDispute := .contact }

private def temporaryAndExtended : StayFacts := {
  actuallyLivedInFamilyCareLongPeriod := .yes, parentsWantRemovalFromCarer := .yes,
  courtProceedsExOfficio := .no, carerApplies := .yes, removalThreatensChildWelfareNow := .yes,
  temporaryOrderEffective := Event.known 14, temporaryOrderCoversCaseAndTime := .yes,
  proceedingsUnderTemporaryProvision := .yes, offeredAppropriateCounselingAndSupport := .yes,
  allowedDevelopmentalPeriodElapsed := .yes, sustainableImprovementWithinPeriod := .no,
  highProbabilityOfNoFutureImprovement := .yes, durableOrderRequiredForWelfare := .yes,
  durableOrderEffective := Event.known 18, durableOrderStillInForceInThisCase := .yes }

private def changedWelfare : StayFacts := { temporaryAndExtended with removalThreatensChildWelfareNow := .no }

private def probableRecovery : StayFacts := { temporaryAndExtended with highProbabilityOfNoFutureImprovement := .no }

private def unknownAssistance : StayFacts := { temporaryAndExtended with offeredAppropriateCounselingAndSupport := .unknown }

private def noOrders : StayFacts := {
  temporaryAndExtended with temporaryOrderEffective := noEvent, durableOrderEffective := noEvent }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem custodianAndFosterCases :
    (custodianDisplacesParents exactCustodianScope 12).established = true ∧
    (parentsRetainMatter beyondCustodian 12).established = true ∧
    (familyCourtDecidesMixedMatter mixedWithSeparateScopes 12).established = true ∧
    (familyCourtDecidesMixedMatter settledMixedMatter 12).established false = true ∧
    (courtMayTransferFosterCareScope disallowedTransfer).established false = true ∧
    (courtMayTransferFosterCareScope parentsTransfer).established = true ∧
    (courtMayTransferFosterCareScope carerTransfer).established = true ∧
    (carerHasCustodianRole carerTransfer 11).established false = true ∧
    (carerHasCustodianRole carerTransfer 12).established = true := by decide

theorem careAndAdviceCases :
    (personalCareResponsibilities ordinaryCare).established = true ∧
    (childProtectedInUpbringing ordinaryCare).established = true ∧
    (childProtectedInUpbringing { ordinaryCare with relevantPersonalCareEntitlement := .no }).established = true ∧
    (courtAssistanceRequired ordinaryCare).established = true ∧
    (courtAssistanceRequired adviceOpen).established false = true ∧
    (accountForAptitudeAndPreference adviceOpen).established = true ∧
    (adviceShouldBeSought ordinaryCare).established = true ∧ unresolved (adviceShouldBeSought adviceOpen) = true := by decide

theorem libertyProtectionCases :
    (restrictionUnderApproval ordinaryRestriction 10).established = true ∧
    (restrictionUnderApproval alternativeRemedy 10).established false = true ∧
    (restrictionUnderApproval threatGone 10).established false = true ∧
    (restrictionUnderApproval approvalExpired 10).established false = true ∧
    (restrictionDuringDangerFromDelay urgentRestriction 10).established = true ∧
    (subsequentApprovalDuty urgentRestriction 10).established = true ∧
    (restrictionDuringDangerFromDelay urgentRestriction 12).established false = true ∧
    (restrictionUnderApproval urgentRestriction 12).established = true ∧
    unresolved (restrictionDuringDangerFromDelay urgencyUnknown 10) = true ∧
    (institutionalMeasureCovered institutional).established = true ∧
    (restrictionCovered ageAppropriate).established false = true := by decide

theorem limitedAuthorityCases :
    (sterilisationConsentExcluded ⟨.yes, .yes⟩).established = true ∧
    (limitedConsentPower narrowLegalCategory).established = true ∧
    (limitedConsentBlockedByWelfare { narrowLegalCategory with welfareEndangeredDespitePurpose := .yes }).established = true ∧
    (limitedConsentPower { narrowLegalCategory with welfareEndangeredDespitePurpose := .yes }).established false = true ∧
    (limitedConsentPower { narrowLegalCategory with childHasUnderstandingAndJudgment := .yes }).established false = true ∧
    (eligibleReligiousDesignee narrowLegalCategory).established = true ∧
    (eligibleReligiousDesignee { narrowLegalCategory with withinLegallyDeterminedFirstSixMonths := .no }).established false = true ∧
    unresolved (eligibleReligiousDesignee { narrowLegalCategory with comparableQualificationLegallyEstablished := .unknown }) = true := by decide

theorem treatmentLimitsAndTimeCases :
    (consentAndSelfPerformanceProhibited exclusiveProhibitedPurpose).established = true ∧
    (parentalTreatmentConsentPermitted exclusiveProhibitedPurpose 18).established false = true ∧
    (urgentTreatmentException possibleDeferral).established false = true ∧
    (parentalTreatmentConsentPermitted urgentProtection 18).established = true ∧
    (approvalRequiredForTreatment qualifiedApproval).established = true ∧
    (parentalTreatmentConsentPermitted qualifiedApproval 15).established false = true ∧
    (parentalTreatmentConsentPermitted qualifiedApproval 16).established = true := by decide

theorem compositionAndOpinionCases :
    (commissionQualifies fullCommission).established = true ∧
    (commissionQualifies lawfulCommissionDeviation).established = true ∧
    (commissionQualifies bindingCommissionDefect).established false = true ∧
    (opinionFormAndContents completeOpinion).established = true ∧
    (opinionFormAndContents missingSignature.opinion).established false = true ∧
    (opinionFormAndContents missingTopic.opinion).established false = true ∧
    (welfarePresumptionForTreatment qualifiedApproval 14).established = true ∧
    (welfarePresumptionForTreatment missingSignature 14).established false = true ∧
    unresolved (familyCourtMustApproveTreatment missingSignature 14) = true ∧
    (familyCourtMustApproveTreatment qualifiedApproval 14).established = true ∧
    (familyCourtMustApproveTreatment assessmentRefutesOpinion 14).established false = true := by decide

theorem treatmentRetentionCases :
    (retentionDutyTriggered paperworkOutsideProcedure 9).established false = true ∧
    (retentionDutyContinues paperworkOutsideProcedure 30).established = true ∧
    (retentionDutyContinues paperworkOutsideProcedure 48).established false = true ∧
    unresolved (retentionDutyContinues { paperworkOutsideProcedure with reachedStatutoryAge48End := {} } 30) = true := by decide

theorem returnAndStayCases :
    (returnClaim wrongfulWithholding).established = true ∧
    (returnClaim { wrongfulWithholding with activeStayOrderCoversWithholding := .yes }).established false = true ∧
    (contactDeterminationPower onlyContact).established = true ∧
    (familyCourtDecidesReturnOrContact onlyContact).established = true ∧
    (familyCourtDecidesReturnOrContact { onlyContact with legalParentPetition := .no }).established false = true ∧
    (courtMayOrderDurableStay temporaryAndExtended).established = true ∧
    (temporaryStayInForce temporaryAndExtended 13).established false = true ∧
    (temporaryStayInForce temporaryAndExtended 14).established = true ∧
    (temporaryStayInForce changedWelfare 19).established false = true ∧
    (durableStayInForce changedWelfare 19).established = true ∧
    (courtMayOrderDurableStay probableRecovery).established false = true ∧
    unresolved (courtMayOrderDurableStay unknownAssistance) = true ∧
    (returnClaimWithStayAssessment wrongfulWithholding temporaryAndExtended 19).established false = true ∧
    (returnClaimWithStayAssessment { wrongfulWithholding with activeStayOrderCoversWithholding := .unknown }
      noOrders 19).established = true := by decide

/-- Eine im Fall belegte § 1631e Absatz 1-Sperre widerlegt die Einwilligungsbefugnis
    sowohl mit gerichtlicher Genehmigung als auch unter Berufung auf den Eilzweig. -/
theorem prohibitedPurposeBlocksParentalConsent (f : TreatmentProtectionFacts) (t : Tick) :
    (consentAndSelfPerformanceProhibited f).Holds true → (parentalTreatmentConsentPermitted f t).Holds false := by
  intro prohibition
  exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr prohibition))))

private def demo (id description : String) (findings : List (Branch String)) (t : Tick := 18) : PackageCase :=
  { id, description, findings, asOf := some t }

private def custodyCase (id text : String) (f : CustodianFacts) : PackageCase :=
  demo id text (custodianBranches "Sorgeangelegenheit A für Kind K" f 18)

private def fosterCase (id text : String) (f : FosterTransferFacts) (t : Tick := 18) : PackageCase :=
  demo id text (fosterTransferBranches "Pflegeperson P und Sorgeangelegenheit A" f t) t

private def restrictionCase (id text : String) (f : RestrictionFacts) (t : Tick := 10) : PackageCase :=
  demo id text (restrictionBranches "Rechtlich beurteilte Schutzmaßnahme zu Kind K" f t) t

private def limitedCase (id text : String) (f : LimitedConsentFacts) : PackageCase :=
  demo id text (limitedConsentBranches "Besonderer Einwilligungsbereich betreffend Kind K" f)

private def treatmentCase (id text : String) (f : TreatmentProtectionFacts) (t : Tick := 18)
    (includeOpinion : Bool := false) : PackageCase :=
  let findings := treatmentBranches "Rechtliche Einwilligung betreffend Kind K" f t
  let paperwork := if includeOpinion then
    commissionBranches "Interdisziplinäre Kommission" f.commission ++ writtenOpinionBranches "Gerichtlich vorgelegte Stellungnahme" f.opinion
    else []
  demo id text (findings ++ paperwork) t

private def stayCase (id text : String) (f : StayFacts) (t : Tick := 19) : PackageCase :=
  demo id text (stayBranches "Verbleib des Kindes K bei Pflegeperson P" f t) t

private def assessedReturnCase (id text : String) (s : StayFacts) : PackageCase :=
  let f := { wrongfulWithholding with activeStayOrderCoversWithholding := .unknown }
  demo id text (stayBranches "Verbleib des Kindes K bei Pflegeperson P" s 19 ++
    [branch "Herausgabe des Kindes K" "return-claim-assessed-with-stay" [returnClaimId, temporaryStayId, durableStayId]
      "Herausgabeanspruch unter Berücksichtigung der in dieser Situation wirksamen gerichtlichen Anordnungen"
      (returnClaimWithStayAssessment f s 19)]) 19

def package : Package := {
  id := "personal-custody-scope", title := "Umfang und Schutzgrenzen der Personensorge nach §§ 1630–1632 BGB", cases := [
    custodyCase "SCOPE-CUSTODIAN-IN-SCOPE" "Wirksame Pflegerbestellung umfasst genau die bezeichnete Sorgeangelegenheit." exactCustodianScope,
    custodyCase "SCOPE-CUSTODIAN-OUTSIDE" "Eine andere Sorgeangelegenheit liegt außerhalb der Pflegerbestellung." beyondCustodian,
    custodyCase "SCOPE-CUSTODIAN-MIXED" "Personensorge im Bereich des Pflegers und elterliche Vermögenssorge sind betroffen. Eltern und Pfleger können sich nicht einigen." mixedWithSeparateScopes,
    custodyCase "SCOPE-CUSTODIAN-AGREED" "Im gemischten Fall haben sich Eltern und Pfleger geeinigt." settledMixedMatter,
    fosterCase "SCOPE-FOSTER-CARER-CONSENT" "Pflegeperson beantragt die Übertragung nach länger geplanter Familienpflege; die Eltern stimmen zu. Die Übertragung ist wirksam." carerTransfer,
    fosterCase "SCOPE-FOSTER-CARER-NO-CONSENT" "Eltern lehnen die Übertragung auf Antrag der Pflegeperson ausdrücklich ab." disallowedTransfer,
    fosterCase "SCOPE-FOSTER-PARENTS-APPLY" "Maßgeblich sorgeberechtigte Eltern beantragen nach längerer Familienpflege die Übertragung. Ein Beschluss liegt noch nicht vor." parentsTransfer,
    demo "SCOPE-CARE" "Personensorge, gewaltfreie Erziehung, gerichtliche Unterstützung und Ausbildung sind Gegenstand der festgestellten Rechtsfragen."
      (upbringingBranches "Personensorge für Kind K" ordinaryCare),
    demo "SCOPE-CARE-OPEN" "Ob in der Ausbildungsfrage Zweifel bestehen, bleibt offen. Der Fall ist für gerichtliche Unterstützung ungeeignet."
      (upbringingBranches "Personensorge für Kind K" adviceOpen),
    restrictionCase "SCOPE-LIBERTY-APPROVED" "Die rechtlich erfasste Unterbringung ist genehmigt. Die Kindeswohlvoraussetzungen bestehen fort." ordinaryRestriction,
    restrictionCase "SCOPE-LIBERTY-ALTERNATIVE" "Der Gefahr kann durch andere öffentliche Hilfe begegnet werden." alternativeRemedy,
    restrictionCase "SCOPE-LIBERTY-NEED-ENDED" "Die Erforderlichkeit zum Kindeswohl ist im Beurteilungszeitpunkt entfallen." threatGone,
    restrictionCase "SCOPE-LIBERTY-ORDER-EXPIRED" "Die Genehmigung deckt den betrachteten Zeitraum ausdrücklich nicht mehr ab." approvalExpired,
    restrictionCase "SCOPE-LIBERTY-URGENT" "Mit dem Aufschub ist Gefahr verbunden. Eine Genehmigung liegt am Bewertungszeitpunkt noch nicht vor." urgentRestriction,
    restrictionCase "SCOPE-LIBERTY-APPROVAL-OBTAINED" "Im gesetzlich erfassten Eilfall wurde die Genehmigung unverzüglich nachgeholt." urgentRestriction 12,
    restrictionCase "SCOPE-LIBERTY-URGENCY-OPEN" "Für die gesetzlich erfasste Maßnahme ist die Gefahr durch Aufschub ungeklärt." urgencyUnknown,
    restrictionCase "SCOPE-LIBERTY-INSTITUTION" "Die rechtlich freiheitsentziehende Maßnahme erfolgt in einer gesetzlichen Einrichtung regelmäßig und in nicht altersgerechter Weise." institutional,
    restrictionCase "SCOPE-LIBERTY-AGE-APPROPRIATE" "Die geprüfte regelmäßige Einrichtungsmaßnahme ist rechtlich altersgerecht." ageAppropriate,
    demo "SCOPE-STERILISATION-BAR" "Die gesetzlich bezeichnete Fallkategorie und das betroffene Kind stehen fest."
      (sterilisationBranches "Einwilligungsbefugnis für die gesetzlich bezeichnete Kategorie" ⟨.yes, .yes⟩),
    limitedCase "SCOPE-LIMITED-CONSENT" "Die gesetzlichen Voraussetzungen im bezeichneten Sorgebereich sind fachlich festgestellt, einschließlich Alter und Befähigung für die rechtliche Sonderzuständigkeit." narrowLegalCategory,
    limitedCase "SCOPE-LIMITED-WELFARE" "Gefahr für das Kindeswohl bleibt auch unter Berücksichtigung des Zwecks bestehen."
      { narrowLegalCategory with welfareEndangeredDespitePurpose := .yes },
    limitedCase "SCOPE-LIMITED-CHILD-CAPABLE" "Das Kind ist im konkret bezeichneten Bereich einsichts- und urteilsfähig."
      { narrowLegalCategory with childHasUnderstandingAndJudgment := .yes },
    limitedCase "SCOPE-LIMITED-AGE-LATE" "Das im Gesetz bezeichnete Zeitfenster ist abgelaufen."
      { narrowLegalCategory with withinLegallyDeterminedFirstSixMonths := .no },
    limitedCase "SCOPE-LIMITED-QUALIFICATION-OPEN" "Die rechtliche Feststellung der vergleichbaren Befähigung fehlt."
      { narrowLegalCategory with comparableQualificationLegallyEstablished := .unknown },
    treatmentCase "SCOPE-TREATMENT-PROHIBITED" "Das rechtlich bezeichnete alleinige Ziel bildet unabhängig von der behaupteten Eillage eine Einwilligungssperre." exclusiveProhibitedPurpose,
    treatmentCase "SCOPE-TREATMENT-DEFERRABLE" "Aufschub bis zur selbstbestimmten Entscheidung des Kindes ist möglich." possibleDeferral,
    treatmentCase "SCOPE-TREATMENT-URGENT" "Alle dafür vorgesehenen rechtlichen Voraussetzungen der eng begrenzten Eilausnahme sind festgestellt." urgentProtection,
    treatmentCase "SCOPE-TREATMENT-OPINION" "Vollständige befürwortende Stellungnahme liegt vor; das Gericht hat noch keinen Genehmigungsbeschluss erlassen." qualifiedApproval 14 true,
    treatmentCase "SCOPE-TREATMENT-AUTHORIZED" "Gerichtliche Genehmigung der konkret bezeichneten Einwilligungsvoraussetzung ist wirksam geworden." qualifiedApproval 16,
    treatmentCase "SCOPE-TREATMENT-MISSING-SIGNATURE" "Die Stellungnahme weist eine fehlende Unterschrift auf. Eine eigene Kindeswohlbeurteilung steht noch aus." missingSignature 14 true,
    treatmentCase "SCOPE-TREATMENT-MISSING-TOPIC" "Die vorgeschriebene Angabe zur Willensbildung und zum Kindeswillen fehlt." missingTopic 14 true,
    treatmentCase "SCOPE-TREATMENT-REBUTTED" "Eine eigene Kindeswohlbeurteilung widerlegt die durch die Stellungnahme gestützte Einordnung." assessmentRefutesOpinion 14,
    demo "SCOPE-COMMISSION-JUSTIFIED-DEVIATION" "Abweichung allein von Sollvorgaben ist rechtlich gerechtfertigt. Die verbindlichen Voraussetzungen liegen vor."
      (commissionBranches "Interdisziplinäre Kommission" lawfulCommissionDeviation),
    demo "SCOPE-COMMISSION-BINDING-DEFECT" "Die außerhalb der vorgesehenen Einrichtung beschäftigte weitere ärztliche Person fehlt."
      (commissionBranches "Interdisziplinäre Kommission" bindingCommissionDefect),
    demo "SCOPE-RETENTION-ONGOING" "Ein gesetzlich erfasster Vorgang ist erfolgt. Der gesetzlich bestimmte Aufbewahrungsendpunkt ist noch nicht erreicht."
      (retentionBranches "Aufbewahrungsrechtliche Pflicht für den Vorgang V" paperworkOutsideProcedure 30) 30,
    demo "SCOPE-RETENTION-ENDED" "Der rechtlich bestimmte Aufbewahrungsendpunkt wurde erreicht."
      (retentionBranches "Aufbewahrungsrechtliche Pflicht für den Vorgang V" paperworkOutsideProcedure 48) 48,
    demo "SCOPE-RETURN" "Das Kind wird der Personensorgeberechtigten widerrechtlich vorenthalten. Sie hat einen Antrag gestellt."
      (returnContactBranches "Herausgabe des Kindes K" wrongfulWithholding),
    demo "SCOPE-CONTACT" "Es geht um eine konkret zugeordnete Umgangsbestimmung gegenüber einem Dritten. Ein Elternteil hat einen Antrag gestellt."
      (returnContactBranches "Umgang des Kindes K" onlyContact),
    stayCase "SCOPE-STAY-TEMPORARY" "Die Wegnahme gefährdet weiterhin das Kindeswohl. Die zeitweilige gerichtliche Anordnung ist wirksam." temporaryAndExtended 14,
    stayCase "SCOPE-STAY-DURABLE" "Die rechtlichen Voraussetzungen für die Daueranordnung im selben Verfahren liegen vor." temporaryAndExtended,
    stayCase "SCOPE-STAY-RISK-ENDED" "Die Wegnahmegefährdung ist entfallen. Es besteht weiterhin eine gesondert wirksame gerichtliche Daueranordnung." changedWelfare,
    stayCase "SCOPE-STAY-PROGNOSIS-NO" "Nachhaltige Verbesserung ist nach Beurteilung zu erwarten."
      { probableRecovery with durableOrderEffective := noEvent, durableOrderStillInForceInThisCase := .no },
    stayCase "SCOPE-STAY-SUPPORT-OPEN" "Ob geeignete Beratungs- und Unterstützungsmaßnahmen angeboten wurden, ist nicht abschließend festgestellt."
      { unknownAssistance with durableOrderEffective := noEvent, durableOrderStillInForceInThisCase := .no },
    assessedReturnCase "SCOPE-STAY-WITHHOLDING" "Die gerichtliche Schutzanordnung erfasst die Pflegesituation und sperrt die beanspruchte Herausgabe im bezeichneten Ausschnitt." temporaryAndExtended,
    assessedReturnCase "SCOPE-STAY-NO-ORDER" "Gerichtliche Anordnungen kommen in Betracht, sind aber bis zum Beurteilungszeitpunkt ausdrücklich nicht ergangen. Die übrigen Herausgabevoraussetzungen sind belegt." noOrders] }

end GermanLegalLean.BGB.PersonalCustodyScope
