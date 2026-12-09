import GermanLegalLean.Statutes.BGB.CustodyDuringSeparation
import GermanLegalLean.Statutes.BGB.PersonalCustodyScope

namespace GermanLegalLean.BGB.CustodyDecisionsAndTransition

open KinshipAndParentage (Event)
open CustodyDuringSeparation (Scope ScopeEvent)

private def amendmentId := "bgb.1696.1.1.custody-contact-or-settlement-amendment"
private def jointCourtAmendmentId := "bgb.1696.1.2.joint-custody-through-1626a-two"
private def otherArrangementId := "bgb.1696.1.2.other-mandatory-arrangements"
private def unaffectedRoutesId := "bgb.1696.1.3.reserved-statutory-transfers"
private def protectiveMeasureId := "bgb.1696.2.1.child-protective-measure"
private def revokeProtectiveId := "bgb.1696.2.1.protective-measure-revocation"
private def revokeFosterStayId := "bgb.1696.3.1.parents-request-for-stay-revocation"
private def welfareStandardId := "bgb.1697a.1.1.default-child-welfare-standard"
private def welfareDecisionId := "bgb.1697a.1.1.best-decision-and-required-circumstances"
private def familyImprovementId := "bgb.1697a.2.1.parental-improvement-in-developmental-period"
private def childStabilityId := "bgb.1697a.2.2.childs-continuity-and-stability"
private def youthWelfareCorrespondenceId := "bgb.1697a.2.3.corresponding-sgb-viii-assistance"
private def propertyReturnId := "bgb.1698.1.1.return-of-childs-property"
private def propertyAccountId := "bgb.1698.1.1.requested-administration-account"
private def incomeAccountId := "bgb.1698.2.1.income-account-where-ground-for-assumption"
private def parentalContinuationId := "bgb.1698a.1.1.parental-continuation-without-knowledge"
private def thirdPartyKnowledgeId := "bgb.1698a.1.2.third-party-knowledge-bar-at-transaction"
private def suspendedContinuationId := "bgb.1698a.2.1.corresponding-application-to-suspension"
private def urgentAfterDeathId := "bgb.1698b.1.urgent-business-after-death"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive OriginalDisposition where
  | custodyDecision | contactDecision | approvedSettlement
  | commonCustodyUnder1626aTwo | protectiveDecisionUnder1666To1667 | otherBgbProtectiveDecision
  | riskBoundStayUnder1632Four | durableStayUnder1632Four
  | privateAgreement | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ProceedingForm where
  | mainProceeding | interimRelief | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PriorTitle where
  origin : OriginalDisposition := .unknown
  form : ProceedingForm := .unknown
  issuedAndEffective : ScopeEvent := {}
  specificTitleStillUnderReview : Evidence := .unknown
  deriving Repr

private def originMatches (f : PriorTitle) (source label : String) (predicate : OriginalDisposition → Bool) : Guard :=
  fact source label (match f.origin with
    | .unknown => .unknown | .disputed => .disputed | origin => if predicate origin then .yes else .no)

def priorTitleInMeritsReview (f : PriorTitle) (source : String) (t : Tick) : Guard :=
  .all [f.issuedAndEffective.byCutoff source "Der wirksame Ausgangstitel gehört zu genau dieser Angelegenheit" t,
    fact source "Angelegenheit wird in der Hauptsache überprüft" (match f.form with
      | .mainProceeding => .yes | .interimRelief => .no | .unknown => .unknown | .disputed => .disputed),
    fact source "Der Ausgangstitel ist im bezeichneten Umfang weiterhin Gegenstand der Überprüfung"
      f.specificTitleStillUnderReview]

inductive ReviewGoal where
  | changeArrangement | transferJointCustodyToOneParent | rescindProtectiveMeasure | rescindFosterStay
  | reservedStatusTransfer | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AmendmentFacts where
  prior : PriorTitle := {}
  goal : ReviewGoal := .unknown
  weightyReasons : Evidence := .unknown
  reasonsAffectChildWelfareLastingly : Evidence := .unknown
  preciselyThisChangeIndicated : Evidence := .unknown
  separation : CustodyDuringSeparation.SeparationFacts := {}
  separationFactsReferToSameTitleAndScope : Evidence := .unknown
  priorChildWelfareRiskExisted : Evidence := .unknown
  childWelfareRiskCurrentlyExists : Evidence := .unknown
  measurePreviouslyNeededForWelfareOrAvertingRisk : Evidence := .unknown
  measureStillNeededForWelfareOrAvertingRisk : Evidence := .unknown
  otherBgbMeasureOnlyForRiskOrWelfare : Evidence := .unknown
  parentsFiledStayRevocation : ScopeEvent := {}
  removalWouldEndangerChild : Evidence := .unknown
  deriving Repr

private def goalMatches (f : AmendmentFacts) (source label : String) (predicate : ReviewGoal → Bool) : Guard :=
  fact source label (match f.goal with
    | .unknown => .unknown | .disputed => .disputed | goal => if predicate goal then .yes else .no)

def jointCustodyChangePath (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [priorTitleInMeritsReview f.prior jointCourtAmendmentId t,
    originMatches f.prior jointCourtAmendmentId "Ausgangsentscheidung übertrug gemeinsame Sorge nach § 1626a Absatz 2"
      (· == .commonCustodyUnder1626aTwo),
    goalMatches f jointCourtAmendmentId "Begehren zielt auf Alleinübertragung im bezeichneten Umfang"
      (· == .transferJointCustodyToOneParent),
    fact jointCourtAmendmentId "Die § 1671-Prüfung betrifft denselben gerichtlichen Titel und Sorgebereich"
      f.separationFactsReferToSameTitleAndScope]

def changeFromCourtOrderedJointCustody (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [jointCustodyChangePath f t, CustodyDuringSeparation.jointApplicationMustBeGranted f.separation t]

def specialAmendmentBlockedByOtherRule (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [jointCustodyChangePath f t,
    f.separation.filedSoleCustodyApplication.byCutoff otherArrangementId "Antrag auf konkrete Alleinsorge ist wirksam gestellt" t,
    CustodyDuringSeparation.otherStatutoryArrangementBlocks f.separation]

def regularAmendmentRequired (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [priorTitleInMeritsReview f.prior amendmentId t,
    originMatches f.prior amendmentId "Ausgangstitel betrifft Sorge, Umgang oder einen gerichtlich gebilligten Vergleich"
      (fun origin => origin == .custodyDecision || origin == .contactDecision || origin == .approvedSettlement ||
        origin == .commonCustodyUnder1626aTwo),
    goalMatches f amendmentId "Geprüft wird die Abänderung dieser Regelung"
      (fun goal => goal == .changeArrangement || goal == .transferJointCustodyToOneParent),
    .deny (.all [originMatches f.prior jointCourtAmendmentId "Gerichtliche Übertragung gemeinsamer Sorge nach § 1626a Absatz 2"
        (· == .commonCustodyUnder1626aTwo), goalMatches f jointCourtAmendmentId "Übertragung der Sorge auf einen Elternteil allein"
        (· == .transferJointCustodyToOneParent)]),
    fact amendmentId "Für die geprüfte Änderung liegen triftige Gründe vor" f.weightyReasons,
    fact amendmentId "Die Gründe berühren das Wohl dieses Kindes nachhaltig" f.reasonsAffectChildWelfareLastingly,
    fact amendmentId "Gerade diese Abänderung ist nach Würdigung dieser Gründe angezeigt" f.preciselyThisChangeIndicated]

inductive ReservedCustodyRoute where
  | indefiniteSuspension (facts : CustodyDuringSeparation.OtherParentFacts)
  | actualDeathOfParent (facts : CustodyDuringSeparation.CustodyLossFacts)
  | declaredDeathOfParent (facts : CustodyDuringSeparation.CustodyLossFacts)
  | returningLivingParent (facts : CustodyDuringSeparation.CustodyLossFacts)
  deriving Repr

def reservedTransferProvision : ReservedCustodyRoute → String
  | .indefiniteSuspension _ => "§ 1678 Absatz 2"
  | .actualDeathOfParent _ => "§ 1680 Absatz 2"
  | .declaredDeathOfParent _ => "§ 1681 Absatz 1"
  | .returningLivingParent _ => "§ 1681 Absatz 2"

def reservedTransferApplies (r : ReservedCustodyRoute) (t : Tick) : Guard :=
  match r with
  | .indefiniteSuspension f => CustodyDuringSeparation.transferDutyDuringSuspension f t
  | .actualDeathOfParent f => .all [CustodyDuringSeparation.actualDeath f t,
      CustodyDuringSeparation.courtTransferDutyUnder1680 f t]
  | .declaredDeathOfParent f => CustodyDuringSeparation.correspondingRulesOnDeclaredDeath f t
  | .returningLivingParent f => CustodyDuringSeparation.transferBackDuty f t

def isProtectiveMeasure (f : AmendmentFacts) : Guard :=
  .any [originMatches f.prior protectiveMeasureId "Maßnahme wurde nach §§ 1666 bis 1667 angeordnet"
      (· == .protectiveDecisionUnder1666To1667),
    .all [originMatches f.prior protectiveMeasureId "Maßnahme beruht auf einer anderen Vorschrift des BGB"
        (· == .otherBgbProtectiveDecision),
      fact protectiveMeasureId "Die andere Vorschrift gestattet sie nur zur Gefahrenabwehr oder bei Kindeswohlerforderlichkeit"
        f.otherBgbMeasureOnlyForRiskOrWelfare]]

def revokeProtectiveMeasureRequired (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [priorTitleInMeritsReview f.prior revokeProtectiveId t,
    goalMatches f revokeProtectiveId "Die konkrete noch zu überprüfende Schutzmaßnahme soll aufgehoben werden"
      (· == .rescindProtectiveMeasure), isProtectiveMeasure f,
    .any [.all [fact revokeProtectiveId "Die beurteilte Gefahr bestand früher" f.priorChildWelfareRiskExisted,
        absent revokeProtectiveId "Diese Gefahr für das Kindeswohl besteht noch" f.childWelfareRiskCurrentlyExists],
      .all [fact revokeProtectiveId "Genau diese Maßnahme war vorher zum Kindeswohl oder zur Gefahrenabwehr erforderlich"
          f.measurePreviouslyNeededForWelfareOrAvertingRisk,
        absent revokeProtectiveId "Genau diese Maßnahme ist noch zum Kindeswohl oder zur Gefahrenabwehr erforderlich"
          f.measureStillNeededForWelfareOrAvertingRisk]]]

def revokeFosterStayRequired (f : AmendmentFacts) (t : Tick) : Guard :=
  .all [priorTitleInMeritsReview f.prior revokeFosterStayId t,
    originMatches f.prior revokeFosterStayId "Aufgehoben werden soll ein gerichtlicher Verbleib nach § 1632 Absatz 4"
      (fun origin => origin == .riskBoundStayUnder1632Four || origin == .durableStayUnder1632Four),
    goalMatches f revokeFosterStayId "Geprüft wird der gesetzliche Aufhebungsweg auf Elternantrag" (· == .rescindFosterStay),
    f.parentsFiledStayRevocation.byCutoff revokeFosterStayId "Dem Elternteil beziehungsweise den Eltern zugeordneter wirksamer Aufhebungsantrag liegt vor" t,
    absent revokeFosterStayId "Wegnahme von dieser Pflegeperson würde das Kindeswohl gefährden" f.removalWouldEndangerChild]

structure JudicialCompetenceFacts where
  isFamilyCourtForThisSubject : Evidence := .unknown
  territorialCourtForThisProceeding : Evidence := .unknown
  internationalJurisdictionInThisMatter : Evidence := .unknown
  deriving Repr

def judicialCompetenceForReview (f : JudicialCompetenceFacts) (source : String) : Guard :=
  .all [fact source "Sachliche Zuständigkeit als Familiengericht für die konkrete Kindschaftssache ist festgestellt"
      f.isFamilyCourtForThisSubject,
    fact source "Örtliche Zuständigkeit des konkret bezeichneten Gerichts ist festgestellt" f.territorialCourtForThisProceeding,
    fact source "Internationale Zuständigkeit für diesen Sachverhalt ist festgestellt" f.internationalJurisdictionInThisMatter]

inductive EffectMode where
  | announcementToDesignatedParticipant | externallyDetermined | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ReviewDecision where
  issue : ScopeEvent := {}
  mode : EffectMode := .unknown
  announcement : ScopeEvent := {}
  substantialContentDeterminesRecipient : Evidence := .unknown
  verifiedAlternativeEffect : ScopeEvent := {}
  formalFinality : Event := {}
  deriving Repr

def decisionEffectTime (d : ReviewDecision) : Option Tick :=
  match d.mode with
  | .announcementToDesignatedParticipant => d.announcement.occurred.time
  | .externallyDetermined => d.verifiedAlternativeEffect.occurred.time
  | .unknown | .disputed => none

private def notBeforeIssue (d : ReviewDecision) (atTime : Option Tick) (source label : String) : Guard :=
  match d.issue.occurred.time, atTime with
  | some issueAt, some later =>
    if issueAt ≤ later then .check (label ++ " liegt am oder nach dem Erlass") true
    else fact source (label ++ " liegt vor dem Erlass") .disputed
  | _, _ => fact source ("Erlass und " ++ label ++ " sind zeitlich zugeordnet") .unknown

def reviewDecisionEffective (d : ReviewDecision) (source : String) (t : Tick) : Guard :=
  .all [d.issue.byCutoff source "Die konkrete gerichtliche Entscheidung ist ergangen" t,
    match d.mode with
    | .announcementToDesignatedParticipant => .all [
        d.announcement.byCutoff source "Beschluss ist nach §§ 40 Absatz 1 und 41 FamFG rechtlich bekanntgegeben" t,
        fact source "Bekanntgabe erfolgte an den nach dem wesentlichen Beschlussinhalt bestimmten Beteiligten"
          d.substantialContentDeterminesRecipient,
        notBeforeIssue d (decisionEffectTime d) source "Wirksamkeitszeitpunkt"]
    | .externallyDetermined => .all [
        d.verifiedAlternativeEffect.byCutoff source "Sonderrechtlich maßgeblicher Wirksamkeitseintritt ist gesondert festgestellt" t,
        notBeforeIssue d (decisionEffectTime d) source "Wirksamkeitszeitpunkt"]
    | .unknown => fact source "Maßgebliches Wirksamkeitsregime des Beschlusses ist offen" .unknown
    | .disputed => fact source "Maßgebliches Wirksamkeitsregime des Beschlusses ist widersprüchlich eingeordnet" .disputed]

def reviewDecisionFinal (d : ReviewDecision) (source : String) (t : Tick) : Guard :=
  .all [d.issue.byCutoff source "Gerichtliche Entscheidung ist für diesen Umfang erlassen" t,
    d.formalFinality.byCutoff source "Formelle Rechtskraft der Entscheidung ist eingetreten" t,
    notBeforeIssue d d.formalFinality.time source "Rechtskraftzeitpunkt"]

inductive WelfareAssistance where
  | assistance34 | assistance35aTwoFour | assistance35aTwoThree | noneOrOther | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure WelfareFacts where
  proceedingConcernsMatterOfThisTitle : Evidence := .unknown
  specialStandardSpecifiedForThisQuestion : Evidence := .unknown
  actualCircumstancesConsidered : Evidence := .unknown
  actualOptionsConsidered : Evidence := .unknown
  legitimateInterestsOfParticipantsConsidered : Evidence := .unknown
  specificDecisionBestForChild : Evidence := .unknown
  childLivesInFamilyFosterCare : Evidence := .unknown
  assistance : WelfareAssistance := .unknown
  childIsActuallyRaisedAndCaredForInAssistance : Evidence := .unknown
  developmentallyReasonablePeriodIndividuallyDetermined : Evidence := .unknown
  assessedHowFarParentsCircumstancesImproved : Evidence := .unknown
  parentsCanNowRaiseTheChild : Evidence := .unknown
  stayPrognosis : PersonalCustodyScope.StayFacts := {}
  continuityAndStabilityConsidered : Evidence := .unknown
  deriving Repr

def generalWelfareStandardApplies (f : WelfareFacts) : Guard :=
  .all [fact welfareStandardId "Verfahren betrifft eine Angelegenheit des betreffenden BGB-Titels"
      f.proceedingConcernsMatterOfThisTitle,
    absent welfareStandardId "Für diese Rechtsfrage gilt ein abweichender besonderer Maßstab" f.specialStandardSpecifiedForThisQuestion]

def selectedDecisionMeetsGeneralStandard (f : WelfareFacts) : Guard :=
  .all [generalWelfareStandardApplies f,
    fact welfareDecisionId "Tatsächliche Gegebenheiten wurden berücksichtigt" f.actualCircumstancesConsidered,
    fact welfareDecisionId "Tatsächliche Möglichkeiten wurden berücksichtigt" f.actualOptionsConsidered,
    fact welfareDecisionId "Die berechtigten Interessen der Beteiligten wurden berücksichtigt"
      f.legitimateInterestsOfParticipantsConsidered,
    fact welfareDecisionId "Die bezeichnete Entscheidung entspricht dem Wohl dieses Kindes nach der Fallbeurteilung am besten"
      f.specificDecisionBestForChild]

def welfareInNamedAssistance (f : WelfareFacts) : Guard :=
  .all [fact youthWelfareCorrespondenceId "Hilfeform ist § 34 oder § 35a Absatz 2 Nummer 4 SGB VIII"
      (match f.assistance with
        | .assistance34 | .assistance35aTwoFour => .yes | .noneOrOther | .assistance35aTwoThree => .no
        | .unknown => .unknown | .disputed => .disputed),
    fact youthWelfareCorrespondenceId "Kind wird gerade in dieser Hilfeform erzogen und betreut"
      f.childIsActuallyRaisedAndCaredForInAssistance]

def improvementAssessmentRequired (f : WelfareFacts) : Guard :=
  .all [generalWelfareStandardApplies f,
    .any [fact familyImprovementId "Kind lebt tatsächlich in Familienpflege" f.childLivesInFamilyFosterCare,
      welfareInNamedAssistance f]]

def improvementAssessmentDocumented (f : WelfareFacts) : Guard :=
  .all [improvementAssessmentRequired f,
    fact familyImprovementId "Entwicklungsverträglicher Zeitraum ist für dieses Kind bestimmt"
      f.developmentallyReasonablePeriodIndividuallyDetermined,
    fact familyImprovementId "Entwicklung der Erziehungsverhältnisse in diesem Zeitraum wurde nach ihrem Ausmaß berücksichtigt"
      f.assessedHowFarParentsCircumstancesImproved,
    .any [fact familyImprovementId "Nach der Prüfung können die Eltern das Kind jetzt selbst erziehen"
        f.parentsCanNowRaiseTheChild,
      absent familyImprovementId "Nach der Prüfung können die Eltern das Kind jetzt selbst erziehen"
        f.parentsCanNowRaiseTheChild]]

def developmentPrognosisUnder1632FourTwoOne (f : WelfareFacts) : Guard :=
  .all [fact childStabilityId "Geeignete Beratungs- und Unterstützungsmaßnahmen wurden angeboten"
      f.stayPrognosis.offeredAppropriateCounselingAndSupport,
    fact childStabilityId "Ein für die Entwicklung dieses Kindes vertretbarer Zeitraum ist verstrichen"
      f.stayPrognosis.allowedDevelopmentalPeriodElapsed,
    absent childStabilityId "Elterliche Erziehungsverhältnisse haben sich innerhalb des Zeitraums nachhaltig verbessert"
      f.stayPrognosis.sustainableImprovementWithinPeriod,
    fact childStabilityId "Nachhaltige Verbesserung ist mit hoher Wahrscheinlichkeit auch künftig nicht zu erwarten"
      f.stayPrognosis.highProbabilityOfNoFutureImprovement]

def continuityAssessmentRequired (f : WelfareFacts) : Guard :=
  .all [improvementAssessmentRequired f, developmentPrognosisUnder1632FourTwoOne f]

def continuityAssessmentDocumented (f : WelfareFacts) : Guard :=
  .all [continuityAssessmentRequired f,
    fact childStabilityId "Bedürfnis gerade dieses Kindes nach kontinuierlichen und stabilen Lebensverhältnissen wurde einbezogen"
      f.continuityAndStabilityConsidered]

inductive CareExit where
  | terminated (effectiveExit : ScopeEvent)
  | suspended (history : CustodyDuringSeparation.SuspensionFacts)
  | propertyCareOtherwiseEnded (effectiveExit : ScopeEvent)
  | remains | unknown | disputed
  deriving Repr

private def scopeIncludes (holder considered : Scope) (specifiedCoverage : Evidence) (source : String) : Guard :=
  if holder == .entire || holder == considered || (holder == .personal && considered == .residenceDetermination) then .top
  else match holder, considered with
    | _, .entire => .bottom
    | .specified _, _ | _, .specified _ => fact source "Besonders bezeichneter Sorgebereich umfasst die konkrete Angelegenheit" specifiedCoverage
    | _, _ => .bottom

def suspendedForMatter (suspension : CustodyDuringSeparation.SuspensionFacts) (considered : Scope)
    (coversMatter : Evidence) (source : String) (t : Tick) : Guard :=
  .all [scopeIncludes suspension.scope considered coversMatter source,
    CustodyDuringSeparation.parentalCustodySuspended suspension t]

structure PropertyTransitionFacts where
  exit : CareExit := .unknown
  parentAndChildIdentifiedForProperty : Evidence := .unknown
  claimConcernsLivingChildAsBeneficiary : Evidence := .unknown
  parentPreviouslyManagedChildProperty : Evidence := .unknown
  suspendedScopeCoversAssetManagement : Evidence := .unknown
  propertyUnderPreviousManagement : Evidence := .unknown
  requestForAdministrationAccount : ScopeEvent := {}
  disputedReceiptsAreUsesOfThisChildProperty : Evidence := .unknown
  reasonToAssumeContraryUseUnder1649 : Evidence := .unknown
  handedToChildOrRecipient : ScopeEvent := {}
  suppliedAdministrationAccount : ScopeEvent := {}
  deriving Repr

def propertyManagementExit (f : PropertyTransitionFacts) (t : Tick) : Guard :=
  match f.exit with
  | .terminated e => e.byCutoff propertyReturnId "Elterliche Sorge endete mit Wirkung für die Vermögenssorge" t
  | .suspended suspension => suspendedForMatter suspension .property f.suspendedScopeCoversAssetManagement propertyReturnId t
  | .propertyCareOtherwiseEnded e => e.byCutoff propertyReturnId "Vermögenssorge ist aus einem anderen Grund erloschen" t
  | .remains => .bottom
  | .unknown => fact propertyReturnId "Beendigung oder Ruhen der betroffenen Vermögenssorge ist offen" .unknown
  | .disputed => fact propertyReturnId "Beendigung oder Ruhen der betroffenen Vermögenssorge ist widersprüchlich beurteilt" .disputed

def previousPropertyManagementTransition (f : PropertyTransitionFacts) (t : Tick) : Guard :=
  .all [fact propertyReturnId "Elternteil und Kind sind dem früheren Verwaltungsbereich zugeordnet"
      f.parentAndChildIdentifiedForProperty,
    fact propertyReturnId "Der geprüfte Anspruch betrifft das lebende Kind als Berechtigten"
      f.claimConcernsLivingChildAsBeneficiary,
    fact propertyReturnId "Elternteil hatte im bezeichneten Bereich Vermögenssorge" f.parentPreviouslyManagedChildProperty,
    propertyManagementExit f t]

def childPropertyReturnDuty (f : PropertyTransitionFacts) (t : Tick) : Guard :=
  .all [previousPropertyManagementTransition f t,
    fact propertyReturnId "Bezeichneter Gegenstand gehört zum früher verwalteten Kindesvermögen" f.propertyUnderPreviousManagement]

def administrationAccountDuty (f : PropertyTransitionFacts) (t : Tick) : Guard :=
  .all [f.requestForAdministrationAccount.byCutoff propertyAccountId
      "Wirksames Verlangen nach Rechenschaft über diesen Verwaltungsbereich liegt vor" t,
    match f.requestForAdministrationAccount.occurred.time with
    | some demandAt => previousPropertyManagementTransition f demandAt
    | none => fact propertyAccountId "Zeitpunkt des der Übergangsphase zugeordneten Verlangens ist bestimmt" .unknown]

def accountAboutUsesDuty (f : PropertyTransitionFacts) (t : Tick) : Guard :=
  .all [administrationAccountDuty f t,
    fact incomeAccountId "Betrachteter Ausschnitt betrifft Nutzungen dieses Kindesvermögens" f.disputedReceiptsAreUsesOfThisChildProperty,
    fact incomeAccountId "Grund zur Annahme der Verwendung gerade dieser Nutzungen entgegen § 1649 ist festgestellt"
      f.reasonToAssumeContraryUseUnder1649]

inductive CareBusiness where
  | personalCare | assetCare | unrelated | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure KnowledgeOfInterruption where
  actualKnowledge : Event := {}
  knowledgeWasRequired : Event := {}
  deriving Repr

def knowledgeOfInterruptionBy (k : KnowledgeOfInterruption) (source role : String) (t : Tick) : Guard :=
  .any [k.actualKnowledge.byCutoff source (role ++ " kennt die Beendigung oder das Ruhen") t,
    k.knowledgeWasRequired.byCutoff source (role ++ " muss die Beendigung oder das Ruhen kennen") t]

structure ContinuationFacts where
  exit : CareExit := .unknown
  identifiedParentAndBusiness : Evidence := .unknown
  business : CareBusiness := .unknown
  previouslyWithinResponsibilityOfParent : Evidence := .unknown
  suspensionCoversSpecificBusiness : Evidence := .unknown
  parentsKnowledge : KnowledgeOfInterruption := {}
  deriving Repr

private def scopeForBusiness : CareBusiness → Option Scope
  | .personalCare => some .personal
  | .assetCare => some .property
  | _ => none

private def formerCareBusiness (f : ContinuationFacts) (source : String) : Guard :=
  .all [fact source "Person ist dem früheren Sorgebereich und dem konkret bezeichneten Geschäft zugeordnet"
      f.identifiedParentAndBusiness,
    fact source "Geschäft gehörte bisher gerade zu ihrer Personen- oder Vermögenssorge"
      f.previouslyWithinResponsibilityOfParent,
    fact source "Geschäft betrifft Personen- oder Vermögenssorge" (match f.business with
      | .personalCare | .assetCare => .yes | .unrelated => .no | .unknown => .unknown | .disputed => .disputed)]

def suspensionForContinuedBusiness (f : ContinuationFacts) (t : Tick) : Guard :=
  match f.exit, scopeForBusiness f.business with
  | .suspended history, some scope => suspendedForMatter history scope f.suspensionCoversSpecificBusiness suspendedContinuationId t
  | .suspended _, none => fact suspendedContinuationId "Sorgebereich des fortzuführenden Geschäfts ist bestimmt"
      (match f.business with | .disputed => .disputed | .unknown => .unknown | _ => .no)
  | .unknown, _ => fact suspendedContinuationId "Ruhen des betrachteten Sorgebereichs ist offen" .unknown
  | .disputed, _ => fact suspendedContinuationId "Ruhen des betrachteten Sorgebereichs ist widersprüchlich festgestellt" .disputed
  | _, _ => .bottom

def continuationAfterExitContext (f : ContinuationFacts) (t : Tick) : Guard :=
  .all [formerCareBusiness f parentalContinuationId,
    match f.exit with
    | .terminated e => e.byCutoff parentalContinuationId "Die elterliche Sorge ist in der betrachteten Angelegenheit beendet" t
    | .suspended _ => suspensionForContinuedBusiness f t
    | .unknown => fact parentalContinuationId "Beendigung oder Ruhen des betreffenden Sorgebereichs ist offen" .unknown
    | .disputed => fact parentalContinuationId "Beendigung oder Ruhen des betreffenden Sorgebereichs ist widersprüchlich belegt" .disputed
    | _ => .bottom]

def parentalContinuationAvailable (f : ContinuationFacts) (t : Tick) : Guard :=
  .all [continuationAfterExitContext f t,
    .deny (knowledgeOfInterruptionBy f.parentsKnowledge parentalContinuationId "Betreffender Elternteil" t)]

structure ThirdPartyTransaction where
  carriedOut : ScopeEvent := {}
  sameBusinessAndIdentifiedThirdParty : Evidence := .unknown
  thirdPartyKnowledge : KnowledgeOfInterruption := {}
  deriving Repr

private def atTransaction (q : ThirdPartyTransaction) (asOf : Tick) (guardAt : Tick → Guard) : Guard :=
  .all [fact thirdPartyKnowledgeId "Dritter und Rechtsgeschäft sind dem konkret bezeichneten Sorgerechtsgeschäft zugeordnet"
      q.sameBusinessAndIdentifiedThirdParty,
    q.carriedOut.byCutoff thirdPartyKnowledgeId "Rechtsgeschäft wurde in diesem Umfang vorgenommen" asOf,
    match q.carriedOut.occurred.time with
    | some t => guardAt t
    | none => fact thirdPartyKnowledgeId "Zeitpunkt der Vornahme ist offen" .unknown]

def thirdPartyCanInvokeContinuation (f : ContinuationFacts) (q : ThirdPartyTransaction) (asOf : Tick) : Guard :=
  atTransaction q asOf (fun transactionAt => .all [parentalContinuationAvailable f transactionAt,
    .deny (knowledgeOfInterruptionBy q.thirdPartyKnowledge thirdPartyKnowledgeId "Dritter" transactionAt)])

def thirdPartyKnowledgeBarsReliance (f : ContinuationFacts) (q : ThirdPartyTransaction) (asOf : Tick) : Guard :=
  atTransaction q asOf (fun transactionAt => .all [continuationAfterExitContext f transactionAt,
    knowledgeOfInterruptionBy q.thirdPartyKnowledge thirdPartyKnowledgeId "Dritter" transactionAt])

structure UrgentBusinessAfterDeathFacts where
  childDeath : Event := {}
  previousParentalCareEndedByThisDeath : Evidence := .unknown
  stillOutstandingBusinessFromCare : Evidence := .unknown
  dangerousToDeferThisBusiness : Evidence := .unknown
  heirCanArrangeDifferentCare : Event := {}
  deriving Repr

def heirAbleToArrangeCare (f : UrgentBusinessAfterDeathFacts) (t : Tick) : Guard :=
  f.heirCanArrangeDifferentCare.byCutoff urgentAfterDeathId
    "Der Erbe kann für das bezeichnete Geschäft anderweit Fürsorge treffen" t

def urgentBusinessMustBeManaged (f : UrgentBusinessAfterDeathFacts) (t : Tick) : Guard :=
  .all [f.childDeath.byCutoff urgentAfterDeathId "Tod gerade dieses Kindes ist festgestellt" t,
    fact urgentAfterDeathId "Vorherige elterliche Sorge endete durch diesen Tod" f.previousParentalCareEndedByThisDeath,
    fact urgentAfterDeathId "Das konkret bezeichnete Geschäft ist aus der früheren Sorge noch zu besorgen"
      f.stillOutstandingBusinessFromCare,
    fact urgentAfterDeathId "Genau dieses Geschäft kann nicht ohne Gefahr aufgeschoben werden" f.dangerousToDeferThisBusiness,
    .deny (heirAbleToArrangeCare f t)]

theorem provenKnowledgeRefutesParentalContinuation (f : ContinuationFacts) (t : Tick)
    (knowledge : (knowledgeOfInterruptionBy f.parentsKnowledge parentalContinuationId "Betreffender Elternteil" t).Holds true) :
    (parentalContinuationAvailable f t).Holds false := Or.inr knowledge

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

private def amendmentSource (f : AmendmentFacts) : String :=
  match f.goal with
  | .transferJointCustodyToOneParent =>
    if f.prior.origin == .commonCustodyUnder1626aTwo then jointCourtAmendmentId else amendmentId
  | .rescindProtectiveMeasure => revokeProtectiveId
  | .rescindFosterStay => revokeFosterStayId
  | .reservedStatusTransfer => unaffectedRoutesId
  | _ => amendmentId

def amendmentBranches (s : String) (f : AmendmentFacts) (competence : JudicialCompetenceFacts)
    (decision : ReviewDecision) (t : Tick) : List (Branch String) :=
  let source := amendmentSource f
  [branch s "regular-custody-or-contact-amendment" [amendmentId]
      "Triftige, das Kindeswohl nachhaltig berührende Gründe gebieten die geprüfte Abänderung"
      (regularAmendmentRequired f t),
    branch s "change-from-court-ordered-joint-custody" [jointCourtAmendmentId]
      "Die gerichtliche Ausgangszuordnung gemeinsamer Sorge nach § 1626a Absatz 2 ist in die bezeichnete Alleinsorge nach § 1671 Absatz 1 abzuändern"
      (changeFromCourtOrderedJointCustody f t),
    branch s "special-amendment-blocked-by-other-rule" [otherArrangementId]
      "Der konkret gestellte Antrag nach § 1671 Absatz 1 scheitert an einer zwingend abweichenden Sorgeregelung"
      (specialAmendmentBlockedByOtherRule f t),
    branch s "qualifying-child-protection-measure" [protectiveMeasureId]
      "Die Ausgangsmaßnahme gehört zum Anwendungsbereich der kindesschutzrechtlichen Aufhebung"
      (isProtectiveMeasure f),
    branch s "protective-measure-to-be-revoked" [revokeProtectiveId]
      "Die konkrete kindesschutzrechtliche Maßnahme ist nach Wegfall von Gefahr oder Erforderlichkeit aufzuheben"
      (revokeProtectiveMeasureRequired f t),
    branch s "foster-stay-to-be-revoked" [revokeFosterStayId]
      "Die Anordnung nach § 1632 Absatz 4 ist auf den festgestellten Elternantrag aufzuheben"
      (revokeFosterStayRequired f t),
    branch s "family-court-competence-confirmed" [source]
      "Die Zuständigkeit des konkret bezeichneten Familiengerichts ist für das Verfahren festgestellt"
      (judicialCompetenceForReview competence source),
    branch s "review-decision-issued" [source] "Die gerichtliche Änderungs- oder Aufhebungsentscheidung wurde erlassen"
      (decision.issue.byCutoff source "Gerichtliche Entscheidung ist für diesen Umfang erlassen" t) decision.issue.occurred.time,
    branch s "review-decision-effective" [source] "Die konkret bezeichnete Änderungs- oder Aufhebungsentscheidung ist wirksam geworden"
      (reviewDecisionEffective decision source t) (decisionEffectTime decision),
    branch s "review-decision-final" [source] "Formelle Rechtskraft der konkreten Entscheidung ist gesondert festgestellt"
      (reviewDecisionFinal decision source t) decision.formalFinality.time]

def reservedRouteBranches (s : String) (r : ReservedCustodyRoute) (t : Tick) : List (Branch String) :=
  [branch s "reserved-custody-rule-applies" [unaffectedRoutesId]
    s!"Die Voraussetzungen des eigenständigen Sorgerechtswegs nach {reservedTransferProvision r} sind festgestellt"
    (reservedTransferApplies r t)]

def welfareBranches (s : String) (f : WelfareFacts) : List (Branch String) :=
  [branch s "default-welfare-standard-applies" [welfareStandardId]
      "Das Gericht hat für diese Angelegenheit den allgemeinen Kindeswohlmaßstab zu verwenden" (generalWelfareStandardApplies f),
    branch s "decision-meets-default-welfare-criteria" [welfareDecisionId]
      "Für die bezeichnete Entscheidung sind die Entscheidungsfaktoren nach § 1697a Absatz 1 und das bestmögliche Kindeswohl belegt"
      (selectedDecisionMeetsGeneralStandard f),
    branch s "developmental-period-assessment-required" [familyImprovementId]
      "Das Gericht muss die Verbesserung der Erziehungsverhältnisse im entwicklungsverträglichen Zeitraum berücksichtigen"
      (improvementAssessmentRequired f),
    branch s "developmental-period-assessment-documented" [familyImprovementId]
      "Rechtlich maßgeblicher Entwicklungszeitraum und Beurteilung der Erziehungsverhältnisse sind im konkreten Fall dokumentiert"
      (improvementAssessmentDocumented f),
    branch s "stability-of-child-must-be-considered" [childStabilityId]
      "Nach der Prognose gemäß § 1632 Absatz 4 Satz 2 Nummer 1 ist das Bedürfnis nach Kontinuität und Stabilität einzubeziehen"
      (continuityAssessmentRequired f),
    branch s "stability-of-child-considered" [childStabilityId]
      "Das Kindesbedürfnis nach kontinuierlichen und stabilen Lebensverhältnissen wurde einbezogen"
      (continuityAssessmentDocumented f),
    branch s "corresponding-assistance-welfare-factors" [youthWelfareCorrespondenceId]
      "Bei einschlägiger Hilfe nach SGB VIII sind Entwicklungsbeurteilung und bei Vorliegen der Prognose Stabilitätsbedürfnis entsprechend zu berücksichtigen"
      (.all [generalWelfareStandardApplies f, welfareInNamedAssistance f])]

def propertyTransitionBranches (s : String) (f : PropertyTransitionFacts) (t : Tick) : List (Branch String) :=
  [branch s "return-of-child-property-due" [propertyReturnId]
      "Mit Aufhören oder Ruhen der betroffenen Vermögenssorge ist die Herausgabepflicht gegenüber dem Kind ausgelöst"
      (childPropertyReturnDuty f t),
    branch s "property-returned-to-child" [propertyReturnId] "Der bezeichnete Vermögensgegenstand wurde wirksam an das Kind herausgegeben"
      (.all [f.handedToChildOrRecipient.byCutoff propertyReturnId "Leistung an das Kind oder einen rechtlich zuständigen Empfänger" t,
        match f.handedToChildOrRecipient.occurred.time with
        | some handedAt => childPropertyReturnDuty f handedAt
        | none => fact propertyReturnId "Zeitpunkt der zugeordneten Herausgabe ist bestimmt" .unknown])
      f.handedToChildOrRecipient.occurred.time,
    branch s "requested-administration-account-due" [propertyAccountId]
      "Auf wirksames Verlangen ist über die konkret bezeichnete Verwaltung Rechenschaft abzulegen. Nutzungen werden getrennt geprüft"
      (administrationAccountDuty f t),
    branch s "account-about-uses-due" [incomeAccountId]
      "Für die bezeichneten Nutzungen ist wegen des belegten Grundes zur Annahme der Verwendung entgegen § 1649 Rechenschaft abzulegen"
      (accountAboutUsesDuty f t),
    branch s "administration-account-supplied" [propertyAccountId]
      "Die geschuldete Rechenschaft über den bezeichneten Verwaltungsbereich wurde erbracht"
      (.all [administrationAccountDuty f t,
        f.suppliedAdministrationAccount.byCutoff propertyAccountId "Rechenschaft über den konkret bezeichneten Bereich ist belegt" t])
      f.suppliedAdministrationAccount.occurred.time]

def continuationBranches (s : String) (f : ContinuationFacts) (q : ThirdPartyTransaction) (t : Tick) : List (Branch String) :=
  [branch s "parent-can-continue-business-after-exit" [parentalContinuationId]
      "Elternteil darf das bezeichnete bisherige Sorgegeschäft im geprüften Zeitraum fortführen"
      (parentalContinuationAvailable f t),
    branch s "corresponding-continuation-under-suspension" [suspendedContinuationId]
      "Beim festgestellten Ruhen gilt die Fortführungsbefugnis mit den gesetzlichen Wissensgrenzen entsprechend"
      (.all [suspensionForContinuedBusiness f t, parentalContinuationAvailable f t]),
    branch s "third-party-can-invoke-continuation" [thirdPartyKnowledgeId]
      "Dritter kann sich wegen seines Wissensstands bei Vornahme auf die damals bestehende Fortführungsbefugnis berufen"
      (thirdPartyCanInvokeContinuation f q t) q.carriedOut.occurred.time,
    branch s "third-party-knowledge-bars-continuation" [thirdPartyKnowledgeId]
      "Die Kenntnis oder das Kennenmüssen bei Vornahme sperrt die Berufung des Dritten auf die Fortführungsbefugnis"
      (thirdPartyKnowledgeBarsReliance f q t) q.carriedOut.occurred.time]

def urgentBusinessBranches (s : String) (f : UrgentBusinessAfterDeathFacts) (t : Tick) : List (Branch String) :=
  [branch s "must-manage-urgent-business-after-child-death" [urgentAfterDeathId]
      "Wegen des Sorgeendes durch den Tod haben die Eltern das bezeichnete unaufschiebbare Geschäft zu besorgen"
      (urgentBusinessMustBeManaged f t),
    branch s "heir-can-arrange-different-care" [urgentAfterDeathId]
      "Von der ausgewiesenen Zeitmarke an kann der Erbe für das bezeichnete Geschäft anderweit Fürsorge treffen"
      (heirAbleToArrangeCare f t) f.heirCanArrangeDifferentCare.time]

private def scopeAt (t : Tick) : ScopeEvent := ⟨Event.known t, .yes⟩
private def noScopeEvent : ScopeEvent := ⟨noEvent, .no⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def prior (origin : OriginalDisposition) : PriorTitle := ⟨origin, .mainProceeding, scopeAt 6, .yes⟩
private def amendContact : AmendmentFacts := {
  prior := prior .contactDecision, goal := .changeArrangement,
  weightyReasons := .yes, reasonsAffectChildWelfareLastingly := .yes, preciselyThisChangeIndicated := .yes }
private def joint21626a : AmendmentFacts := {
  amendContact with
  prior := prior .commonCustodyUnder1626aTwo, goal := .transferJointCustodyToOneParent,
  weightyReasons := .no, reasonsAffectChildWelfareLastingly := .unknown,
  separationFactsReferToSameTitleAndScope := .yes,
  separation := {
    scope := .personal, twoLegalParentsAndSameChild := .yes, parentApplying := .otherLegalParent,
    liveApartNotMerelyTemporary := .yes, basis := .joint,
    otherParentConsented := Event.known 10, childAtLeastFourteenAtReferenceTime := .yes,
    childOpposedTransfer := noEvent, endingJointAndGrantingTransferBest := .no,
    filedSoleCustodyApplication := scopeAt 12, otherStatutoryArrangementRequired := .no } }
private def revokeProtection : AmendmentFacts := {
  prior := prior .protectiveDecisionUnder1666To1667, goal := .rescindProtectiveMeasure,
  priorChildWelfareRiskExisted := .yes, childWelfareRiskCurrentlyExists := .no,
  measurePreviouslyNeededForWelfareOrAvertingRisk := .yes, measureStillNeededForWelfareOrAvertingRisk := .unknown }
private def revokeStay : AmendmentFacts := {
  prior := prior .durableStayUnder1632Four, goal := .rescindFosterStay,
  parentsFiledStayRevocation := scopeAt 11, removalWouldEndangerChild := .no }
private def jurisdiction : JudicialCompetenceFacts := ⟨.yes, .yes, .yes⟩
private def decisionAnnounced : ReviewDecision := {
  issue := scopeAt 13, mode := .announcementToDesignatedParticipant, announcement := scopeAt 17,
  substantialContentDeterminesRecipient := .yes, verifiedAlternativeEffect := noScopeEvent,
  formalFinality := Event.known 23 }
private def decisionPending : ReviewDecision := { issue := noScopeEvent, announcement := noScopeEvent, formalFinality := noEvent }

private def pausedParent : CustodyDuringSeparation.SuspensionFacts := {
  scope := .personal, aroseForLegalCustodian := .yes, parentCapacityNow := .capable, parentIsMinorNow := .no,
  actualInabilityToExerciseNow := .no, factualSuspensionFinding := scopeAt 8, factualRevivalFinding := scopeAt 22,
  confidentialBirthConfirmed := noEvent, otherLegallyEffectiveSuspension := noScopeEvent, effectsOfOtherSuspensionContinue := .no }
private def lastingSuspension : CustodyDuringSeparation.OtherParentFacts := {
  scope := .personal, affectedAndOtherLegalParentsIdentified := .yes, priorSorge := .soleTransfer1671,
  preventedParent := { pausedParent with factualRevivalFinding := noScopeEvent },
  otherParentHasLegalExerciseCapacity := .yes, noProspectSuspensionWillEnd := .yes, transferContraryToChildWelfare := .no,
  transferToOtherParentOrder := noScopeEvent }
private def deceasedParent : CustodyDuringSeparation.CustodyLossFacts := {
  scope := .personal, cause := .naturalDeath, bothLegalParentsIdentified := .yes, survivingOrRemainingParentIsAlive := .yes,
  priorSorge := .motherSole1626aThree, actuallyDeceasedAt := Event.known 11, transferContraryToChildWelfare := .no }
private def parentDeclaredDead : CustodyDuringSeparation.CustodyLossFacts := {
  deceasedParent with
  cause := .declaredOrDeterminedDeath, actuallyDeceasedAt := noEvent,
  declaredDeath := {
    kind := .formallyDeclared, decisionEffective := Event.known 16,
    consideredPersonAndScopeMatched := .yes, legalDeathAt := some 9 },
  transferBackOrder := noScopeEvent }
private def initiallyDeclaredParentFoundAlive : CustodyDuringSeparation.CustodyLossFacts := {
  parentDeclaredDead with
  evidenceFormerParentAliveNow := .yes, formerParentAppliedForTransferBack := scopeAt 19,
  hadConsideredScopeBeforeLegalDeath := .yes, transferBackContraryToChildWelfare := .no }

private def bestWelfare : WelfareFacts := {
  proceedingConcernsMatterOfThisTitle := .yes, specialStandardSpecifiedForThisQuestion := .no,
  actualCircumstancesConsidered := .yes, actualOptionsConsidered := .yes,
  legitimateInterestsOfParticipantsConsidered := .yes, specificDecisionBestForChild := .yes,
  childLivesInFamilyFosterCare := .no, assistance := .noneOrOther, childIsActuallyRaisedAndCaredForInAssistance := .no }
private def fosterWelfare : WelfareFacts := {
  bestWelfare with
  childLivesInFamilyFosterCare := .yes, developmentallyReasonablePeriodIndividuallyDetermined := .yes,
  assessedHowFarParentsCircumstancesImproved := .yes, parentsCanNowRaiseTheChild := .no,
  stayPrognosis := {
    offeredAppropriateCounselingAndSupport := .yes, allowedDevelopmentalPeriodElapsed := .yes,
    sustainableImprovementWithinPeriod := .no, highProbabilityOfNoFutureImprovement := .yes,
    durableOrderRequiredForWelfare := .no },
  continuityAndStabilityConsidered := .yes }
private def assistedWelfare (assistance : WelfareAssistance) : WelfareFacts := {
  fosterWelfare with childLivesInFamilyFosterCare := .no, assistance, childIsActuallyRaisedAndCaredForInAssistance := .yes }

private def account : PropertyTransitionFacts := {
  exit := .terminated (scopeAt 8), parentAndChildIdentifiedForProperty := .yes,
  claimConcernsLivingChildAsBeneficiary := .yes,
  parentPreviouslyManagedChildProperty := .yes, propertyUnderPreviousManagement := .yes,
  requestForAdministrationAccount := scopeAt 12, disputedReceiptsAreUsesOfThisChildProperty := .yes,
  reasonToAssumeContraryUseUnder1649 := .yes, handedToChildOrRecipient := scopeAt 16,
  suppliedAdministrationAccount := scopeAt 20 }
private def suspendedAccounts : PropertyTransitionFacts := {
  account with exit := .suspended { pausedParent with scope := .property } }
private def noKnowledge : KnowledgeOfInterruption := ⟨noEvent, noEvent⟩
private def postponedKnowledge : KnowledgeOfInterruption := ⟨Event.known 17, noEvent⟩
private def continuation : ContinuationFacts := {
  exit := .terminated (scopeAt 9), identifiedParentAndBusiness := .yes, business := .assetCare,
  previouslyWithinResponsibilityOfParent := .yes, parentsKnowledge := postponedKnowledge }
private def personalContinuationDuringPause : ContinuationFacts := {
  continuation with exit := .suspended pausedParent, business := .personalCare, parentsKnowledge := noKnowledge }
private def transaction : ThirdPartyTransaction := ⟨scopeAt 13, .yes, noKnowledge⟩
private def afterChildDeath : UrgentBusinessAfterDeathFacts := {
  childDeath := Event.known 10, previousParentalCareEndedByThisDeath := .yes,
  stillOutstandingBusinessFromCare := .yes, dangerousToDeferThisBusiness := .yes,
  heirCanArrangeDifferentCare := Event.known 19 }

/-- Die vier materiellen Merkmale und die Prüfung eines Vergleichs werden nicht durch die Meldung eines Beschlusses ersetzt. -/
theorem ordinaryAmendmentCases :
    (regularAmendmentRequired amendContact 15).established = true ∧
    (regularAmendmentRequired { amendContact with weightyReasons := .no } 15).established false = true ∧
    unresolved (regularAmendmentRequired { amendContact with weightyReasons := .unknown } 15) = true ∧
    (regularAmendmentRequired { amendContact with reasonsAffectChildWelfareLastingly := .no } 15).established false = true ∧
    (regularAmendmentRequired { amendContact with prior := prior .approvedSettlement } 15).established = true ∧
    (regularAmendmentRequired { amendContact with prior := prior .privateAgreement } 15).established false = true ∧
    (regularAmendmentRequired { amendContact with prior := { (prior .contactDecision) with form := .interimRelief } }
      15).established false = true := by decide

theorem specialJointAmendmentCases :
    (changeFromCourtOrderedJointCustody joint21626a 20).established = true ∧
    (regularAmendmentRequired { joint21626a with weightyReasons := .yes, reasonsAffectChildWelfareLastingly := .yes }
      20).established false = true ∧
    (changeFromCourtOrderedJointCustody { joint21626a with
      separation := { joint21626a.separation with childOpposedTransfer := Event.known 14 } } 20).established false = true ∧
    (changeFromCourtOrderedJointCustody { joint21626a with separation := { joint21626a.separation with
      childOpposedTransfer := Event.known 14, endingJointAndGrantingTransferBest := .yes } } 20).established = true ∧
    (changeFromCourtOrderedJointCustody { joint21626a with separation :=
      { joint21626a.separation with otherStatutoryArrangementRequired := .yes } } 20).established false = true ∧
    (specialAmendmentBlockedByOtherRule { joint21626a with separation :=
      { joint21626a.separation with otherStatutoryArrangementRequired := .yes } } 20).established = true := by decide

theorem reservedRoutesCases :
    (reservedTransferApplies (.indefiniteSuspension lastingSuspension) 20).established = true ∧
    (reservedTransferApplies (.actualDeathOfParent deceasedParent) 20).established = true ∧
    (reservedTransferApplies (.declaredDeathOfParent parentDeclaredDead) 15).established false = true ∧
    (reservedTransferApplies (.declaredDeathOfParent parentDeclaredDead) 20).established = true ∧
    (reservedTransferApplies (.returningLivingParent initiallyDeclaredParentFoundAlive) 20).established = true ∧
    (reservedTransferApplies (.returningLivingParent
      { initiallyDeclaredParentFoundAlive with formerParentAppliedForTransferBack := noScopeEvent }) 20).established false = true := by decide

theorem protectiveRevocationCases :
    (revokeProtectiveMeasureRequired revokeProtection 20).established = true ∧
    (revokeProtectiveMeasureRequired { revokeProtection with
      childWelfareRiskCurrentlyExists := .yes, measureStillNeededForWelfareOrAvertingRisk := .no } 20).established = true ∧
    (revokeProtectiveMeasureRequired { revokeProtection with
      childWelfareRiskCurrentlyExists := .yes, measureStillNeededForWelfareOrAvertingRisk := .yes } 20).established false = true ∧
    unresolved (revokeProtectiveMeasureRequired { revokeProtection with childWelfareRiskCurrentlyExists := .unknown } 20) = true ∧
    (revokeProtectiveMeasureRequired { revokeProtection with
      prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .yes } 20).established = true ∧
    (revokeProtectiveMeasureRequired { revokeProtection with
      prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .yes,
      priorChildWelfareRiskExisted := .no, measureStillNeededForWelfareOrAvertingRisk := .yes } 20).established false = true ∧
    (revokeProtectiveMeasureRequired { revokeProtection with
      prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .no } 20).established false = true ∧
    (revokeFosterStayRequired revokeStay 20).established = true ∧
    (revokeFosterStayRequired { revokeStay with prior := prior .riskBoundStayUnder1632Four } 20).established = true ∧
    (revokeFosterStayRequired { revokeStay with parentsFiledStayRevocation := noScopeEvent } 20).established false = true ∧
    (revokeFosterStayRequired { revokeStay with removalWouldEndangerChild := .yes } 20).established false = true := by decide

theorem separateCompetenceAndDecisionEffectCases :
    (judicialCompetenceForReview jurisdiction amendmentId).established = true ∧
    (judicialCompetenceForReview { jurisdiction with territorialCourtForThisProceeding := .no } amendmentId).established false = true ∧
    (regularAmendmentRequired amendContact 15).established = true ∧
    (reviewDecisionEffective decisionAnnounced amendmentId 15).established false = true ∧
    (reviewDecisionEffective decisionAnnounced amendmentId 17).established = true ∧
    (reviewDecisionFinal decisionAnnounced amendmentId 17).established false = true ∧
    (reviewDecisionFinal decisionAnnounced amendmentId 23).established = true ∧
    unresolved (reviewDecisionFinal { decisionAnnounced with formalFinality := Event.known 8 } amendmentId 20) = true ∧
    (reviewDecisionEffective { decisionAnnounced with substantialContentDeterminesRecipient := .no } amendmentId 20).established false = true ∧
    unresolved (reviewDecisionEffective { decisionAnnounced with announcement := scopeAt 8 } amendmentId 20) = true := by decide

theorem developmentalAndWelfareCases :
    (selectedDecisionMeetsGeneralStandard bestWelfare).established = true ∧
    (generalWelfareStandardApplies { bestWelfare with specialStandardSpecifiedForThisQuestion := .yes }).established false = true ∧
    (improvementAssessmentRequired fosterWelfare).established = true ∧
    (improvementAssessmentDocumented fosterWelfare).established = true ∧
    (continuityAssessmentRequired fosterWelfare).established = true ∧
    (continuityAssessmentRequired { fosterWelfare with stayPrognosis :=
      { fosterWelfare.stayPrognosis with sustainableImprovementWithinPeriod := .yes } }).established false = true ∧
    (continuityAssessmentRequired (assistedWelfare .assistance34)).established = true ∧
    (continuityAssessmentRequired (assistedWelfare .assistance35aTwoFour)).established = true ∧
    (improvementAssessmentRequired (assistedWelfare .assistance35aTwoThree)).established false = true ∧
    (improvementAssessmentRequired { (assistedWelfare .assistance35aTwoThree) with
      childLivesInFamilyFosterCare := .yes }).established = true := by decide

theorem separatePropertyAndAccountCases :
    (childPropertyReturnDuty account 10).established = true ∧
    (administrationAccountDuty account 10).established false = true ∧
    (administrationAccountDuty account 12).established = true ∧
    (administrationAccountDuty { account with propertyUnderPreviousManagement := .no } 12).established = true ∧
    (childPropertyReturnDuty { account with propertyUnderPreviousManagement := .no } 12).established false = true ∧
    (accountAboutUsesDuty account 12).established = true ∧
    (accountAboutUsesDuty { account with reasonToAssumeContraryUseUnder1649 := .no } 20).established false = true ∧
    unresolved (accountAboutUsesDuty { account with reasonToAssumeContraryUseUnder1649 := .unknown } 20) = true ∧
    (childPropertyReturnDuty { account with exit := .propertyCareOtherwiseEnded (scopeAt 8) } 20).established = true ∧
    (childPropertyReturnDuty suspendedAccounts 20).established = true ∧
    (childPropertyReturnDuty suspendedAccounts 22).established false = true ∧
    (administrationAccountDuty suspendedAccounts 22).established = true ∧
    (childPropertyReturnDuty { account with claimConcernsLivingChildAsBeneficiary := .no } 20).established false = true ∧
    (childPropertyReturnDuty { account with exit := .suspended pausedParent } 20).established false = true := by decide

theorem continuationAndThirdPartyCases :
    (parentalContinuationAvailable continuation 8).established false = true ∧
    (parentalContinuationAvailable continuation 13).established = true ∧
    (parentalContinuationAvailable continuation 17).established false = true ∧
    (thirdPartyCanInvokeContinuation continuation transaction 20).established = true ∧
    (thirdPartyKnowledgeBarsReliance continuation { transaction with thirdPartyKnowledge :=
      ⟨noEvent, Event.known 13⟩ } 20).established = true ∧
    (thirdPartyCanInvokeContinuation continuation { transaction with thirdPartyKnowledge :=
      ⟨noEvent, Event.known 13⟩ } 20).established false = true ∧
    (thirdPartyCanInvokeContinuation continuation { transaction with thirdPartyKnowledge := postponedKnowledge } 20).established = true ∧
    unresolved (thirdPartyCanInvokeContinuation continuation { transaction with thirdPartyKnowledge := {} } 20) = true ∧
    (parentalContinuationAvailable personalContinuationDuringPause 20).established = true ∧
    (parentalContinuationAvailable personalContinuationDuringPause 22).established false = true ∧
    (parentalContinuationAvailable { personalContinuationDuringPause with business := .assetCare } 20).established false = true := by decide

theorem urgentBusinessAfterDeathCases :
    (urgentBusinessMustBeManaged afterChildDeath 9).established false = true ∧
    (urgentBusinessMustBeManaged afterChildDeath 15).established = true ∧
    (urgentBusinessMustBeManaged afterChildDeath 19).established false = true ∧
    (urgentBusinessMustBeManaged { afterChildDeath with dangerousToDeferThisBusiness := .no } 15).established false = true ∧
    (urgentBusinessMustBeManaged { afterChildDeath with previousParentalCareEndedByThisDeath := .no } 15).established false = true ∧
    unresolved (urgentBusinessMustBeManaged { afterChildDeath with heirCanArrangeDifferentCare := {} } 15) = true := by decide

private def childAndMatter := "Kind und bezeichneter Sorge- oder Umgangsbereich"
private def selectedProperty := "Kind und bezeichnetes früher verwaltetes Vermögen"
private def selectedBusiness := "Elternteil und bezeichnetes früheres Sorgegeschäft"

private def demo (id description : String) (findings : List (Branch String)) (t : Tick) (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  { id := "SORGE-WECHSEL-" ++ id, description, findings, asOf := some t, premises,
    issues := issues ++ ((premises.filter (·.evidence == .disputed)).map (·.label)).eraseDups }

private def amendmentCase (id description : String) (f : AmendmentFacts) (t : Tick := 20)
    (competence : JudicialCompetenceFacts := jurisdiction) (decision : ReviewDecision := decisionPending) : PackageCase :=
  demo id description (amendmentBranches childAndMatter f competence decision t) t
    (if f.prior.form == .interimRelief then ["Änderung der einstweiligen Anordnung nach § 54 FamFG bleibt eine eigene Verfahrensfrage."] else [])

private def reservedCase (id description : String) (route : ReservedCustodyRoute) (t : Tick := 20) : PackageCase :=
  demo id description (reservedRouteBranches childAndMatter route t) t

private def welfareCase (id description : String) (f : WelfareFacts) : PackageCase :=
  demo id description (welfareBranches childAndMatter f) 20

private def propertyCase (id description : String) (f : PropertyTransitionFacts) (t : Tick := 20) : PackageCase :=
  demo id description (propertyTransitionBranches selectedProperty f t) t
    (if f.claimConcernsLivingChildAsBeneficiary == .no then
      ["Herausgabe für den Nachlass und erbrechtliche Anspruchsinhaberschaft sind eigene Rechtsfragen."] else [])

private def continuationCase (id description : String) (f : ContinuationFacts) (q : ThirdPartyTransaction) (t : Tick := 20) : PackageCase :=
  demo id description (continuationBranches selectedBusiness f q t) t

private def urgentCase (id description : String) (f : UrgentBusinessAfterDeathFacts) (t : Tick := 20) : PackageCase :=
  demo id description (urgentBusinessBranches selectedBusiness f t) t

def package : Package := {
  id := "custody-decisions-and-transition", title := "Änderung, Kindeswohl und Übergang nach §§ 1696–1698b BGB", cases := [
    amendmentCase "CHANGE-NOTICE-PENDING" "Triftige, das Kindeswohl nachhaltig berührende Gründe sind für die Abänderung festgestellt. Der Beschluss ist bei t13 erlassen und seine Bekanntgabe bei t17 steht bei t15 noch aus."
      amendContact 15 jurisdiction decisionAnnounced,
    amendmentCase "CHANGE-NOTICE-EFFECTIVE" "Der Beschluss ist dem nach dem wesentlichen Inhalt maßgeblichen Beteiligten bei t17 wirksam bekanntgegeben worden. Die formelle Rechtskraft tritt bei t23 ein."
      amendContact 17 jurisdiction decisionAnnounced,
    amendmentCase "CHANGE-FINAL" "Bei t23 sind Bekanntgabe und Eintritt der formellen Rechtskraft festgestellt."
      amendContact 23 jurisdiction decisionAnnounced,
    amendmentCase "CHANGE-FINAL-IMPOSSIBLE-SEQUENCE" "Für denselben Beschluss sind fälschlich Rechtskraft bei t8 und Erlass bei t13 eingetragen."
      amendContact 20 jurisdiction { decisionAnnounced with formalFinality := Event.known 8 },
    amendmentCase "CHANGE-NOTICE-WRONG-RECIPIENT" "Rechtlich einschlägiger Beschluss ist erlassen. Bekanntgabe erfolgte an eine andere Person als den nach dem wesentlichen Inhalt bezeichneten Beteiligten."
      amendContact 20 jurisdiction { decisionAnnounced with substantialContentDeterminesRecipient := .no, formalFinality := noEvent },
    amendmentCase "CHANGE-NOTICE-IMPOSSIBLE-SEQUENCE" "Der als maßgeblich eingegebene Bekanntgabezeitpunkt t8 liegt vor dem Erlass bei t13."
      amendContact 20 jurisdiction { decisionAnnounced with announcement := scopeAt 8, formalFinality := noEvent },
    amendmentCase "CHANGE-COURT-NOT-COMPETENT" "Sachliche und internationale Zuständigkeit sind belegt. Örtliche Zuständigkeit des konkret bezeichneten Gerichts ist verneint."
      amendContact 20 { jurisdiction with territorialCourtForThisProceeding := .no },
    amendmentCase "CHANGE-REASONS-OPEN" "Ob triftige Gründe bestehen, ist offen. Nachhaltige Berührung des Kindeswohls ist belegt."
      { amendContact with weightyReasons := .unknown },
    amendmentCase "CHANGE-NONLASTING-REASONS" "Triftige Gründe berühren das Kindeswohl ausdrücklich nicht nachhaltig."
      { amendContact with reasonsAffectChildWelfareLastingly := .no },
    amendmentCase "APPROVED-SETTLEMENT" "Der gerichtlich gebilligte Vergleich über Umgang ist der rechtlich festgestellte Ausgangstitel. Für die bezeichnete Änderung bestehen triftige und nachhaltig wirkende Gründe."
      { amendContact with prior := prior .approvedSettlement },
    amendmentCase "PRIVATE-AGREEMENT" "Die Eltern trafen eine private Umgangsvereinbarung. Ein gerichtlich gebilligter Vergleich ist ausdrücklich ausgeschlossen."
      { amendContact with prior := prior .privateAgreement },
    amendmentCase "INTERIM-SEPARATE-PROCEDURE" "Überprüft werden soll eine einstweilige Anordnung. Dieser Fall liefert keine Voraussetzungen des eigenständigen Verfahrens nach § 54 FamFG."
      { amendContact with prior := { (prior .contactDecision) with form := .interimRelief } },
    amendmentCase "TRANSFER-FROM-COURT-JOINT" "Gemeinsame Ausgangssorge folgt gerichtlicher Übertragung nach § 1626a Abs. 2. Die Voraussetzungen des Zustimmungswegs nach § 1671 Abs. 1 sind festgestellt."
      joint21626a,
    amendmentCase "TRANSFER-CHILD-OBJECTS" "Das vierzehnjährige Kind widerspricht der Übertragung wirksam bei t14. Die abweichende Kindeswohlprognose ist verneint."
      { joint21626a with separation := { joint21626a.separation with childOpposedTransfer := Event.known 14 } },
    amendmentCase "TRANSFER-BEST-WELFARE" "Der Widerspruch des vierzehnjährigen Kindes verhindert die Zustimmungsroute. Die Übertragung entspricht nach rechtlicher Beurteilung dem Kindeswohl am besten."
      { joint21626a with separation := { joint21626a.separation with
        childOpposedTransfer := Event.known 14, endingJointAndGrantingTransferBest := .yes } },
    amendmentCase "TRANSFER-OTHER-RULE" "Ein anderweitig zwingender Sorgegrund steht der beantragten Übertragung entgegen."
      { joint21626a with separation := { joint21626a.separation with otherStatutoryArrangementRequired := .yes } },
    reservedCase "SUSPENSION-TRANSFER-1678" "Privilegierte Alleinsorge ruht ohne Aussicht auf Wegfall. § 1678 Abs. 2 wird als eigener Weg geprüft."
      (.indefiniteSuspension lastingSuspension),
    reservedCase "DEATH-TRANSFER-1680" "Ein Elternteil starb mit Alleinsorge nach § 1626a Abs. 3. Die Übertragung widerspricht dem Kindeswohl nicht."
      (.actualDeathOfParent deceasedParent),
    reservedCase "DECLARED-DEATH-1681" "Die Todeserklärung ist bei t16 wirksam. Die bisherige Sorgezuordnung fällt in den Anwendungsbereich des § 1681 Abs. 1."
      (.declaredDeathOfParent parentDeclaredDead),
    reservedCase "RETURN-1681" "Das Fortleben des für tot erklärten Elternteils ist festgestellt. Er beantragt die frühere Sorge zurück."
      (.returningLivingParent initiallyDeclaredParentFoundAlive),
    amendmentCase "PROTECTION-RISK-ENDED" "Die Kindeswohlgefahr ist entfallen. Ob gerade die Maßnahme noch erforderlich wäre, bleibt offen."
      revokeProtection,
    amendmentCase "PROTECTION-MEASURE-UNNECESSARY" "Die Gefahr besteht noch. Die konkrete Maßnahme ist zu ihrer Abwehr nicht mehr erforderlich."
      { revokeProtection with childWelfareRiskCurrentlyExists := .yes, measureStillNeededForWelfareOrAvertingRisk := .no },
    amendmentCase "PROTECTION-CONTINUES" "Die Gefährdung und Erforderlichkeit der konkreten Maßnahme bestehen fort."
      { revokeProtection with childWelfareRiskCurrentlyExists := .yes, measureStillNeededForWelfareOrAvertingRisk := .yes },
    amendmentCase "PROTECTION-OTHER-STATUTE" "Die Maßnahme nach einer anderen BGB-Norm verlangt gesetzlich Gefahrenabwehr oder Kindeswohlerforderlichkeit. Die Gefahr ist entfallen."
      { revokeProtection with prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .yes },
    amendmentCase "PROTECTION-OTHER-STATUTE-NEVER-RISK" "Die andere Schutzmaßnahme war und bleibt zum Wohl des Kindes erforderlich. Eine Kindeswohlgefährdung bestand in diesem Fall zu keinem Zeitpunkt."
      { revokeProtection with
        prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .yes,
        priorChildWelfareRiskExisted := .no, measureStillNeededForWelfareOrAvertingRisk := .yes },
    amendmentCase "PROTECTION-NOT-SUBJECT-TO-THRESHOLD" "Die gesetzliche Grundlage der anderen Anordnung setzt den besonderen Schutz- oder Erforderlichkeitsmaßstab ausdrücklich nicht voraus."
      { revokeProtection with prior := prior .otherBgbProtectiveDecision, otherBgbMeasureOnlyForRiskOrWelfare := .no },
    amendmentCase "STAY-REVOKE-DURABLE" "Wirksamer Elternantrag auf Aufhebung der Daueranordnung liegt vor. Die Wegnahme von der Pflegeperson gefährdet das Kindeswohl nicht."
      revokeStay,
    amendmentCase "STAY-REVOKE-RISK-BOUND" "Eine Anordnung zum gefahrbezogenen Verbleib nach § 1632 Abs. 4 Satz 1 ist förmlich Gegenstand des Elternantrags in der Hauptsache."
      { revokeStay with prior := prior .riskBoundStayUnder1632Four },
    amendmentCase "STAY-NO-PARENT-REQUEST" "Elternantrag auf Aufhebung fehlt ausdrücklich. Die mögliche Wegnahmegefährdung ist verneint."
      { revokeStay with parentsFiledStayRevocation := noScopeEvent },
    amendmentCase "STAY-REMOVAL-UNSAFE" "Ein Elternantrag ist wirksam gestellt. Die Wegnahme würde das Kindeswohl gefährden."
      { revokeStay with removalWouldEndangerChild := .yes },
    welfareCase "DEFAULT-WELFARE" "Die rechtlich einschlägige Materie, reale Gegebenheiten und Möglichkeiten, berechtigte Interessen sowie das beste Kindeswohl sind festgestellt."
      bestWelfare,
    welfareCase "SPECIAL-WELFARE-STANDARD" "Für die Frage gilt ein gesetzlich besonderer Maßstab. Welcher Inhalt unter der Sondervorschrift entscheidet, ist eine gesonderte Rechtsfrage."
      { bestWelfare with specialStandardSpecifiedForThisQuestion := .yes },
    welfareCase "DEFAULT-INTERESTS-OPEN" "Ob die berechtigten Interessen aller Beteiligten bei der Wahl der Entscheidung berücksichtigt wurden, ist offen."
      { bestWelfare with legitimateInterestsOfParticipantsConsidered := .unknown },
    welfareCase "FOSTER-STABILITY-REQUIRED" "Für das Kind in Familienpflege konnte die Erziehungsfähigkeit im vertretbaren Zeitraum trotz geeigneter Hilfe nicht nachhaltig wiederhergestellt werden. Die negative Prognose trägt. Eine dauerhafte Verbleibensanordnung ist ausdrücklich nicht erforderlich."
      fosterWelfare,
    welfareCase "FOSTER-IMPROVEMENT-CONTRAST" "Innerhalb des für das Kind vertretbaren Zeitraums ist nachhaltige Verbesserung belegt. Ob die Eltern das Kind jetzt selbst erziehen können, ist positiv festgestellt."
      { fosterWelfare with
        parentsCanNowRaiseTheChild := .yes,
        stayPrognosis := { fosterWelfare.stayPrognosis with sustainableImprovementWithinPeriod := .yes } },
    welfareCase "FOSTER-DEVELOPMENT-PERIOD-OPEN" "Der vertretbare Zeitraum und ob er bereits verstrichen ist, sind offen. Die Pflicht zur Berücksichtigung der Verbesserung steht zur Prüfung."
      { fosterWelfare with
        developmentallyReasonablePeriodIndividuallyDetermined := .unknown,
        stayPrognosis := { fosterWelfare.stayPrognosis with allowedDevelopmentalPeriodElapsed := .unknown } },
    welfareCase "ASSISTANCE-34" "Erziehung und Betreuung erfolgen durch die qualifizierte Hilfe nach § 34 SGB VIII."
      (assistedWelfare .assistance34),
    welfareCase "ASSISTANCE-35A-FOUR" "Erziehung und Betreuung erfolgen durch die qualifizierte Hilfe nach § 35a Abs. 2 Nr. 4 SGB VIII."
      (assistedWelfare .assistance35aTwoFour),
    welfareCase "ASSISTANCE-35A-THREE-OUTSIDE" "Nur Hilfe nach § 35a Abs. 2 Nr. 3 SGB VIII ist festgestellt. Familienpflege im Sinne der Vorschrift besteht ausdrücklich nicht."
      (assistedWelfare .assistance35aTwoThree),
    welfareCase "ASSISTANCE-35A-THREE-AND-FOSTER" "Familienpflege ist unabhängig von der Hilfe nach § 35a Abs. 2 Nr. 3 SGB VIII rechtlich festgestellt."
      { (assistedWelfare .assistance35aTwoThree) with childLivesInFamilyFosterCare := .yes },
    propertyCase "PROPERTY-BEFORE-DEMAND" "Vermögenssorge ist seit t8 beendet. Ein Rechenschaftsverlangen wird erst bei t12 wirksam."
      account 10,
    propertyCase "PROPERTY-ACCOUNTING" "Nach Beendigung der Vermögenssorge bei t8 wurde Rechenschaft wirksam verlangt. Ein Grund für die Annahme der Verwendung konkreter Nutzungen entgegen § 1649 besteht."
      account,
    propertyCase "PROPERTY-ACCOUNTING-WITHOUT-ITEM" "Rechenschaft über die beendete Vermögenssorge wird bei t12 wirksam verlangt. Der gesondert geprüfte Gegenstand gehörte nicht zum Kindesvermögen."
      { account with propertyUnderPreviousManagement := .no, handedToChildOrRecipient := noScopeEvent },
    propertyCase "PROPERTY-USES-NO-GROUNDS" "Ein gültiges Rechenschaftsverlangen liegt vor. Gründe für die Annahme einer zweckwidrigen Verwendung der konkret bezeichneten Nutzungen sind ausgeschlossen."
      { account with reasonToAssumeContraryUseUnder1649 := .no },
    propertyCase "PROPERTY-USES-GROUNDS-OPEN" "Ob Gründe für die Annahme der zweckwidrigen Verwendung vorliegen, ist offen."
      { account with reasonToAssumeContraryUseUnder1649 := .unknown },
    propertyCase "PROPERTY-OTHER-END" "Die Vermögenssorge ist im konkreten Umfang aus einem anderen rechtlich geprüften Grund beendet."
      { account with exit := .propertyCareOtherwiseEnded (scopeAt 8) },
    propertyCase "PROPERTY-SUSPENDED-AND-RESTARTED" "Vermögenssorge ruhte bei Antrag und Herausgabe. Sie lebt ab t22 wieder auf. Die frühere Übergangsphase und das damalige Rechenschaftsverlangen werden weiter ausgewiesen."
      suspendedAccounts 22,
    propertyCase "PROPERTY-ONLY-PERSONAL-SUSPENSION" "Ruhen betrifft ausschließlich die Personensorge. Es ist kein Aufhören der Vermögenssorge im betrachteten Umfang festgestellt."
      { account with exit := .suspended pausedParent },
    propertyCase "PROPERTY-AFTER-CHILD-DEATH" "Das Kind ist verstorben. Die Frage, wer jetzt Herausgabe für den Nachlass verlangen kann, benötigt eine eigene erbrechtliche Zuordnung."
      { account with
        claimConcernsLivingChildAsBeneficiary := .no, requestForAdministrationAccount := noScopeEvent,
        handedToChildOrRecipient := noScopeEvent, suppliedAdministrationAccount := noScopeEvent },
    continuationCase "PARENT-FORTFUEHRUNG-BEFORE-KNOWLEDGE" "Sorge endet bei t9. Das Geschäft wird bei t13 vorgenommen. Elternteil erfährt das Sorgeende erst bei t17."
      continuation transaction 13,
    continuationCase "PARTY-RELIANCE-EVALUATED-LATER" "Bewertung bei t20. Beim Geschäft bei t13 war die Fortführungsbefugnis gegeben und der Dritte kannte das Sorgeende nicht und musste es nicht kennen."
      continuation transaction,
    continuationCase "PARTY-CONSTRUCTIVE-KNOWLEDGE" "Der Dritte musste bei Vornahme bei t13 das Sorgeende kennen. Für den Elternteil war die Endlage bei t13 noch unbekannt."
      continuation { transaction with thirdPartyKnowledge := ⟨noEvent, Event.known 13⟩ },
    continuationCase "PARTY-LATER-KNOWLEDGE" "Der Dritte erfährt die Beendigung erst bei t17. Ob er sich berufen kann, wird für das Geschäft bei t13 geprüft."
      continuation { transaction with thirdPartyKnowledge := postponedKnowledge },
    continuationCase "PARTY-KNOWLEDGE-OPEN" "Belege zum Kenntnisstand und Kennenmüssen des Dritten bei Vornahme des Geschäfts fehlen."
      continuation { transaction with thirdPartyKnowledge := {} },
    continuationCase "PARENT-KNOWLEDGE-REQUIRED" "Der Elternteil hätte die Beendigung ab t12 kennen müssen. Eigene Kenntnis ist erst bei t17 festgestellt."
      { continuation with parentsKnowledge := ⟨Event.known 17, Event.known 12⟩ } transaction,
    continuationCase "PARENT-CONTINUATION-SUSPENDED" "Personensorge ruht seit t8. Das Geschäft gehört zu genau diesem Bereich. Kenntnis und Kennenmüssen sind bis zum Bezugszeitpunkt ausgeschlossen."
      personalContinuationDuringPause transaction,
    continuationCase "PARENT-CONTINUATION-RESUMED" "Das Ruhen der Sorge endet wirksam bei t22. Der Dritte hatte bei t13 ein Geschäft aus dem Bereich der damals ruhenden Personensorge vorgenommen."
      personalContinuationDuringPause transaction 22,
    urgentCase "URGENT-BEFORE-HEIR-READINESS" "Die Sorge endet durch den Tod bei t10. Gefahr des Aufschubs und Unaufschiebbarkeit sind rechtlich festgestellt. Der Erbe kann erst bei t19 anderweit Fürsorge treffen."
      afterChildDeath 15,
    urgentCase "URGENT-AT-HEIR-READINESS" "Der Erbe kann bei t19 anderweit Fürsorge treffen. Ob sein Handeln bereits erfolgt ist, wird für diese Endgrenze nicht vorausgesetzt."
      afterChildDeath 19,
    urgentCase "BUSINESS-DEFERABLE" "Das Geschäft kann ohne Gefahr aufgeschoben werden."
      { afterChildDeath with dangerousToDeferThisBusiness := .no } 15,
    urgentCase "URGENT-HEIR-READINESS-OPEN" "Gefahr des Aufschubs ist festgestellt. Noch offen ist, ob der Erbe schon anderweit Fürsorge treffen kann."
      { afterChildDeath with heirCanArrangeDifferentCare := {} } 15 ] }

end GermanLegalLean.BGB.CustodyDecisionsAndTransition
