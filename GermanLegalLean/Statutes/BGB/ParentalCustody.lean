import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.ParentalCustody

open KinshipAndParentage (Event Capacity capacityIs)

private def parentDutyId := "bgb.1626.1.1.care-right-and-duty"
private def personalCareId := "bgb.1626.1.2.personal-care"
private def propertyCareId := "bgb.1626.1.2.property-care"
private def developmentId := "bgb.1626.2.1.growing-independence"
private def discussionId := "bgb.1626.2.2.discuss-and-seek-agreement"
private def parentContactId := "bgb.1626.3.1.contact-with-both"
private def otherContactId := "bgb.1626.3.2.other-close-contacts"
private def jointCareId := "bgb.1626a.1.1.joint-custody"
private def declarationsId := "bgb.1626a.1.1.1.joint-declarations"
private def marriageId := "bgb.1626a.1.1.2.marriage"
private def courtAllocationId := "bgb.1626a.1.1.3.court-allocation"
private def courtTransferId := "bgb.1626a.2.1.court-duty-to-transfer"
private def transferPresumptionId := "bgb.1626a.2.2.welfare-presumption"
private def motherOnlyId := "bgb.1626a.3.1.default-maternal-custody"
private def unqualifiedId := "bgb.1626b.1.1.no-condition-or-term"
private def beforeBirthId := "bgb.1626b.2.1.prenatal-declaration"
private def priorCourtId := "bgb.1626b.3.1.prior-order"
private def personalDeclarationId := "bgb.1626c.1.1.personal-declaration"
private def consentNeededId := "bgb.1626c.2.1.limited-parent-consent"
private def personalConsentId := "bgb.1626c.2.2.personal-unconditional-consent"
private def courtConsentId := "bgb.1626c.2.3.court-replacement"
private def publicDeedId := "bgb.1626d.1.1.public-record"
private def noticeId := "bgb.1626d.2.1.youth-office-notice"
private def invalidityId := "bgb.1626e.1.formal-invalidity"
private def careExerciseId := "bgb.1627.1.exercise"
private def seekAgreementId := "bgb.1627.2.seek-agreement"
private def courtDecisionId := "bgb.1628.1.decision-transfer"
private def courtConditionsId := "bgb.1628.2.limits-and-obligations"
private def parentalRepresentationId := "bgb.1629.1.1.parental-representation"
private def jointRepresentationId := "bgb.1629.1.2.joint-action"
private def oneRecipientId := "bgb.1629.1.2.one-parent-recipient"
private def soleRepresentationId := "bgb.1629.1.3.sole-or-delegated-action"
private def emergencyId := "bgb.1629.1.4.emergency-action"
private def emergencyNoticeId := "bgb.1629.1.4.emergency-notice"
private def exclusionId := "bgb.1629.2.1.section1824-exclusion"
private def supportInCareId := "bgb.1629.2.2.support-claim-in-care"
private def withdrawalId := "bgb.1629.2.3.court-withdrawal"
private def paternityExceptionId := "bgb.1629.2.3.paternity-determination-exception"
private def clarificationBarId := "bgb.1629.2a.1.clarification-proceeding-bar"
private def ownNameId := "bgb.1629.3.1.own-name"
private def separationId := "bgb.1629.3.1.1.separated"
private def pendingId := "bgb.1629.3.1.2.pending-proceeding"
private def bindsChildId := "bgb.1629.3.2.binding-child"
private def representationDebtId := "bgb.1629a.1.1.represented-act"
private def successionDebtId := "bgb.1629a.1.1.succession-during-minority"
private def consentDebtId := "bgb.1629a.1.1.minor-with-parental-consent"
private def approvedDebtId := "bgb.1629a.1.1.court-approved-transaction"
private def liabilityCapId := "bgb.1629a.1.1.assets-at-majority"
private def correspondingId := "bgb.1629a.1.2.corresponding-section1990-1991"
private def businessExceptionId := "bgb.1629a.2.1.business-exception"
private def personalNeedsId := "bgb.1629a.2.1.personal-needs-exception"
private def creditorRightsId := "bgb.1629a.3.1.other-creditor-rights"
private def debtPresumptionId := "bgb.1629a.4.1.presumption-debt-after-majority"
private def tradePresumptionId := "bgb.1629a.4.1.commercial-business"
private def assetsPresumptionId := "bgb.1629a.4.2.presumption-assets-at-majority"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive Area where
  | personal | property
  deriving BEq, DecidableEq, Repr

structure CareFacts where
  legalParentInCareRelationship : Evidence := .unknown
  childIsMinor : Evidence := .unknown
  hasJointCareInMatter : Evidence := .unknown
  caringOrEducating : Evidence := .unknown
  discussionAppropriateByDevelopment : Evidence := .unknown
  otherPersonHasBond : Evidence := .unknown
  maintainingOtherBondHelpsDevelopment : Evidence := .unknown
  contactOrdinaryRuleApplies : Evidence := .unknown
  otherContactOrdinaryRuleApplies : Evidence := .unknown
  parentsDisagreeInMatter : Evidence := .unknown
  deriving Repr

def careRelationship (f : CareFacts) : Guard :=
  .all [fact parentDutyId "Elternteil im konkreten Sorgeverhältnis" f.legalParentInCareRelationship,
    fact parentDutyId "Das Kind ist minderjährig" f.childIsMinor]

def responsibilities (f : CareFacts) (area : Area) : Guard :=
  let source := if area == .personal then personalCareId else propertyCareId
  .all [careRelationship f, .atom ⟨"Der bezeichnete Teil gehört zur elterlichen Sorge", .yes, .comparison, [source]⟩]

def developmentDuty (f : CareFacts) : Guard :=
  .all [careRelationship f, fact developmentId "Pflege und Erziehung des Kindes betroffen" f.caringOrEducating]

def discussionDuty (f : CareFacts) : Guard :=
  .all [careRelationship f,
    fact discussionId "Ein Gespräch über die Sorgefrage ist nach dem Entwicklungsstand angezeigt"
      f.discussionAppropriateByDevelopment]

def regularParentContact (f : CareFacts) : Guard :=
  .all [careRelationship f, fact parentContactId "Die Regelannahme trägt nach Einzelfallprüfung" f.contactOrdinaryRuleApplies]

def otherContactSupportsWelfare (f : CareFacts) : Guard :=
  .all [careRelationship f, fact otherContactId "Das Kind hat eine Bindung zu dieser Person" f.otherPersonHasBond,
    fact otherContactId "Die Aufrechterhaltung der Bindung fördert die kindliche Entwicklung"
      f.maintainingOtherBondHelpsDevelopment,
    fact otherContactId "Die Regelannahme trägt für diese weitere Person" f.otherContactOrdinaryRuleApplies]

def jointExercise (f : CareFacts) : Guard :=
  .all [careRelationship f, fact careExerciseId "Eltern üben die Sorge für diese Frage gemeinsam aus" f.hasJointCareInMatter]

def dutyToSeekAgreement (f : CareFacts) : Guard :=
  .all [jointExercise f, fact seekAgreementId "Die Eltern sind in der Sorgefrage uneinig" f.parentsDisagreeInMatter]

inductive RecordForm where
  | publicDeed | admissibleHearingRecord155aFive | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

def acceptableRecord (record : RecordForm) : Guard :=
  fact publicDeedId "Öffentliche Beurkundung oder zulässige gerichtliche Niederschrift nach § 155a Absatz 5 FamFG belegt"
    (match record with
      | .publicDeed | .admissibleHearingRecord155aFive => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure PersonalRecordedAct where
  event : Event := {}
  declaredPersonally : Evidence := .unknown
  conditional : Evidence := .unknown
  fixedTerm : Evidence := .unknown
  recordForm : RecordForm := .unknown
  deriving Repr

def noConditionOrTerm (f : PersonalRecordedAct) (source : String) : Guard :=
  .all [absent source "Bedingung in der Erklärung enthalten" f.conditional,
    absent source "Zeitbestimmung in der Erklärung enthalten" f.fixedTerm]

inductive PriorCourtKind where
  | transfer1626a | soleCustody1671 | modification1696OneOne | other | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PriorCourtOrder where
  kind : PriorCourtKind := .unknown
  decision : Event := {}
  sameMatter : Evidence := .unknown
  deriving Repr

def courtDecisionBar (d : PriorCourtOrder) (f : PersonalRecordedAct) : Guard :=
  let covered := fact priorCourtId "Vorausgehende Entscheidung nach § 1626a Absatz 1 Nummer 3, § 1671 oder § 1696 Absatz 1 Satz 1"
    (match d.kind with
      | .transfer1626a | .soleCustody1671 | .modification1696OneOne => .yes
      | .other | .none => .no | .unknown => .unknown | .disputed => .disputed)
  let chronological := match f.event.time, d.decision.occurred, d.decision.time with
    | some t, .yes, some decisionAt =>
      if decisionAt == t then fact priorCourtId "Die Reihenfolge innerhalb der Zeitmarke ist ungeklärt" .unknown
      else d.decision.byCutoff priorCourtId "Entscheidung vor Abgabe der Sorgeerklärung getroffen" t
    | some t, _, _ => d.decision.byCutoff priorCourtId "Entscheidung vor Abgabe der Sorgeerklärung getroffen" t
    | none, _, _ => fact priorCourtId "Zeitliche Einordnung der Erklärung zur Entscheidung" .unknown
  .all [covered, chronological, fact priorCourtId "Entscheidung betrifft genau diesen Sorgerechtsbereich" d.sameMatter]

structure CustodyConsent where
  priorConsent : PersonalRecordedAct := {}
  legalRepresentativeCanConsent : Evidence := .unknown
  applicationByLimitedParent : Evidence := .unknown
  contraryToLimitedParentsWelfare : Evidence := .unknown
  courtReplacementEffective : Event := {}
  deriving Repr

def representativeConsent (c : CustodyConsent) (t : Tick) : Guard :=
  .all [c.priorConsent.event.byCutoff consentNeededId "Zustimmung zum Prüfzeitpunkt abgegeben" t,
    fact consentNeededId "Gerade dieser gesetzliche Vertreter darf zustimmen" c.legalRepresentativeCanConsent,
    fact personalConsentId "Der gesetzliche Vertreter stimmt persönlich zu" c.priorConsent.declaredPersonally,
    noConditionOrTerm c.priorConsent personalConsentId, acceptableRecord c.priorConsent.recordForm]

def courtMustReplaceConsent (c : CustodyConsent) (capacity : Capacity) : Guard :=
  .all [capacityIs consentNeededId "Elternteil ist beschränkt geschäftsfähig" capacity [.limited],
    fact courtConsentId "Beschränkt geschäftsfähiger Elternteil hat die Ersetzung beantragt" c.applicationByLimitedParent,
    absent courtConsentId "Sorgeerklärung widerspricht dem Wohl dieses Elternteils" c.contraryToLimitedParentsWelfare]

def replacedConsent (c : CustodyConsent) (capacity : Capacity) (t : Tick) : Guard :=
  .all [courtMustReplaceConsent c capacity,
    c.courtReplacementEffective.byCutoff courtConsentId "Gerichtlich ersetzte Zustimmung ist wirksam" t]

structure CustodyDeclaration where
  act : PersonalRecordedAct := {}
  legalParentForThisChild : Evidence := .unknown
  wantsJointCare : Evidence := .unknown
  capacity : Capacity := .unknown
  priorDecision : PriorCourtOrder := {}
  requiredConsent : CustodyConsent := {}
  deriving Repr

def declarationRequirements (f : CustodyDeclaration) (t : Tick) : Guard :=
  let mode := fact personalDeclarationId "Der Elternteil gibt die Sorgeerklärung selbst ab" f.act.declaredPersonally
  let consent := .any [capacityIs consentNeededId "Der Elternteil ist unbeschränkt geschäftsfähig" f.capacity [.capable],
    .all [capacityIs consentNeededId "Der Elternteil ist beschränkt geschäftsfähig" f.capacity [.limited],
      .any [representativeConsent f.requiredConsent t, replacedConsent f.requiredConsent f.capacity t]]]
  .all [mode, noConditionOrTerm f.act unqualifiedId, acceptableRecord f.act.recordForm,
    .deny (courtDecisionBar f.priorDecision f.act), consent]

def declarationMade (f : CustodyDeclaration) (t : Tick) : Guard :=
  .all [f.act.event.byCutoff declarationsId "Sorgeerklärung abgegeben" t,
    fact declarationsId "Erklärung stammt von dem rechtlichen Elternteil dieses Kindes" f.legalParentForThisChild,
    fact declarationsId "Elternteil erklärt Übernahme der gemeinsamen Sorge" f.wantsJointCare]

def declarationCompliant (f : CustodyDeclaration) (t : Tick) : Guard :=
  .all [declarationMade f t, declarationRequirements f t]

def formalCustodyDeclarationDefect (f : CustodyDeclaration) (t : Tick) : Guard :=
  .all [declarationMade f t, .deny (declarationRequirements f t)]

def formalConsentDefect (c : CustodyConsent) (t : Tick) : Guard :=
  .all [c.priorConsent.event.byCutoff invalidityId "Zustimmungserklärung tatsächlich abgegeben" t,
    .deny (representativeConsent c t)]

def madePrenatally (a : PersonalRecordedAct) (birth : Event) (source : String) (t : Tick) : Guard :=
  let wasBefore := match a.event.time, birth.occurred, birth.time with
    | some d, .yes, some b => .check "Erklärungszeitpunkt liegt vor der Geburt" (d < b)
    | _, .no, _ => fact source "Geburt ist zum Beurteilungszeitpunkt noch nicht erfolgt" .yes
    | _, .disputed, _ => fact source "Zeitliche Einordnung zur Geburt" .disputed
    | _, _, _ => fact source "Zeitliche Einordnung zur Geburt" .unknown
  .all [a.event.byCutoff source "Erklärung bereits abgegeben" t, wasBefore]

structure NotificationFacts where
  coveredRecordedAct : Evidence := .unknown
  notifiedEffective : Event := {}
  correctYouthOffice : Evidence := .unknown
  includesBirthDate : Evidence := .unknown
  includesBirthPlace : Evidence := .unknown
  includesRecordedBirthName : Evidence := .unknown
  prompt : Evidence := .unknown
  deriving Repr

def youthOfficeNoticeDuty (f : NotificationFacts) : Guard :=
  fact noticeId "Beurkundende Stelle hat eine Sorgeerklärung oder Zustimmung erfasst" f.coveredRecordedAct

def youthOfficeNoticeComplied (f : NotificationFacts) (t : Tick) : Guard :=
  .all [youthOfficeNoticeDuty f, f.notifiedEffective.byCutoff noticeId "Mitteilung ist abgegeben" t,
    fact noticeId "Zuständiges Jugendamt nach § 87c Absatz 6 Satz 2 SGB VIII ist Empfänger" f.correctYouthOffice,
    fact noticeId "Geburtsdatum enthalten" f.includesBirthDate, fact noticeId "Geburtsort enthalten" f.includesBirthPlace,
    fact noticeId "Bei Beurkundung der Geburt geführter Name enthalten" f.includesRecordedBirthName,
    fact noticeId "Mitteilung erfolgte im Hinblick auf § 58 SGB VIII unverzüglich" f.prompt]

structure TransferFacts where
  parentsUnmarriedAtBirth : Evidence := .unknown
  childIsMinor : Evidence := .unknown
  oneParentApplied : Evidence := .unknown
  otherParentPresentedPossibleReasons : Evidence := .unknown
  possibleReasonsOtherwiseApparent : Evidence := .unknown
  transferContraryToChildWelfare : Evidence := .unknown
  deriving Repr

def jointTransferContext (f : TransferFacts) : Guard :=
  .all [fact courtTransferId "Eltern waren bei Geburt nicht miteinander verheiratet" f.parentsUnmarriedAtBirth,
    fact courtTransferId "Betroffen ist der bezeichnete Sorgerechtsbereich für ein minderjähriges Kind" f.childIsMinor,
    fact courtTransferId "Einer der Elternteile hat den Antrag gestellt" f.oneParentApplied]

def transferPresumptionConditions (f : TransferFacts) : Guard :=
  .all [jointTransferContext f,
    absent transferPresumptionId "Der andere Elternteil hat mögliche entgegenstehende Gründe vorgetragen"
      f.otherParentPresentedPossibleReasons,
    absent transferPresumptionId "Mögliche entgegenstehende Gründe sind sonst ersichtlich"
      f.possibleReasonsOtherwiseApparent]

def transferWelfarePresumption (f : TransferFacts) : Guard :=
  let notRebutted := match f.transferContraryToChildWelfare with
    | .unknown | .no => .top
    | .yes => .bottom
    | .disputed => fact transferPresumptionId "Entgegenstehende Einzelfallfeststellungen sind widersprüchlich" .disputed
  .all [transferPresumptionConditions f, notRebutted]

def jointTransferRequired (f : TransferFacts) : Guard :=
  .all [jointTransferContext f,
    .any [absent courtTransferId "Die gemeinsame Übertragung widerspricht dem Kindeswohl" f.transferContraryToChildWelfare,
      transferWelfarePresumption f]]

structure InitialCustodyFacts where
  born : Event := {}
  childIsMinor : Evidence := .unknown
  parentsBothEstablished : Evidence := .unknown
  motherEstablished : Evidence := .unknown
  parentsUnmarriedAtBirth : Evidence := .unknown
  parentalDeclarationsReferToSameChild : Evidence := .unknown
  firstDeclaration : CustodyDeclaration := {}
  secondDeclaration : CustodyDeclaration := {}
  parentsMarriedOneAnother : Event := {}
  courtJointAllocation : Event := {}
  courtAllocationIncludesMatter : Evidence := .unknown
  laterContraryCustodyOrder : Evidence := .unknown
  deriving Repr

def unmarriedCareContext (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [f.born.byCutoff jointCareId "Kind ist bereits geboren" t,
    fact jointCareId "Kind ist im Beurteilungszeitpunkt minderjährig" f.childIsMinor,
    fact jointCareId "Eltern waren bei Geburt nicht miteinander verheiratet" f.parentsUnmarriedAtBirth,
    absent jointCareId "Spätere aktuell entgegenstehende Sorgezuordnung festgestellt" f.laterContraryCustodyOrder]

def jointDeclarations (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [fact declarationsId "Beide Erklärungen stammen von den beiden Eltern desselben Kindes"
      f.parentalDeclarationsReferToSameChild, declarationCompliant f.firstDeclaration t,
    declarationCompliant f.secondDeclaration t]

def marriageGround (f : InitialCustodyFacts) (t : Tick) : Guard :=
  f.parentsMarriedOneAnother.byCutoff marriageId "Genau diese Eltern haben einander geheiratet" t

def courtAllocationGround (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [f.courtJointAllocation.byCutoff courtAllocationId "Gerichtliche Übertragung auf beide Eltern ist wirksam" t,
    fact courtAllocationId "Gerichtliche Übertragung umfasst diesen Sorgerechtsbereich" f.courtAllocationIncludesMatter]

def jointCareBasis (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .any [jointDeclarations f t, marriageGround f t, courtAllocationGround f t]

def jointCareWithLegallyEstablishedParents (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [fact jointCareId "Beide Personen sind rechtlich Eltern desselben Kindes" f.parentsBothEstablished,
    jointCareBasis f t]

def initialJointCustody (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [unmarriedCareContext f t, jointCareWithLegallyEstablishedParents f t]

def defaultMaternalCustody (f : InitialCustodyFacts) (t : Tick) : Guard :=
  .all [unmarriedCareContext f t, fact motherOnlyId "Die Mutter ist rechtlich festgestellt" f.motherEstablished,
    .deny (jointCareWithLegallyEstablishedParents f t)]

inductive MatterKind where
  | individual | definedKind | generalTransfer | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DecisionFacts where
  jointCustodyInMatter : Evidence := .unknown
  matterKind : MatterKind := .unknown
  substantialImportanceToChild : Evidence := .unknown
  parentsUnableToAgree : Evidence := .unknown
  legallyEffectiveApplicationByParent : Evidence := .unknown
  decisionAssignedToCandidate : Event := {}
  decisionCoversMatter : Evidence := .unknown
  attachedLimit : Evidence := .unknown
  attachedObligation : Evidence := .unknown
  actionWithinLimits : Evidence := .unknown
  deriving Repr

def courtMayAssignDecision (f : DecisionFacts) : Guard :=
  .all [fact courtDecisionId "Eltern sind für die bestimmte Angelegenheit gemeinsam sorgeberechtigt" f.jointCustodyInMatter,
    fact courtDecisionId "Einzelfrage oder abgegrenzte Art von Angelegenheiten" (match f.matterKind with
      | .individual | .definedKind => .yes | .generalTransfer => .no | .unknown => .unknown | .disputed => .disputed),
    fact courtDecisionId "Regelung ist für das Kind von erheblicher Bedeutung" f.substantialImportanceToChild,
    fact courtDecisionId "Eltern können sich in dieser Frage nicht einigen" f.parentsUnableToAgree,
    fact courtDecisionId "Ein Elternteil hat einen wirksamen Antrag gestellt" f.legallyEffectiveApplicationByParent]

def assignedDecision (f : DecisionFacts) (t : Tick) : Guard :=
  .all [f.decisionAssignedToCandidate.byCutoff courtDecisionId "Wirksame Entscheidung nach § 1628 überträgt Entscheidung diesem Elternteil" t,
    fact courtDecisionId "Übertragung betrifft die konkrete Angelegenheit" f.decisionCoversMatter,
    .any [absent courtConditionsId "Entscheidung enthält eine Beschränkung" f.attachedLimit,
      fact courtConditionsId "Diese Handlung hält die Beschränkungen ein" f.actionWithinLimits]]

def attachedObligation (f : DecisionFacts) (t : Tick) : Guard :=
  .all [f.decisionAssignedToCandidate.byCutoff courtDecisionId "Gerichtliche Übertragungsentscheidung wirksam" t,
    fact courtConditionsId "Diese Übertragung enthält eine Auflage" f.attachedObligation]

def attachedLimit (f : DecisionFacts) (t : Tick) : Guard :=
  .all [f.decisionAssignedToCandidate.byCutoff courtDecisionId "Gerichtliche Übertragungsentscheidung wirksam" t,
    fact courtConditionsId "Diese Übertragung enthält eine Beschränkung" f.attachedLimit]

inductive Proceeding where
  | determinationOfPaternity | geneticClarification1598aTwo | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def proceedingIs (actual expected : Proceeding) (source label : String) : Guard :=
  fact source label (match actual with
    | .unknown => .unknown | .disputed => .disputed | _ => if actual == expected then .yes else .no)

structure RepresentationFacts where
  childIsMinor : Evidence := .unknown
  candidateIsLegalParent : Evidence := .unknown
  candidateSharesCustodyForMatter : Evidence := .unknown
  candidateExercisesCustodyAlone : Evidence := .unknown
  bothParentsActForChild : Evidence := .unknown
  declarationAddressedToChild : Evidence := .unknown
  directedToCandidateParent : Evidence := .unknown
  decision : DecisionFacts := {}
  withinEmergencyParentScope : Evidence := .unknown
  imminentDanger : Evidence := .unknown
  legalActNeededForChildWelfare : Evidence := .unknown
  emergencyActByCandidate : Event := {}
  otherParentPromptlyInformed : Evidence := .unknown
  candidateExcludedLike1824 : Evidence := .unknown
  otherParentExcludedLike1824 : Evidence := .unknown
  proceeding : Proceeding := .unknown
  courtWithdrawalWouldMeet1789 : Evidence := .unknown
  withdrawalForCandidate : Event := {}
  withdrawalForOtherParent : Event := {}
  deriving Repr

def parentRepresentContext (f : RepresentationFacts) : Guard :=
  .all [fact parentalRepresentationId "Das Kind ist minderjährig" f.childIsMinor,
    fact parentalRepresentationId "Kandidat ist rechtlicher Elternteil dieses Kindes" f.candidateIsLegalParent]

def jointCustodyRepresentationBase (f : RepresentationFacts) : Guard :=
  .all [parentRepresentContext f, fact jointRepresentationId "Beide Eltern haben in diesem Bereich gemeinsam Sorge"
      f.candidateSharesCustodyForMatter]

def soleCustodyBasis (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [parentRepresentContext f, .any [fact soleRepresentationId "Dieser Elternteil übt die Sorge in der Angelegenheit allein aus"
      f.candidateExercisesCustodyAlone, assignedDecision f.decision t]]

def section1824Exclusion (f : RepresentationFacts) : Guard :=
  .all [parentRepresentContext f, fact exclusionId "Dieser Elternteil fällt für die konkret betrachtete Vertretung unter den Ausschluss nach § 1824"
      f.candidateExcludedLike1824]

def paternityDetermination (f : RepresentationFacts) : Guard :=
  proceedingIs f.proceeding .determinationOfPaternity paternityExceptionId "Verfahren zur Feststellung der Vaterschaft"

def courtMayWithdrawRepresentation (f : RepresentationFacts) : Guard :=
  .all [parentRepresentContext f,
    fact withdrawalId "Entsprechende gerichtliche Voraussetzungen nach § 1789 Absatz 2 Satz 3 und 4 sind festgestellt"
      f.courtWithdrawalWouldMeet1789,
    .deny (paternityDetermination f)]

def effectiveWithdrawal (f : RepresentationFacts) (decision : Event) (t : Tick) : Guard :=
  .all [decision.byCutoff withdrawalId "Gerichtliche Entziehungsanordnung betrifft genau diesen Vertretungsbereich" t,
    .deny (paternityDetermination f)]

def clarificationRepresentationBar (f : RepresentationFacts) : Guard :=
  .all [parentRepresentContext f,
    proceedingIs f.proceeding .geneticClarification1598aTwo clarificationBarId "Gerichtliches Verfahren nach § 1598a Absatz 2"]

def mayUseCandidateRepresentation (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [parentRepresentContext f, .deny (section1824Exclusion f),
    .deny (effectiveWithdrawal f f.withdrawalForCandidate t), .deny (clarificationRepresentationBar f)]

def activeJointRepresentation (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [jointCustodyRepresentationBase f, fact jointRepresentationId "Beide Eltern handeln für das Kind" f.bothParentsActForChild,
    mayUseCandidateRepresentation f t,
    absent exclusionId "Auch der andere Elternteil ist nach § 1824 ausgeschlossen" f.otherParentExcludedLike1824,
    .deny (effectiveWithdrawal f f.withdrawalForOtherParent t)]

def activeSoleRepresentation (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [soleCustodyBasis f t, mayUseCandidateRepresentation f t]

def oneParentSufficesForReceipt (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [.any [jointCustodyRepresentationBase f, soleCustodyBasis f t], mayUseCandidateRepresentation f t,
    fact oneRecipientId "Willenserklärung ist gegenüber dem Kind abzugeben" f.declarationAddressedToChild,
    fact oneRecipientId "Erklärung ist gegenüber gerade diesem Elternteil abgegeben" f.directedToCandidateParent]

def emergencyRepresentation (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [mayUseCandidateRepresentation f t,
    fact emergencyId "Elternteil fällt im konkreten Sorgezusammenhang in den Notvertretungsbereich"
      f.withinEmergencyParentScope,
    fact emergencyId "Gefahr im Verzug ist rechtlich festgestellt" f.imminentDanger,
    fact emergencyId "Gerade diese Rechtshandlung ist zum Wohl des Kindes notwendig" f.legalActNeededForChildWelfare]

def emergencyInformationDuty (f : RepresentationFacts) (t : Tick) : Guard :=
  .all [emergencyRepresentation f t,
    f.emergencyActByCandidate.byCutoff emergencyNoticeId "Elternteil hat die Notvertretungshandlung vorgenommen" t]

def activeRepresentation (f : RepresentationFacts) (t : Tick) : Guard :=
  .any [activeJointRepresentation f t, activeSoleRepresentation f t, emergencyRepresentation f t]

def powerForResidenceAct (f : RepresentationFacts) (t : Tick) : Guard := activeRepresentation f t

inductive Relationship where
  | marriage | civilPartnership | neither | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive MatrimonialCase where
  | matrimonial | dissolutionOfPartnership | statusOfPartnership | other | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SupportFacts where
  legallyEstablishedParentsOfChild : Evidence := .unknown
  childSupportClaimAgainstOtherParent : Evidence := .unknown
  custodyShared : Evidence := .unknown
  childInClaimingParentsCare : Evidence := .unknown
  relationshipAtClaim : Relationship := .unknown
  livedApartAtClaim : Evidence := .unknown
  caseAtClaim : MatrimonialCase := .unknown
  actualClaimInOwnName : Evidence := .unknown
  judicialDecisionObtainedByParent : Event := {}
  judicialSettlementBetweenParents : Event := {}
  deriving Repr

private def supportContext (f : SupportFacts) : Guard :=
  .all [fact supportInCareId "Beide Beteiligte sind rechtliche Eltern dieses Kindes" f.legallyEstablishedParentsOfChild,
    fact supportInCareId "Geltend gemacht wird ein Unterhaltsanspruch des Kindes gerade gegen den anderen Elternteil"
      f.childSupportClaimAgainstOtherParent]

def childSupportBasicPower (f : SupportFacts) : Guard :=
  .all [supportContext f, fact supportInCareId "Die Eltern sind gemeinsam sorgeberechtigt" f.custodyShared,
    fact supportInCareId "Kind befindet sich in Obhut des geltend machenden Elternteils" f.childInClaimingParentsCare]

def relationshipForOwnName (f : SupportFacts) : Guard :=
  fact ownNameId "Zwischen den Eltern besteht Ehe oder Lebenspartnerschaft" (match f.relationshipAtClaim with
    | .marriage | .civilPartnership => .yes | .neither => .no | .unknown => .unknown | .disputed => .disputed)

def pendingQualifiedCase (f : SupportFacts) : Guard :=
  fact pendingId "Ehesache oder Lebenspartnerschaftssache nach § 269 Absatz 1 Nummer 1 oder 2 FamFG zwischen den Eltern anhängig"
    (match f.caseAtClaim with
      | .matrimonial | .dissolutionOfPartnership | .statusOfPartnership => .yes
      | .other | .none => .no | .unknown => .unknown | .disputed => .disputed)

def ownNameRequired (f : SupportFacts) : Guard :=
  .all [supportContext f, relationshipForOwnName f,
    .any [fact separationId "Eltern leben zum maßgeblichen Zeitpunkt getrennt" f.livedApartAtClaim, pendingQualifiedCase f]]

def childSupportInChildsName (f : SupportFacts) : Guard :=
  .all [childSupportBasicPower f, .deny (ownNameRequired f)]

def decisionBindsChild (f : SupportFacts) (t : Tick) : Guard :=
  .all [ownNameRequired f, fact bindsChildId "Der Elternteil machte die Ansprüche im eigenen Namen geltend" f.actualClaimInOwnName,
    f.judicialDecisionObtainedByParent.byCutoff bindsChildId "Elternteil hat eine wirksame gerichtliche Entscheidung erwirkt" t]

def settlementBindsChild (f : SupportFacts) (t : Tick) : Guard :=
  .all [ownNameRequired f,
    f.judicialSettlementBetweenParents.byCutoff bindsChildId "Eltern haben über genau diesen Kindesunterhalt einen gerichtlichen Vergleich geschlossen" t]

inductive AuthorizedActor where
  | parent | otherRepresentative | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ActGround where
  | transaction | otherAct | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ConsentGround where
  | section107 | section108 | section111 | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive OriginOfLiability where
  | representation (actor : AuthorizedActor) (kind : ActGround)
  | acquisitionOnDeath | minorActWithConsent (ground : ConsentGround) | transactionWithCourtApproval
  | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure LiabilityFacts where
  debtActuallyExistsForChild : Evidence := .unknown
  origin : OriginOfLiability := .unknown
  aroseDuringMinority : Evidence := .unknown
  representativeActWithinAuthority : Evidence := .unknown
  parentalConsentLegallySufficient : Evidence := .unknown
  parentObtainedCourtApprovalForAct : Evidence := .unknown
  independentTradeDebt : Evidence := .unknown
  section112AuthorizationCoversTradeAct : Evidence := .unknown
  transactionOnlyServedPersonalNeeds : Evidence := .unknown
  majorityBegan : Event := {}
  liabilityLimitInvoked : Event := {}
  majorityAssetsDetermined : Evidence := .unknown
  deriving Repr

def originEvidence (actual : OriginOfLiability) (test : OriginOfLiability → Bool) : Evidence :=
  match actual with
  | .unknown => .unknown | .disputed => .disputed
  | .representation .unknown _ | .representation _ .unknown | .minorActWithConsent .unknown => .unknown
  | .representation .disputed _ | .representation _ .disputed | .minorActWithConsent .disputed => .disputed
  | _ => if test actual then .yes else .no

def representedDebt (f : LiabilityFacts) : Guard :=
  let covered := originEvidence f.origin (fun origin => match origin with
    | .representation .parent _ | .representation .otherRepresentative _ => true | _ => false)
  .all [fact representationDebtId "Elternteil oder sonstiger Vertretungsberechtigter begründete die Verbindlichkeit durch Rechtsgeschäft oder sonstige Handlung"
      covered,
    fact representationDebtId "Diese Handlung wirkt im konkreten Umfang der Vertretungsmacht für das Kind"
      f.representativeActWithinAuthority]

def successionDebt (f : LiabilityFacts) : Guard :=
  fact successionDebtId "Verbindlichkeit beruht auf dem Erwerb von Todes wegen" (originEvidence f.origin (· == .acquisitionOnDeath))

def parentalConsentDebt (f : LiabilityFacts) : Guard :=
  let covered := originEvidence f.origin (fun origin => match origin with
    | .minorActWithConsent .section107 | .minorActWithConsent .section108 | .minorActWithConsent .section111 => true
    | _ => false)
  .all [fact consentDebtId "Zugrunde liegt ein eigenes Rechtsgeschäft des Minderjährigen nach §§ 107, 108 oder 111" covered,
    fact consentDebtId "Die förmlichen und zeitlichen Voraussetzungen der einschlägigen elterlichen Zustimmung sind erfüllt"
      f.parentalConsentLegallySufficient]

def courtApprovedDebt (f : LiabilityFacts) : Guard :=
  .all [fact approvedDebtId "Verbindlichkeit beruht auf genau dem Rechtsgeschäft, für das gerichtliche Genehmigung in Betracht kommt"
      (originEvidence f.origin (· == .transactionWithCourtApproval)),
    fact approvedDebtId "Gerade die Eltern erhielten hierfür die familiengerichtliche Genehmigung"
      f.parentObtainedCourtApprovalForAct]

def coveredDebtOrigin (f : LiabilityFacts) : Guard :=
  .all [fact liabilityCapId "Wirksam begründete Verbindlichkeit des Kindes ist festgestellt" f.debtActuallyExistsForChild,
    fact liabilityCapId "Maßgeblicher Erwerb oder Handlung fällt in die Minderjährigkeit" f.aroseDuringMinority,
    .any [representedDebt f, successionDebt f, parentalConsentDebt f, courtApprovedDebt f]]

def businessDebtException (f : LiabilityFacts) : Guard :=
  .all [fact businessExceptionId "Verbindlichkeit stammt aus dem eigenen selbständigen Betrieb" f.independentTradeDebt,
    fact businessExceptionId "Wirksame Ermächtigung nach § 112 umfasst den betrieblichen Vorgang"
      f.section112AuthorizationCoversTradeAct]

def personalNeedsException (f : LiabilityFacts) : Guard :=
  let basedOnTransaction := originEvidence f.origin (fun origin => match origin with
    | .representation _ .transaction | .minorActWithConsent _ | .transactionWithCourtApproval => true
    | _ => false)
  .all [fact personalNeedsId "Verbindlichkeit stammt aus einem Rechtsgeschäft" basedOnTransaction,
    fact personalNeedsId "Dieses Geschäft diente allein der Befriedigung persönlicher Bedürfnisse"
      f.transactionOnlyServedPersonalNeeds]

def limitedLiability (f : LiabilityFacts) (t : Tick) : Guard :=
  .all [coveredDebtOrigin f,
    f.majorityBegan.byCutoff liabilityCapId "Volljährigkeit bereits eingetreten" t,
    .deny (.any [businessDebtException f, personalNeedsException f])]

def correspondingEstateLaw (f : LiabilityFacts) (t : Tick) : Guard :=
  .all [limitedLiability f t,
    f.liabilityLimitInvoked.byCutoff correspondingId "Volljährig Gewordener beruft sich auf Haftungsbeschränkung" t]

inductive CollateralRight where
  | coDebtor | alsoLiable | security | priorityNotice | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

def unaffectedCreditorRight (right : CollateralRight) (underlyingRightEstablished : Evidence) : Guard :=
  .all [fact creditorRightsId "Das bezeichnete Recht für dieselbe Forderung besteht unabhängig" underlyingRightEstablished,
    fact creditorRightsId "Anspruch gegen Mitschuldner oder Mithaftenden, Sicherheitsrecht oder sichernde Vormerkung" (match right with
      | .coDebtor | .alsoLiable | .security | .priorityNotice => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed)]

inductive Membership where
  | coHeir | partner | commercialOwner | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure LateDisengagementFacts where
  roleAtMajority : Membership := .unknown
  majorityBegan : Event := {}
  legallyVerifiedLastTime : Event := {}
  requestedEstateDivision : Event := {}
  notifiedPartnershipTermination : Event := {}
  discontinuedCommercialBusiness : Event := {}
  debtArisesFromSameRelation : Evidence := .unknown
  debtAccruedBeforeMajorityEstablished : Evidence := .unknown
  assetIsPresentNow : Evidence := .unknown
  assetFirstAcquiredAfterMajorityEstablished : Evidence := .unknown
  deriving Repr

private def relevantDisengagement (f : LateDisengagementFacts) : Event :=
  match f.roleAtMajority with
  | .coHeir => f.requestedEstateDivision
  | .partner => f.notifiedPartnershipTermination
  | .commercialOwner => f.discontinuedCommercialBusiness
  | _ => {}

def missedThreeMonthPeriod (f : LateDisengagementFacts) (t : Tick) : Guard :=
  let role := fact debtPresumptionId "Bei Volljährigkeit Mitglied der Erbengemeinschaft oder Gesellschaft oder Inhaber des Handelsgeschäfts"
    (match f.roleAtMajority with
      | .coHeir | .partner | .commercialOwner => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)
  let chronology := match f.majorityBegan.time, f.legallyVerifiedLastTime.time with
    | some start, some last => if start < last then .check "Rechtlich ermittelter Dreimonatszeitraum ist abgelaufen" (last < t)
        else fact debtPresumptionId "Fristende liegt nicht nach dem Eintritt der Volljährigkeit" .disputed
    | _, _ => fact debtPresumptionId "Volljährigkeit und Ende der Dreimonatsfrist zeitlich festgestellt" .unknown
  let action := relevantDisengagement f
  let noTimelyAction := match f.majorityBegan.time, action.time with
    | some start, some act => if act < start then fact debtPresumptionId "Austrittshandlung liegt vor dem als fortbestehend erfassten Verhältnis" .disputed
        else match f.legallyVerifiedLastTime.time with
        | some last => .deny (action.byCutoff debtPresumptionId "Einschlägige Handlung bis Fristende vorgenommen" last)
        | none => fact debtPresumptionId "Maßgebliches Fristende" .unknown
    | _, none => .deny (fact debtPresumptionId "Einschlägige Handlung im Fristzeitraum erfolgt oder noch ungeklärt" action.occurred)
    | _, _ => fact debtPresumptionId "Zeitliche Einordnung der Austrittshandlung" .unknown
  .all [role, f.majorityBegan.byCutoff debtPresumptionId "Volljährigkeit eingetreten" t,
    f.legallyVerifiedLastTime.byCutoff debtPresumptionId "Maßgebliches Ende der Dreimonatsfrist festgestellt" t,
    chronology, noTimelyAction]

def debtAfterMajorityPresumed (f : LateDisengagementFacts) (t : Tick) : Guard :=
  .all [missedThreeMonthPeriod f t,
    fact debtPresumptionId "Verbindlichkeit rührt gerade aus diesem Verhältnis" f.debtArisesFromSameRelation,
    absent debtPresumptionId "Entstehung schon in Minderjährigkeit ist nachgewiesen"
      f.debtAccruedBeforeMajorityEstablished]

inductive TradeAssetInterpretation where
  | wholeFirstSentence | membershipOnly
  deriving BEq, DecidableEq, Repr

def assetsAtMajorityPresumed (f : LateDisengagementFacts) (t : Tick)
    (interpretation : TradeAssetInterpretation := .wholeFirstSentence) : Guard :=
  let tradeScope : Guard := if f.roleAtMajority == .commercialOwner then
    .assumed "Verweis auf Satz 1 erfasst auch die entsprechende Anwendung für ein Handelsgeschäft"
      (interpretation == .wholeFirstSentence) [assetsPresumptionId, tradePresumptionId]
    else .top
  .all [missedThreeMonthPeriod f t, fact assetsPresumptionId "Das betrachtete Vermögensstück ist gegenwärtig vorhanden"
      f.assetIsPresentNow,
    absent assetsPresumptionId "Erster Erwerb nach Volljährigkeit ist nachgewiesen"
      f.assetFirstAcquiredAfterMajorityEstablished, tradeScope]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String := { id, sources, subject, outcome, guard }

def careBranches (s : String) (f : CareFacts) : List (Branch String) :=
  [branch s "care-right" [parentDutyId] "Elternteil hat das Recht zur Sorge in dieser Beziehung" (careRelationship f),
    branch s "care-duty" [parentDutyId] "Elternteil ist in dieser Beziehung zur Sorge verpflichtet" (careRelationship f),
    branch s "personal-care" [personalCareId, parentDutyId] "Personensorge gehört zur elterlichen Sorge"
      (responsibilities f .personal),
    branch s "property-care" [propertyCareId, parentDutyId] "Vermögenssorge gehört zur elterlichen Sorge"
      (responsibilities f .property),
    branch s "development" [developmentId] "Bei Pflege und Erziehung sind wachsende Fähigkeit und Bedürfnis zur Selbständigkeit zu berücksichtigen"
      (developmentDuty f),
    branch s "discussion" [discussionId] "Die Eltern haben die Frage mit dem Kind zu besprechen und Einvernehmen anzustreben"
      (discussionDuty f),
    branch s "regular-contact" [parentContactId] "Umgang mit beiden Elternteilen gehört hier nach der Regelannahme zum Kindeswohl"
      (regularParentContact f),
    branch s "other-contact" [otherContactId] "Umgang mit der bezeichneten weiteren Person gehört nach der Regelannahme zum Kindeswohl"
      (otherContactSupportsWelfare f),
    branch s "care-exercise" [careExerciseId] "Eltern haben die Sorge eigenverantwortlich und zum Wohl des Kindes auszuüben"
      (careRelationship f),
    branch s "mutual-consensus" [careExerciseId] "Gemeinsame Sorge ist im gegenseitigen Einvernehmen auszuüben"
      (jointExercise f),
    branch s "seek-agreement" [seekAgreementId] "Uneinige Eltern haben eine Einigung zu versuchen" (dutyToSeekAgreement f)]

def declarationBranches (s : String) (f : CustodyDeclaration) (birth : Event) (n : NotificationFacts) (t : Tick) : List (Branch String) :=
  let c := f.requiredConsent
  let made := declarationMade f t
  [branch s "custody-declaration" [unqualifiedId, personalDeclarationId, publicDeedId, invalidityId]
      "Die abgegebene Sorgeerklärung erfüllt im geprüften Ausschnitt die gesetzlichen Anforderungen"
      (declarationCompliant f t),
    branch s "custody-declaration-defect" [unqualifiedId, priorCourtId, personalDeclarationId, consentNeededId,
      personalConsentId, courtConsentId, publicDeedId, invalidityId]
      "Die abgegebene Sorgeerklärung weist zum Prüfzeitpunkt einen gesetzlichen Wirksamkeitsmangel auf"
      (formalCustodyDeclarationDefect f t),
    branch s "prenatal-declaration" [beforeBirthId] "Sorgeerklärung war bereits vor Geburt abgebbar"
      (.all [made, madePrenatally f.act birth beforeBirthId t]),
    branch s "prior-court-bar" [priorCourtId] "Die frühere gerichtliche Entscheidung sperrt diese Erklärung in ihrem konkreten Bereich"
      (.all [made, courtDecisionBar f.priorDecision f.act]),
    branch s "needs-consent" [consentNeededId] "Die Erklärung des beschränkt geschäftsfähigen Elternteils bedarf Vertreterzustimmung"
      (.all [made, capacityIs consentNeededId "Beschränkte Geschäftsfähigkeit festgestellt" f.capacity [.limited]]),
    branch s "representative-consent" [consentNeededId, personalConsentId, publicDeedId]
      "Der gesetzliche Vertreter hat wirksam persönlich zugestimmt" (representativeConsent c t),
    branch s "prenatal-consent" [personalConsentId, beforeBirthId] "Die Zustimmung war bereits vor Geburt abgebbar"
      (.all [representativeConsent c t, madePrenatally c.priorConsent birth personalConsentId t]),
    branch s "defective-consent" [personalConsentId, publicDeedId, invalidityId]
      "Die tatsächlich abgegebene Zustimmung weist einen gesetzlichen Mangel auf" (formalConsentDefect c t),
    branch s "court-consent-duty" [courtConsentId] "Das Familiengericht hat die Zustimmung zu ersetzen"
      (courtMustReplaceConsent c f.capacity),
    branch s "court-consent-effective" [courtConsentId] "Gerichtliche Ersetzung der Zustimmung ist wirksam"
      (replacedConsent c f.capacity t),
    branch s "notify-youth-office" [noticeId]
      "Die beurkundende Stelle muss das zuständige Jugendamt unverzüglich mit den drei gesetzlichen Angaben informieren"
      (youthOfficeNoticeDuty n),
    branch s "youth-office-notice-complied" [noticeId] "Mitteilungspflicht gegenüber dem zuständigen Jugendamt wurde erfüllt"
      (youthOfficeNoticeComplied n t)]

def initialCustodyBranches (s : String) (f : InitialCustodyFacts) (t : Tick) : List (Branch String) :=
  let ctx := .all [unmarriedCareContext f t, fact jointCareId "Beide Eltern des Kindes sind rechtlich festgestellt" f.parentsBothEstablished]
  [branch s "joint-custody" [jointCareId, declarationsId, marriageId, courtAllocationId]
      "Beide bei Geburt unverheirateten Eltern haben für diesen Bereich gemeinsame Sorge" (initialJointCustody f t),
    branch s "joint-by-declaration" [declarationsId] "Beide Eltern haben wirksame Sorgeerklärungen für dieses Kind abgegeben"
      (.all [ctx, jointDeclarations f t]),
    branch s "joint-by-marriage" [marriageId] "Spätere Eheschließung dieses Elternpaars trägt die gemeinsame Sorge"
      (.all [ctx, marriageGround f t]),
    branch s "joint-by-court" [courtAllocationId] "Wirksame familiengerichtliche Übertragung trägt für diesen Bereich gemeinsame Sorge"
      (.all [ctx, courtAllocationGround f t]),
    branch s "maternal-default" [motherOnlyId] "Im bezeichneten Sorgerechtsbereich ist die Mutter allein sorgeberechtigt"
      (defaultMaternalCustody f t)]

def transferBranches (s : String) (f : TransferFacts) : List (Branch String) :=
  [branch s "joint-transfer-duty" [courtTransferId, transferPresumptionId]
      "Das Familiengericht hat für den beantragten Bereich die gemeinsame Sorge zu übertragen" (jointTransferRequired f),
    branch s "welfare-presumption" [transferPresumptionId] "Bei fehlenden entgegenstehenden Gründen trägt die widerlegliche Kindeswohlvermutung"
      (transferWelfarePresumption f)]

def decisionBranches (s : String) (f : DecisionFacts) (t : Tick) : List (Branch String) :=
  [branch s "court-may-assign" [courtDecisionId] "Das Familiengericht kann die Entscheidung in dieser Angelegenheit einem Elternteil übertragen"
      (courtMayAssignDecision f),
    branch s "court-may-limit-or-require" [courtConditionsId] "Das Gericht kann die Übertragung beschränken oder mit einer Auflage verbinden"
      (courtMayAssignDecision f),
    branch s "court-assignment-effective" [courtDecisionId, courtConditionsId]
      "Wirksame Übertragung umfasst die konkret betrachtete Entscheidung" (assignedDecision f t),
    branch s "court-assignment-limited" [courtConditionsId] "Die gerichtliche Übertragung enthält eine Beschränkung" (attachedLimit f t),
    branch s "court-assignment-obligation" [courtConditionsId] "Zur gerichtlichen Übertragung gehört die festgestellte Auflage"
      (attachedObligation f t)]

def representationBranches (s : String) (f : RepresentationFacts) (t : Tick) : List (Branch String) :=
  [branch s "parental-representation" [parentalRepresentationId]
      "Für die gesetzliche Vertretung in dieser Handlung ist eine elterliche Grundlage belegt" (activeRepresentation f t),
    branch s "joint-representation" [jointRepresentationId] "Die gemeinsam Sorgeberechtigten vertreten das Kind gemeinschaftlich"
      (activeJointRepresentation f t),
    branch s "one-receiving-parent" [oneRecipientId] "Für die Abgabe an das Kind genügt hier die Abgabe an den bezeichneten Elternteil"
      (oneParentSufficesForReceipt f t),
    branch s "sole-representation" [soleRepresentationId, courtDecisionId]
      "Der bezeichnete Elternteil kann das Kind in dieser Frage allein vertreten" (activeSoleRepresentation f t),
    branch s "emergency-representation" [emergencyId] "Dieser Elternteil ist zur erforderlichen Rechtshandlung in der Gefahrensituation befugt"
      (emergencyRepresentation f t),
    branch s "emergency-notice" [emergencyNoticeId] "Nach der Notvertretungshandlung ist der andere Elternteil unverzüglich zu informieren"
      (emergencyInformationDuty f t),
    branch s "emergency-notice-complied" [emergencyNoticeId] "Die gebotene unverzügliche Unterrichtung wurde tatsächlich vorgenommen"
      (.all [emergencyInformationDuty f t, fact emergencyNoticeId "Anderer Elternteil wurde unverzüglich informiert"
          f.otherParentPromptlyInformed]),
    branch s "excluded-1824" [exclusionId] "Dieser Elternteil ist in dieser Frage entsprechend § 1824 von der Vertretung ausgeschlossen"
      (section1824Exclusion f),
    branch s "court-may-withdraw" [withdrawalId, paternityExceptionId] "Das Familiengericht kann die konkrete elterliche Vertretung entziehen"
      (courtMayWithdrawRepresentation f),
    branch s "court-withdrawal-effective" [withdrawalId] "Wirksame gerichtliche Entziehung sperrt diese Vertretung"
      (.all [parentRepresentContext f, effectiveWithdrawal f f.withdrawalForCandidate t]),
    branch s "paternity-determination-exception" [paternityExceptionId]
      "Für die gerichtliche Feststellung der Vaterschaft gilt die Entziehung nach § 1629 Absatz 2 Satz 3 nicht"
      (.all [parentRepresentContext f, paternityDetermination f]),
    branch s "clarification-bar" [clarificationBarId] "Im gerichtlichen Verfahren nach § 1598a Absatz 2 ist elterliche Vertretung ausgeschlossen"
      (clarificationRepresentationBar f)]

def supportBranches (s : String) (f : SupportFacts) (t : Tick) : List (Branch String) :=
  [branch s "child-support-care" [supportInCareId] "Gemeinsame Sorge und Obhut tragen die Befugnis zur Geltendmachung gegen den anderen Elternteil"
      (childSupportBasicPower f),
    branch s "child-support-name" [supportInCareId, ownNameId] "Im geprüften Ausschnitt kann der Elternteil den Unterhaltsanspruch im Namen des Kindes geltend machen"
      (childSupportInChildsName f),
    branch s "own-name-required" [ownNameId, separationId, pendingId] "Ein Elternteil kann in dieser Lage nur im eigenen Namen geltend machen"
      (ownNameRequired f),
    branch s "own-name-by-separation" [separationId, ownNameId] "Getrenntleben begründet hier die Vorgabe zur Geltendmachung im eigenen Namen"
      (.all [ownNameRequired f, fact separationId "Eltern leben getrennt" f.livedApartAtClaim]),
    branch s "own-name-by-proceeding" [pendingId, ownNameId] "Die bezeichnete anhängige Sache begründet die Vorgabe zum eigenen Namen"
      (.all [ownNameRequired f, pendingQualifiedCase f]),
    branch s "judgment-binds-child" [bindsChildId] "Die erwirkte gerichtliche Entscheidung wirkt für und gegen das Kind"
      (decisionBindsChild f t),
    branch s "settlement-binds-child" [bindsChildId] "Der zwischen den Eltern geschlossene gerichtliche Vergleich wirkt für und gegen das Kind"
      (settlementBindsChild f t)]

def liabilityBranches (s : String) (f : LiabilityFacts) (t : Tick) : List (Branch String) :=
  [branch s "represented-minor-debt" [representationDebtId] "Die Verbindlichkeit beruht auf einer gedeckten Vertreterhandlung für das Kind"
      (.all [coveredDebtOrigin f, representedDebt f]),
    branch s "inheritance-minor-debt" [successionDebtId] "Während der Minderjährigkeit aus Erwerb von Todes wegen entstandene Verbindlichkeit"
      (.all [coveredDebtOrigin f, successionDebt f]),
    branch s "consented-minor-debt" [consentDebtId] "Minderjähriger nahm das bezeichnete Rechtsgeschäft mit wirksamer Zustimmung der Eltern vor"
      (.all [coveredDebtOrigin f, parentalConsentDebt f]),
    branch s "approved-minor-debt" [approvedDebtId] "Eltern hatten gerichtliche Genehmigung für dieses Rechtsgeschäft"
      (.all [coveredDebtOrigin f, courtApprovedDebt f]),
    branch s "limit-minor-liability" [liabilityCapId, businessExceptionId, personalNeedsId]
      "Haftung für diese Verbindlichkeit ist auf das bei Eintritt der Volljährigkeit vorhandene Vermögen begrenzt"
      (limitedLiability f t),
    branch s "limit-assets-known" [liabilityCapId] "Der Bestand des maßgeblichen Vermögens ist extern festgestellt"
      (.all [limitedLiability f t, fact liabilityCapId "Bestand am Stichtag ist festgestellt" f.majorityAssetsDetermined]),
    branch s "business-exception" [businessExceptionId] "Der von § 112 gedeckte selbständige Erwerbsbetrieb fällt unter die Haftungsausnahme"
      (.all [coveredDebtOrigin f, businessDebtException f]),
    branch s "needs-exception" [personalNeedsId] "Das Rechtsgeschäft allein zur Befriedigung persönlicher Bedürfnisse fällt unter die Haftungsausnahme"
      (.all [coveredDebtOrigin f, personalNeedsException f]),
    branch s "corresponding-estate-law" [correspondingId] "Nach Berufung auf die Beschränkung sind §§ 1990 und 1991 entsprechend anzuwenden"
      (correspondingEstateLaw f t)]

def presumptionBranches (s : String) (f : LateDisengagementFacts) (t : Tick)
    (interpretation : TradeAssetInterpretation := .wholeFirstSentence) : List (Branch String) :=
  [branch s "presumed-debt-after-majority" [debtPresumptionId]
      "Für diese Verbindlichkeit wird im Zweifel Entstehung nach Volljährigkeit angenommen"
      (debtAfterMajorityPresumed f t),
    branch s "presumed-trade-debt" [debtPresumptionId, tradePresumptionId]
      "Die Zweifelsregel gilt entsprechend für diese Verbindlichkeit aus dem fortgeführten Handelsgeschäft"
      (.all [debtAfterMajorityPresumed f t, .check "Bezogen auf den volljährig gewordenen Inhaber eines Handelsgeschäfts"
          (f.roleAtMajority == .commercialOwner)]),
    branch s "presumed-assets-at-majority" [assetsPresumptionId]
      "Für das betrachtete gegenwärtige Vermögensstück gilt die Vermutung des Bestands bei Volljährigkeit"
      (assetsAtMajorityPresumed f t interpretation)]

private def fullCare : CareFacts := {
  legalParentInCareRelationship := .yes, childIsMinor := .yes, hasJointCareInMatter := .yes,
  caringOrEducating := .yes, discussionAppropriateByDevelopment := .yes, otherPersonHasBond := .yes,
  maintainingOtherBondHelpsDevelopment := .yes, contactOrdinaryRuleApplies := .yes,
  otherContactOrdinaryRuleApplies := .yes, parentsDisagreeInMatter := .yes }

private def careOpen : CareFacts := {
  fullCare with
  discussionAppropriateByDevelopment := .unknown, maintainingOtherBondHelpsDevelopment := .no, parentsDisagreeInMatter := .no }

private def basicAct : PersonalRecordedAct := {
  event := Event.known 8, declaredPersonally := .yes, conditional := .no, fixedTerm := .no,
  recordForm := .publicDeed }

private def fullDeclaration : CustodyDeclaration := {
  act := basicAct, legalParentForThisChild := .yes, wantsJointCare := .yes, capacity := .capable,
  priorDecision := { kind := .none, decision := noEvent, sameMatter := .no } }

private def conditionalDeclaration : CustodyDeclaration := {
  fullDeclaration with act := { basicAct with conditional := .yes } }

private def timeLimitedDeclaration : CustodyDeclaration := {
  fullDeclaration with act := { basicAct with fixedTerm := .yes } }

private def proxyDeclaration : CustodyDeclaration := {
  fullDeclaration with act := { basicAct with declaredPersonally := .no } }

private def irregularForm : CustodyDeclaration := {
  fullDeclaration with act := { basicAct with recordForm := .other } }

private def hearingRecord : CustodyDeclaration := {
  fullDeclaration with act := { basicAct with recordForm := .admissibleHearingRecord155aFive } }

private def barredDeclaration : CustodyDeclaration := {
  fullDeclaration with priorDecision := { kind := .transfer1626a, decision := Event.known 6, sameMatter := .yes } }

private def courtElsewhere : CustodyDeclaration := {
  barredDeclaration with priorDecision := { barredDeclaration.priorDecision with sameMatter := .no } }

private def courtLater : CustodyDeclaration := {
  barredDeclaration with priorDecision := { barredDeclaration.priorDecision with decision := Event.known 11 } }

private def courtSequenceOpen : CustodyDeclaration := {
  barredDeclaration with priorDecision := { barredDeclaration.priorDecision with decision := Event.known 8 } }

private def consentedDeclaration : CustodyDeclaration := {
  fullDeclaration with
  capacity := .limited,
  requiredConsent := {
    priorConsent := basicAct, legalRepresentativeCanConsent := .yes,
    applicationByLimitedParent := .no, contraryToLimitedParentsWelfare := .unknown, courtReplacementEffective := noEvent } }

private def missingConsent : CustodyDeclaration := {
  consentedDeclaration with requiredConsent := { consentedDeclaration.requiredConsent with priorConsent := { event := noEvent } } }

private def openConsent : CustodyDeclaration := {
  missingConsent with requiredConsent := { missingConsent.requiredConsent with priorConsent := {} } }

private def conditionalConsent : CustodyDeclaration := {
  consentedDeclaration with requiredConsent := { consentedDeclaration.requiredConsent with priorConsent := { basicAct with conditional := .yes } } }

private def replacement : CustodyDeclaration := {
  missingConsent with requiredConsent := { missingConsent.requiredConsent with
    applicationByLimitedParent := .yes, contraryToLimitedParentsWelfare := .no, courtReplacementEffective := Event.known 12 } }

private def welfareBarsReplacement : CustodyDeclaration := {
  replacement with requiredConsent := { replacement.requiredConsent with
    contraryToLimitedParentsWelfare := .yes, courtReplacementEffective := noEvent } }

private def noticeDone : NotificationFacts := {
  coveredRecordedAct := .yes, notifiedEffective := Event.known 12, correctYouthOffice := .yes,
  includesBirthDate := .yes, includesBirthPlace := .yes, includesRecordedBirthName := .yes, prompt := .yes }

private def noticeDeficient : NotificationFacts := { noticeDone with includesRecordedBirthName := .no }

private def twoDeclarations : InitialCustodyFacts := {
  born := Event.known 10, childIsMinor := .yes, parentsBothEstablished := .yes, motherEstablished := .yes,
  parentsUnmarriedAtBirth := .yes, parentalDeclarationsReferToSameChild := .yes,
  firstDeclaration := fullDeclaration, secondDeclaration := consentedDeclaration,
  parentsMarriedOneAnother := noEvent, courtJointAllocation := noEvent, courtAllocationIncludesMatter := .no,
  laterContraryCustodyOrder := .no }

private def motherDefault : InitialCustodyFacts := {
  twoDeclarations with secondDeclaration := { consentedDeclaration with act := { event := noEvent } } }

private def jointByMarriage : InitialCustodyFacts := { motherDefault with parentsMarriedOneAnother := Event.known 13 }

private def jointByCourt : InitialCustodyFacts := {
  motherDefault with courtJointAllocation := Event.known 13, courtAllocationIncludesMatter := .yes }

private def courtPartial : InitialCustodyFacts := { jointByCourt with courtAllocationIncludesMatter := .no }

private def allocationOpen : InitialCustodyFacts := { motherDefault with parentsMarriedOneAnother := {} }

private def motherOnlyLegalParent : InitialCustodyFacts := {
  allocationOpen with
  parentsBothEstablished := .no, parentalDeclarationsReferToSameChild := .unknown,
  firstDeclaration := {}, secondDeclaration := {}, courtJointAllocation := {}, courtAllocationIncludesMatter := .unknown }

private def suitableTransfer : TransferFacts := {
  parentsUnmarriedAtBirth := .yes, childIsMinor := .yes, oneParentApplied := .yes,
  otherParentPresentedPossibleReasons := .no, possibleReasonsOtherwiseApparent := .no,
  transferContraryToChildWelfare := .unknown }

private def directlySuitableTransfer : TransferFacts := {
  suitableTransfer with otherParentPresentedPossibleReasons := .yes, transferContraryToChildWelfare := .no }

private def blockedTransfer : TransferFacts := {
  suitableTransfer with otherParentPresentedPossibleReasons := .yes, transferContraryToChildWelfare := .yes }

private def openTransfer : TransferFacts := { suitableTransfer with possibleReasonsOtherwiseApparent := .unknown }

private def objectionsOpenAssessment : TransferFacts := {
  suitableTransfer with otherParentPresentedPossibleReasons := .yes }

private def specificDecision : DecisionFacts := {
  jointCustodyInMatter := .yes, matterKind := .individual, substantialImportanceToChild := .yes,
  parentsUnableToAgree := .yes, legallyEffectiveApplicationByParent := .yes,
  decisionAssignedToCandidate := Event.known 12, decisionCoversMatter := .yes, attachedLimit := .yes,
  attachedObligation := .yes, actionWithinLimits := .yes }

private def beyondDecision : DecisionFacts := { specificDecision with actionWithinLimits := .no }

private def noDecision : DecisionFacts := { decisionAssignedToCandidate := noEvent }

private def jointAction : RepresentationFacts := {
  childIsMinor := .yes, candidateIsLegalParent := .yes, candidateSharesCustodyForMatter := .yes,
  candidateExercisesCustodyAlone := .no, bothParentsActForChild := .yes,
  declarationAddressedToChild := .no, directedToCandidateParent := .no, decision := noDecision,
  withinEmergencyParentScope := .yes, imminentDanger := .no, legalActNeededForChildWelfare := .no,
  emergencyActByCandidate := noEvent, candidateExcludedLike1824 := .no, otherParentExcludedLike1824 := .no,
  proceeding := .other, courtWithdrawalWouldMeet1789 := .no, withdrawalForCandidate := noEvent,
  withdrawalForOtherParent := noEvent }

private def oneParentReceives : RepresentationFacts := {
  jointAction with bothParentsActForChild := .no, declarationAddressedToChild := .yes, directedToCandidateParent := .yes }

private def soleAction : RepresentationFacts := {
  oneParentReceives with candidateSharesCustodyForMatter := .no, candidateExercisesCustodyAlone := .yes }

private def assignedAction : RepresentationFacts := { oneParentReceives with decision := specificDecision }

private def beyondAssignment : RepresentationFacts := { assignedAction with decision := beyondDecision }

private def emergencyAction : RepresentationFacts := {
  oneParentReceives with
  imminentDanger := .yes, legalActNeededForChildWelfare := .yes,
  emergencyActByCandidate := Event.known 14, otherParentPromptlyInformed := .no }

private def necessaryActOpen : RepresentationFacts := { emergencyAction with legalActNeededForChildWelfare := .unknown }

private def conflicted : RepresentationFacts := { jointAction with candidateExcludedLike1824 := .yes }

private def withdrew : RepresentationFacts := {
  jointAction with courtWithdrawalWouldMeet1789 := .yes, withdrawalForCandidate := Event.known 11 }

private def paternityWithdrawal : RepresentationFacts := { withdrew with proceeding := .determinationOfPaternity }

private def clarification : RepresentationFacts := { jointAction with proceeding := .geneticClarification1598aTwo }

private def careSupport : SupportFacts := {
  legallyEstablishedParentsOfChild := .yes, childSupportClaimAgainstOtherParent := .yes, custodyShared := .yes,
  childInClaimingParentsCare := .yes, relationshipAtClaim := .neither, livedApartAtClaim := .yes,
  caseAtClaim := .none, actualClaimInOwnName := .no, judicialDecisionObtainedByParent := noEvent,
  judicialSettlementBetweenParents := noEvent }

private def separatedSupport : SupportFacts := {
  careSupport with
  relationshipAtClaim := .marriage, actualClaimInOwnName := .yes, judicialDecisionObtainedByParent := Event.known 16,
  judicialSettlementBetweenParents := Event.known 17 }

private def partnershipSupport : SupportFacts := {
  separatedSupport with relationshipAtClaim := .civilPartnership, livedApartAtClaim := .no, caseAtClaim := .statusOfPartnership }

private def unrelatedProceeding : SupportFacts := { partnershipSupport with caseAtClaim := .other }

private def noObhut : SupportFacts := { careSupport with childInClaimingParentsCare := .no }

private def representedLoan : LiabilityFacts := {
  debtActuallyExistsForChild := .yes, origin := .representation .parent .transaction, aroseDuringMinority := .yes,
  representativeActWithinAuthority := .yes, parentalConsentLegallySufficient := .no,
  parentObtainedCourtApprovalForAct := .no, independentTradeDebt := .no, section112AuthorizationCoversTradeAct := .no,
  transactionOnlyServedPersonalNeeds := .no, majorityBegan := Event.known 10, liabilityLimitInvoked := Event.known 14,
  majorityAssetsDetermined := .yes }

private def guardianAct : LiabilityFacts := { representedLoan with origin := .representation .otherRepresentative .otherAct }

private def unauthorizedAct : LiabilityFacts := { guardianAct with representativeActWithinAuthority := .no }

private def successionObligation : LiabilityFacts := { representedLoan with origin := .acquisitionOnDeath }

private def consentedObligation (ground : ConsentGround) : LiabilityFacts := {
  representedLoan with origin := .minorActWithConsent ground, parentalConsentLegallySufficient := .yes }

private def courtApprovedAct : LiabilityFacts := {
  representedLoan with origin := .transactionWithCourtApproval, parentObtainedCourtApprovalForAct := .yes }

private def tradeDebt : LiabilityFacts := {
  representedLoan with independentTradeDebt := .yes, section112AuthorizationCoversTradeAct := .yes }

private def tradeScopeOpen : LiabilityFacts := { tradeDebt with section112AuthorizationCoversTradeAct := .unknown }

private def personalNeedsDebt : LiabilityFacts := { representedLoan with transactionOnlyServedPersonalNeeds := .yes }

private def noInvocation : LiabilityFacts := { representedLoan with liabilityLimitInvoked := noEvent }

private def lateHeir : LateDisengagementFacts := {
  roleAtMajority := .coHeir, majorityBegan := Event.known 10, legallyVerifiedLastTime := Event.known 20,
  requestedEstateDivision := noEvent, notifiedPartnershipTermination := noEvent,
  discontinuedCommercialBusiness := noEvent, debtArisesFromSameRelation := .yes,
  debtAccruedBeforeMajorityEstablished := .no, assetIsPresentNow := .yes, assetFirstAcquiredAfterMajorityEstablished := .no }

private def timelyHeir : LateDisengagementFacts := { lateHeir with requestedEstateDivision := Event.known 20 }

private def latePartner : LateDisengagementFacts := { lateHeir with roleAtMajority := .partner, notifiedPartnershipTermination := Event.known 21 }

private def lateTrade : LateDisengagementFacts := { lateHeir with roleAtMajority := .commercialOwner }

private def unknownDisengagement : LateDisengagementFacts := { lateHeir with requestedEstateDivision := {} }

private def rebutted : LateDisengagementFacts := {
  lateHeir with debtAccruedBeforeMajorityEstablished := .yes, assetFirstAcquiredAfterMajorityEstablished := .yes }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem developmentAndContactCases :
    (responsibilities fullCare .personal).established = true ∧ (responsibilities fullCare .property).established = true ∧
    (developmentDuty fullCare).established = true ∧ (discussionDuty fullCare).established = true ∧
    (regularParentContact fullCare).established = true ∧ (otherContactSupportsWelfare fullCare).established = true ∧
    (otherContactSupportsWelfare careOpen).established false = true ∧ unresolved (discussionDuty careOpen) = true ∧
    (dutyToSeekAgreement fullCare).established = true ∧ (dutyToSeekAgreement careOpen).established false = true := by decide

theorem declarationAndPriorOrderCases :
    (declarationCompliant fullDeclaration 9).established = true ∧
    (madePrenatally fullDeclaration.act (Event.known 10) beforeBirthId 9).established = true ∧
    (formalCustodyDeclarationDefect conditionalDeclaration 16).established = true ∧
    (formalCustodyDeclarationDefect timeLimitedDeclaration 16).established = true ∧
    (formalCustodyDeclarationDefect proxyDeclaration 16).established = true ∧
    (formalCustodyDeclarationDefect irregularForm 16).established = true ∧
    (declarationCompliant hearingRecord 16).established = true ∧
    (formalCustodyDeclarationDefect barredDeclaration 16).established = true ∧
    (declarationCompliant courtElsewhere 16).established = true ∧
    (declarationCompliant courtLater 16).established = true ∧
    unresolved (declarationCompliant courtSequenceOpen 16) = true := by decide

theorem consentAndNoticeCases :
    (declarationCompliant consentedDeclaration 9).established = true ∧
    (formalCustodyDeclarationDefect missingConsent 16).established = true ∧
    unresolved (declarationCompliant openConsent 16) = true ∧
    (formalConsentDefect conditionalConsent.requiredConsent 16).established = true ∧
    (declarationCompliant replacement 11).established false = true ∧
    (declarationCompliant replacement 12).established = true ∧
    (courtMustReplaceConsent welfareBarsReplacement.requiredConsent .limited).established false = true ∧
    (youthOfficeNoticeComplied noticeDone 16).established = true ∧
    (youthOfficeNoticeComplied noticeDeficient 16).established false = true ∧
    (declarationCompliant fullDeclaration 16).established = true := by decide

theorem jointAndMaternalCases :
    (initialJointCustody twoDeclarations 9).established false = true ∧
    (initialJointCustody twoDeclarations 10).established = true ∧
    (defaultMaternalCustody twoDeclarations 10).established false = true ∧
    (defaultMaternalCustody motherDefault 16).established = true ∧
    (initialJointCustody jointByMarriage 16).established = true ∧
    (initialJointCustody jointByCourt 16).established = true ∧
    (initialJointCustody courtPartial 16).established false = true ∧
    (defaultMaternalCustody courtPartial 16).established = true ∧
    (defaultMaternalCustody motherOnlyLegalParent 16).established = true ∧
    unresolved (defaultMaternalCustody { motherOnlyLegalParent with parentsBothEstablished := .unknown } 16) = true ∧
    unresolved (defaultMaternalCustody allocationOpen 16) = true := by decide

theorem maternalDefaultRefutesJointCare (f : InitialCustodyFacts) (t : Tick) :
    (defaultMaternalCustody f t).Holds true → (initialJointCustody f t).Holds false := by
  intro claim
  exact Or.inr claim.2.2

theorem courtTransferCases :
    (transferWelfarePresumption suitableTransfer).established = true ∧
    (jointTransferRequired suitableTransfer).established = true ∧
    (jointTransferRequired directlySuitableTransfer).established = true ∧
    (jointTransferRequired blockedTransfer).established false = true ∧
    unresolved (jointTransferRequired openTransfer) = true ∧
    (transferWelfarePresumption objectionsOpenAssessment).established false = true ∧
    unresolved (jointTransferRequired objectionsOpenAssessment) = true ∧
    (courtMayAssignDecision specificDecision).established = true ∧
    (courtMayAssignDecision { specificDecision with matterKind := .generalTransfer }).established false = true ∧
    (courtMayAssignDecision { specificDecision with substantialImportanceToChild := .no }).established false = true ∧
    (assignedDecision specificDecision 11).established false = true ∧
    (assignedDecision specificDecision 12).established = true ∧
    (assignedDecision beyondDecision 16).established false = true ∧
    (attachedObligation beyondDecision 16).established = true := by decide

theorem receiptAndRepresentationCases :
    (activeJointRepresentation jointAction 16).established = true ∧
    (activeRepresentation oneParentReceives 16).established false = true ∧
    (oneParentSufficesForReceipt oneParentReceives 16).established = true ∧
    (activeSoleRepresentation soleAction 16).established = true ∧
    (activeSoleRepresentation assignedAction 16).established = true ∧
    (activeSoleRepresentation beyondAssignment 16).established false = true ∧
    (powerForResidenceAct assignedAction 16).established = true := by decide

theorem emergencyAndExclusionCases :
    (emergencyRepresentation emergencyAction 16).established = true ∧
    (emergencyInformationDuty emergencyAction 13).established false = true ∧
    (emergencyInformationDuty emergencyAction 16).established = true ∧
    unresolved (emergencyRepresentation necessaryActOpen 16) = true ∧
    (activeRepresentation conflicted 16).established false = true ∧
    (activeRepresentation withdrew 16).established false = true ∧
    (courtMayWithdrawRepresentation paternityWithdrawal).established false = true ∧
    (activeRepresentation paternityWithdrawal 16).established = true ∧
    (activeRepresentation clarification 16).established false = true := by decide

theorem supportScopeCases :
    (childSupportInChildsName careSupport).established = true ∧
    (childSupportBasicPower noObhut).established false = true ∧
    (ownNameRequired separatedSupport).established = true ∧
    (childSupportInChildsName separatedSupport).established false = true ∧
    (ownNameRequired partnershipSupport).established = true ∧
    (ownNameRequired unrelatedProceeding).established false = true ∧
    (decisionBindsChild separatedSupport 15).established false = true ∧
    (decisionBindsChild separatedSupport 16).established = true ∧
    (settlementBindsChild partnershipSupport 17).established = true := by decide

theorem liabilityScopeCases :
    (limitedLiability representedLoan 9).established false = true ∧
    (limitedLiability representedLoan 10).established = true ∧
    (limitedLiability guardianAct 16).established = true ∧
    (limitedLiability unauthorizedAct 16).established false = true ∧
    (limitedLiability successionObligation 16).established = true ∧
    (limitedLiability (consentedObligation .section107) 16).established = true ∧
    (limitedLiability (consentedObligation .section108) 16).established = true ∧
    (limitedLiability (consentedObligation .section111) 16).established = true ∧
    (limitedLiability courtApprovedAct 16).established = true ∧
    (limitedLiability tradeDebt 16).established false = true ∧
    unresolved (limitedLiability tradeScopeOpen 16) = true ∧
    (limitedLiability personalNeedsDebt 16).established false = true := by decide

theorem invocationAndCreditorCases :
    (correspondingEstateLaw representedLoan 14).established = true ∧
    (limitedLiability noInvocation 16).established = true ∧
    (correspondingEstateLaw noInvocation 16).established false = true ∧
    (unaffectedCreditorRight .coDebtor .yes).established = true ∧
    (unaffectedCreditorRight .alsoLiable .yes).established = true ∧
    (unaffectedCreditorRight .security .yes).established = true ∧
    (unaffectedCreditorRight .priorityNotice .yes).established = true ∧
    (unaffectedCreditorRight .security .no).established false = true := by decide

theorem lateExitPresumptionCases :
    (debtAfterMajorityPresumed lateHeir 20).established false = true ∧
    (debtAfterMajorityPresumed lateHeir 21).established = true ∧
    (debtAfterMajorityPresumed timelyHeir 21).established false = true ∧
    (debtAfterMajorityPresumed latePartner 22).established = true ∧
    (debtAfterMajorityPresumed lateTrade 21).established = true ∧
    unresolved (debtAfterMajorityPresumed unknownDisengagement 21) = true ∧
    (assetsAtMajorityPresumed lateTrade 21).established = true ∧
    (assetsAtMajorityPresumed lateTrade 21 .membershipOnly).established false = true ∧
    (debtAfterMajorityPresumed rebutted 22).established false = true ∧
    (assetsAtMajorityPresumed rebutted 22).established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (t : Tick := 16) : PackageCase :=
  { id, description, findings, asOf := some t }

private def declarationCase (id text : String) (f : CustodyDeclaration) (t : Tick := 16)
    (n : NotificationFacts := {}) : PackageCase :=
  demo id text (declarationBranches "Sorgeerklärung für Kind K" f (Event.known 10) n t) t

private def initialCase (id text : String) (f : InitialCustodyFacts) (t : Tick := 16) : PackageCase :=
  demo id text (initialCustodyBranches "Sorge für Kind K im bezeichneten Bereich" f t) t

private def repCase (id text : String) (f : RepresentationFacts) (t : Tick := 16) : PackageCase :=
  demo id text (representationBranches "Vertretung des Kindes K in der Frage A" f t) t

private def supportCase (id text : String) (f : SupportFacts) (t : Tick := 18) : PackageCase :=
  demo id text (supportBranches "Unterhaltsanspruch des Kindes K gegen den anderen Elternteil" f t) t

private def liabilityCase (id text : String) (f : LiabilityFacts) (t : Tick := 16) : PackageCase :=
  demo id text (liabilityBranches "Verbindlichkeit V der inzwischen volljährigen Person" f t) t

private def presumptionCase (id text : String) (f : LateDisengagementFacts) (t : Tick := 22)
    (interpretation : TradeAssetInterpretation := .wholeFirstSentence) : PackageCase :=
  demo id text (presumptionBranches "Verbindlichkeit V und gegenwärtiges Vermögensstück A" f t interpretation) t

def package : Package := {
  id := "parental-custody", title := "Elterliche Sorge, Vertretung und Minderjährigenhaftung nach §§ 1626–1629a BGB", cases := [
    demo "SORG-CARE" "Beide Eltern des minderjährigen Kindes üben Sorge aus. Ein Gespräch ist angezeigt und die Bindung zu einer dritten Person fördert die Entwicklung."
      (careBranches "Pflege und Erziehung des Kindes K" fullCare),
    demo "SORG-CARE-OPEN" "Ob ein Gespräch angezeigt ist, bleibt offen. Der Kontakt zur dritten Person fördert die Entwicklung ausdrücklich nicht."
      (careBranches "Pflege und Erziehung des Kindes K" careOpen),
    initialCase "SORG-JOINT-PRE-BIRTH" "Zwei Sorgeerklärungen liegen vor. Zum Beurteilungszeitpunkt ist das Kind noch nicht geboren." twoDeclarations 9,
    initialCase "SORG-JOINT-DECLARATIONS" "Zwei wirksame Sorgeerklärungen der bei Geburt unverheirateten Eltern liegen vor." twoDeclarations 10,
    initialCase "SORG-JOINT-MARRIAGE" "Die bei Geburt unverheirateten Eltern heiraten später einander." jointByMarriage,
    initialCase "SORG-JOINT-COURT" "Der fragliche Sorgebereich wurde beiden Eltern wirksam gerichtlich übertragen." jointByCourt,
    initialCase "SORG-COURT-PARTIAL" "Die gerichtliche Übertragung deckt einen anderen Sorgerechtsbereich. In diesem Bereich liegt keine gemeinsame Sorge vor." courtPartial,
    initialCase "SORG-MOTHER-DEFAULT" "Bei unverheirateten Eltern ist keine gesetzliche Grundlage gemeinsamer Sorge erfüllt." motherDefault,
    initialCase "SORG-MOTHER-ONLY-LEGAL-PARENT" "Ausschließlich die Mutter ist rechtlich Elternteil. Angaben zu den drei Wegen gemeinsamer Sorge liegen nicht vor." motherOnlyLegalParent,
    initialCase "SORG-ALLOCATION-OPEN" "Ob das Elternpaar inzwischen geheiratet hat, ist unbekannt." allocationOpen,
    demo "SORG-TRANSFER-PRESUMPTION" "Ein Elternteil beantragt gemeinsame Sorge. Entgegenstehende Gründe sind weder vorgetragen noch sonst ersichtlich."
      (transferBranches "Gemeinsame Sorge für den beantragten Bereich" suitableTransfer),
    demo "SORG-TRANSFER-DIRECT" "Trotz vorgetragener Einwände steht fest, dass die Übertragung dem Kindeswohl nicht widerspricht."
      (transferBranches "Gemeinsame Sorge für den beantragten Bereich" directlySuitableTransfer),
    demo "SORG-TRANSFER-BLOCKED" "Die gemeinsame Übertragung widerspricht nach Beurteilung dem Kindeswohl."
      (transferBranches "Gemeinsame Sorge für den beantragten Bereich" blockedTransfer),
    demo "SORG-TRANSFER-OPEN" "Der andere Elternteil trägt keine Gründe vor. Ob Gründe sonst ersichtlich sind, ist offen."
      (transferBranches "Gemeinsame Sorge für den beantragten Bereich" openTransfer),
    demo "SORG-TRANSFER-OBJECTIONS-OPEN" "Der andere Elternteil trägt mögliche Gegengründe vor. Ob die gemeinsame Sorge dem Kindeswohl widerspricht, ist noch ungeklärt."
      (transferBranches "Gemeinsame Sorge für den beantragten Bereich" objectionsOpenAssessment),
    declarationCase "SORG-DECLARATION-PRENATAL" "Ein Elternteil gibt die Sorgeerklärung vor Geburt persönlich und öffentlich beurkundet ab." fullDeclaration 9,
    declarationCase "SORG-DECLARATION-CONDITIONAL" "Die Sorgeerklärung steht unter einer Bedingung." conditionalDeclaration,
    declarationCase "SORG-DECLARATION-TERM" "Die Sorgeerklärung enthält eine Zeitbestimmung." timeLimitedDeclaration,
    declarationCase "SORG-DECLARATION-PROXY" "Nur ein bevollmächtigter Dritter gibt die Sorgeerklärung ab." proxyDeclaration,
    declarationCase "SORG-DECLARATION-FORM" "Die Sorgeerklärung ist lediglich privatschriftlich abgegeben." irregularForm,
    declarationCase "SORG-DECLARATION-HEARING" "Die Sorgeerklärung wird im zugelassenen Erörterungstermin zur Niederschrift des Gerichts erklärt." hearingRecord,
    declarationCase "SORG-DECLARATION-PRIOR-ORDER" "Eine gerichtliche Entscheidung über dieselbe Sorge liegt bereits bei der Abgabe vor." barredDeclaration,
    declarationCase "SORG-DECLARATION-OTHER-ORDER" "Die vorausgehende gerichtliche Entscheidung betrifft allein einen anderen Sorgebereich." courtElsewhere,
    declarationCase "SORG-DECLARATION-LATER-ORDER" "Die gerichtliche Entscheidung wird erst nach Abgabe der Sorgeerklärung getroffen." courtLater,
    declarationCase "SORG-DECLARATION-ORDER-OPEN" "Gerichtliche Entscheidung und Abgabe liegen in derselben Zeitmarke, ihre Reihenfolge ist offen." courtSequenceOpen,
    declarationCase "SORG-CONSENT-PRENATAL" "Der gesetzliche Vertreter des beschränkt geschäftsfähigen Elternteils stimmt schon vor Geburt persönlich formgerecht zu." consentedDeclaration 9,
    declarationCase "SORG-CONSENT-MISSING" "Die erforderliche Zustimmung des gesetzlichen Vertreters fehlt ausdrücklich." missingConsent,
    declarationCase "SORG-CONSENT-OPEN" "Es liegen keine abschließenden Belege zur erforderlichen Zustimmung vor." openConsent,
    declarationCase "SORG-CONSENT-CONDITIONAL" "Die Zustimmung des gesetzlichen Vertreters ist bedingt abgegeben." conditionalConsent,
    declarationCase "SORG-CONSENT-REPLACED" "Auf Antrag des beschränkt geschäftsfähigen Elternteils wurde die Zustimmung wirksam ersetzt." replacement,
    declarationCase "SORG-CONSENT-REPLACEMENT-BLOCKED" "Die Sorgeerklärung widerspricht dem Wohl des beschränkt geschäftsfähigen Elternteils." welfareBarsReplacement,
    declarationCase "SORG-NOTICE-YES" "Die beurkundende Stelle hat das zuständige Jugendamt unverzüglich mit allen gesetzlichen Angaben informiert." fullDeclaration 16 noticeDone,
    declarationCase "SORG-NOTICE-DEFICIENT" "Die Mitteilung enthält den erforderlichen Geburtsnamen nicht. Die öffentliche Beurkundung ist belegt." fullDeclaration 16 noticeDeficient,
    demo "SORG-DISAGREEMENT-SPECIFIC" "Die Eltern können sich in einer einzelnen erheblichen Frage nicht einigen. Auf Antrag überträgt das Gericht die Entscheidung mit Beschränkung und Auflage."
      (decisionBranches "Erhebliche einzelne Sorgefrage A" specificDecision 16),
    demo "SORG-DISAGREEMENT-GENERAL" "Ein Antrag will die Sorge allgemein übertragen, ohne eine einzelne Frage oder Art von Fragen abzugrenzen."
      (decisionBranches "Allgemeine Sorgeübertragung" { specificDecision with
        matterKind := .generalTransfer, decisionAssignedToCandidate := noEvent, attachedLimit := .no, attachedObligation := .no } 16),
    demo "SORG-DISAGREEMENT-NOT-SUBSTANTIAL" "Die konkret benannte Frage ist für das Kind nicht erheblich."
      (decisionBranches "Geringfügige Frage" { specificDecision with
        substantialImportanceToChild := .no,
        decisionAssignedToCandidate := noEvent, attachedLimit := .no, attachedObligation := .no } 16),
    repCase "SORG-REP-JOINT" "Beide gemeinsam sorgeberechtigten Eltern vertreten das Kind für dieselbe Handlung." jointAction,
    repCase "SORG-REP-RECEIPT" "Eine gegenüber dem Kind abzugebende Erklärung wird einem gemeinsam sorgeberechtigten Elternteil gegenüber abgegeben." oneParentReceives,
    repCase "SORG-REP-SOLE" "Die Mutter übt die Sorge in der Angelegenheit allein aus und vertritt das Kind." soleAction,
    repCase "SORG-REP-ASSIGNED" "Gerichtlich übertragene Einzelentscheidung liegt innerhalb der übertragenen Befugnis und Beschränkung." assignedAction,
    repCase "SORG-REP-OUTSIDE-LIMIT" "Die Handlung überschreitet die gerichtlich gesetzte Beschränkung der Einzelentscheidung." beyondAssignment,
    repCase "SORG-REP-EMERGENCY" "Eine zum Wohl des Kindes notwendige Handlung wird bei Gefahr im Verzug vorgenommen. Der andere Elternteil wurde noch nicht unverzüglich unterrichtet." emergencyAction,
    repCase "SORG-REP-EMERGENCY-OPEN" "Gefahr im Verzug liegt vor. Ob die konkrete Handlung zum Wohl des Kindes notwendig war, ist ungeklärt." necessaryActOpen,
    repCase "SORG-REP-1824" "Der Elternteil ist im konkreten Geschäft entsprechend § 1824 ausgeschlossen." conflicted,
    repCase "SORG-REP-WITHDRAWN" "Das Gericht hat die Vertretung für die konkrete andere Angelegenheit wirksam entzogen." withdrew,
    repCase "SORG-REP-PATERNITY" "Der Entziehung wird ein Verfahren zur Feststellung der Vaterschaft gegenübergestellt." paternityWithdrawal,
    repCase "SORG-REP-CLARIFICATION" "Die Eltern wollen das Kind im gerichtlichen Verfahren nach § 1598a Absatz 2 vertreten." clarification,
    supportCase "SORG-SUPPORT-IN-CARE" "Bei gemeinsamer Sorge macht der Elternteil mit Obhut den Kindesunterhalt gegen den anderen Elternteil geltend." careSupport,
    supportCase "SORG-SUPPORT-NO-CARE" "Bei gemeinsamer Sorge befindet sich das Kind ausdrücklich nicht in Obhut des geltend machenden Elternteils." noObhut,
    supportCase "SORG-SUPPORT-SEPARATE" "Verheiratete Eltern leben im Zeitpunkt der Geltendmachung getrennt. Gerichtliche Entscheidung und gerichtlicher Vergleich über Kindesunterhalt liegen vor." separatedSupport,
    supportCase "SORG-SUPPORT-PARTNERSHIP" "Zwischen den Lebenspartnern läuft ein Verfahren auf Feststellung des Bestehens ihrer Lebenspartnerschaft." partnershipSupport,
    supportCase "SORG-SUPPORT-OTHER-PROCEEDING" "Bei zusammenlebenden Lebenspartnern ist ein anderes Verfahren anhängig." unrelatedProceeding,
    liabilityCase "SORG-LIABILITY-PARENT" "Elternteil begründete eine Darlehensverbindlichkeit im Umfang der gesetzlichen Vertretungsmacht. Die volljährig gewordene Person beruft sich auf die Beschränkung." representedLoan,
    liabilityCase "SORG-LIABILITY-OTHER-REP" "Ein anderer gesetzlich Vertretungsberechtigter begründete die Verbindlichkeit durch eine sonstige Handlung im Umfang seiner Vertretungsmacht." guardianAct,
    liabilityCase "SORG-LIABILITY-NOT-AUTHORIZED" "Die geltend gemachte Handlung liegt außerhalb der Vertretungsmacht." unauthorizedAct,
    liabilityCase "SORG-LIABILITY-INHERITANCE" "Die Verbindlichkeit entstand aus Erwerb von Todes wegen während der Minderjährigkeit." successionObligation,
    liabilityCase "SORG-LIABILITY-107" "Der Minderjährige nahm das Geschäft mit Einwilligung nach § 107 vor." (consentedObligation .section107),
    liabilityCase "SORG-LIABILITY-108" "Der Vertrag des Minderjährigen wurde wirksam nach § 108 genehmigt." (consentedObligation .section108),
    liabilityCase "SORG-LIABILITY-111" "Das einseitige Rechtsgeschäft erfüllt die Voraussetzungen der elterlichen Einwilligung nach § 111." (consentedObligation .section111),
    liabilityCase "SORG-LIABILITY-COURT-APPROVAL" "Die Eltern haben für das konkrete Rechtsgeschäft gerichtliche Genehmigung erhalten." courtApprovedAct,
    liabilityCase "SORG-LIABILITY-BUSINESS" "Die Verbindlichkeit stammt aus dem eigenständig betriebenen Erwerbsgeschäft im ermächtigten Bereich." tradeDebt,
    liabilityCase "SORG-LIABILITY-BUSINESS-OPEN" "Ob die Geschäftsermächtigung sich auf diese Verbindlichkeit erstreckt, ist offen." tradeScopeOpen,
    liabilityCase "SORG-LIABILITY-PERSONAL" "Das Rechtsgeschäft dient ausschließlich der Befriedigung persönlicher Bedürfnisse." personalNeedsDebt,
    liabilityCase "SORG-LIABILITY-NO-INVOCATION" "Die Person ist volljährig, hat sich aber noch nicht auf die Haftungsbeschränkung berufen." noInvocation,
    demo "SORG-LIABILITY-CREDITOR-RIGHTS" "Für dieselbe Forderung bestehen vier eigenständige Rechte, die von der Beschränkung unberührt bleiben."
      ([((.coDebtor : CollateralRight), "co-debtor", "Recht gegen den Mitschuldner"),
        (.alsoLiable, "also-liable", "Recht gegen den Mithaftenden"), (.security, "security", "Sicherheitsrecht"),
        (.priorityNotice, "notice", "Sichernde Vormerkung")].map fun (right, id, label) =>
        branch "Ansprüche zur Forderung V" id [creditorRightsId] (label ++ " bleibt unberührt")
          (unaffectedCreditorRight right .yes)),
    presumptionCase "SORG-LIABILITY-HEIR-LATE" "Ein volljährig gewordener Miterbe hat bis zum rechtlich ermittelten Fristende keine Auseinandersetzung verlangt." lateHeir,
    presumptionCase "SORG-LIABILITY-HEIR-TIMELY" "Der volljährig gewordene Miterbe verlangt die Auseinandersetzung am rechtlich ermittelten letzten Zeitpunkt." timelyHeir,
    presumptionCase "SORG-LIABILITY-PARTNER-LATE" "Der volljährig gewordene Gesellschafter kündigt erst nach dem rechtlich ermittelten letzten Zeitpunkt." latePartner,
    presumptionCase "SORG-LIABILITY-TRADE-LATE" "Die volljährig gewordene Inhaberin hat das Handelsgeschäft nicht innerhalb der Frist eingestellt." lateTrade,
    presumptionCase "SORG-LIABILITY-TRADE-NARROW" "Im selben Handelsfall beschränkt das künstliche Alternativprofil die Vermutung über den Vermögensbestand auf Erbengemeinschaften und Gesellschaften." lateTrade 22 .membershipOnly,
    presumptionCase "SORG-LIABILITY-DISENGAGEMENT-OPEN" "Ob die einschlägige Auseinandersetzung rechtzeitig verlangt wurde, bleibt offen." unknownDisengagement,
    presumptionCase "SORG-LIABILITY-PRESUMPTIONS-REBUTTED" "Trotz ausbleibender Handlung sind Verbindlichkeit in Minderjährigkeit und Vermögenserwerb nach Volljährigkeit belegt." rebutted] }

end GermanLegalLean.BGB.ParentalCustody
