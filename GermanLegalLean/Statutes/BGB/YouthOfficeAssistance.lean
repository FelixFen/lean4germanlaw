import GermanLegalLean.Statutes.BGB.PersonalCustodyScope

namespace GermanLegalLean.BGB.YouthOfficeAssistance

open KinshipAndParentage (Capacity Event)

private def institutionId := "bgb.1712.1.1.written-application-and-youth-office"
private def paternityId := "bgb.1712.1.1.1.paternity-ascertainment"
private def supportClaimId := "bgb.1712.1.1.2.assert-maintenance"
private def supportDispositionId := "bgb.1712.1.1.2.dispose-of-maintenance"
private def reimburseCarerId := "bgb.1712.1.1.2.paid-carer-from-received-maintenance"
private def limitTasksId := "bgb.1712.2.1.limit-application-to-selected-tasks"
private def soleParentId := "bgb.1713.1.1.sole-custody-of-task"
private def jointParentId := "bgb.1713.1.2.joint-custody-and-de-facto-care"
private def volunteerGuardianId := "bgb.1713.1.3.volunteer-guardian"
private def fosterCarerId := "bgb.1713.1.3.foster-carer-under-1630-three"
private def noProxyId := "bgb.1713.1.4.no-application-through-representative"
private def expectantWardId := "bgb.1713.2.1.expectant-mother-if-child-would-have-guardian"
private def expectantLimitedId := "bgb.1713.2.2.expectant-mother-limited-capacity"
private def expectantIncapableId := "bgb.1713.2.3.expectant-mother-without-legal-capacity"
private def receiptId := "bgb.1714.1.assistance-starts-on-receipt"
private def prenatalReceiptId := "bgb.1714.2.application-before-birth"
private def withdrawalId := "bgb.1715.1.1.written-request-to-end"
private def partialWithdrawalId := "bgb.1715.1.2.task-limit-and-receipt-by-analogy"
private def lossOfEligibilityId := "bgb.1715.2.1.no-remaining-applicant-eligibility"
private def parentalCustodyRetainedId := "bgb.1716.1.parental-custody-unrestricted"
private def custodianshipAnalogyId := "bgb.1716.2.corresponding-custodianship-exceptions"
private def residenceAtEntryId := "bgb.1717.1.domestic-habitual-residence-at-entry"
private def foreignResidenceExitId := "bgb.1717.1.established-habitual-residence-abroad"
private def residenceBeforeBirthId := "bgb.1717.2.corresponding-prenatal-residence-rule"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive Task where
  | paternity | maintenance
  deriving BEq, DecidableEq, Repr

def Task.label : Task → String
  | .paternity => "Feststellung der Vaterschaft"
  | .maintenance => "Unterhaltsansprüche"

structure TaskSelection where
  paternity : Evidence := .unknown
  maintenance : Evidence := .unknown
  deriving Repr

def TaskSelection.forTask (selection : TaskSelection) : Task → Evidence
  | .paternity => selection.paternity
  | .maintenance => selection.maintenance

private def Task.other : Task → Task
  | .paternity => .maintenance
  | .maintenance => .paternity

inductive ChildStage where
  | beforeBirth | minor | adult | deceased | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def childStageIs (stage expected : ChildStage) (source label : String) : Guard :=
  fact source label (match stage with
    | .unknown => .unknown | .disputed => .disputed | stage => if stage == expected then .yes else .no)

structure TaskCustody where
  hasSoleCustody : Evidence := .unknown
  wouldHaveSoleCustodyIfBorn : Evidence := .unknown
  sharedCustody : Evidence := .unknown
  fosterCustodyTransfer : PersonalCustodyScope.FosterTransferFacts := {}
  deriving Repr

structure ApplicantQualifications where
  stage : ChildStage := .unknown
  localFactsConcernThisApplicantAndChild : Evidence := .unknown
  parentOrWouldBeLegalParent : Evidence := .unknown
  isExpectantMother : Evidence := .unknown
  childInApplicantsCare : Evidence := .unknown
  honoraryGuardianOfChild : Evidence := .unknown
  sameFosterCarerOfChild : Evidence := .unknown
  wouldBeWardIfBorn : Evidence := .unknown
  paternityCustody : TaskCustody := {}
  maintenanceCustody : TaskCustody := {}
  deriving Repr

private def ApplicantQualifications.custodyFor (a : ApplicantQualifications) : Task → TaskCustody
  | .paternity => a.paternityCustody
  | .maintenance => a.maintenanceCustody

def soleSorgeApplicationBasis (a : ApplicantQualifications) (task : Task) : Guard :=
  let authority := a.custodyFor task
  .all [fact soleParentId "Antragsteller ist der rechtliche Elternteil beziehungsweise wäre es nach der Geburt" a.parentOrWouldBeLegalParent,
    .any [.all [childStageIs a.stage .minor soleParentId "Kind ist bereits geboren und minderjährig",
        fact soleParentId "Alleinige Sorge umfasst den beantragten Aufgabenkreis" authority.hasSoleCustody],
      .all [childStageIs a.stage .beforeBirth soleParentId "Kind ist noch nicht geboren",
        fact soleParentId "Alleinige Sorge würde nach der Geburt den beantragten Aufgabenkreis umfassen"
          authority.wouldHaveSoleCustodyIfBorn]]]

def jointSorgeApplicationBasis (a : ApplicantQualifications) (task : Task) : Guard :=
  .all [childStageIs a.stage .minor jointParentId "Kind ist geboren und minderjährig",
    fact jointParentId "Antragsteller ist rechtlicher Elternteil dieses Kindes" a.parentOrWouldBeLegalParent,
    fact jointParentId "Für den bezeichneten Aufgabenkreis besteht gemeinsame Sorge" (a.custodyFor task).sharedCustody,
    fact jointParentId "Kind befindet sich in der Obhut dieses Elternteils" a.childInApplicantsCare]

def volunteerGuardianApplicationBasis (a : ApplicantQualifications) : Guard :=
  .all [childStageIs a.stage .minor volunteerGuardianId "Kind ist geboren und minderjährig",
    fact volunteerGuardianId "Diese Person ist amtierender ehrenamtlicher Vormund des Kindes" a.honoraryGuardianOfChild]

def fosterCarerApplicationBasis (a : ApplicantQualifications) (task : Task) (t : Tick) : Guard :=
  .all [childStageIs a.stage .minor fosterCarerId "Kind ist geboren und minderjährig",
    fact fosterCarerId "Übertragung nach § 1630 Absatz 3 betrifft genau diese Pflegeperson und dieses Kind" a.sameFosterCarerOfChild,
    PersonalCustodyScope.carerHasCustodianRole (a.custodyFor task).fosterCustodyTransfer t]

def expectantMotherContext (a : ApplicantQualifications) (source : String) : Guard :=
  .all [childStageIs a.stage .beforeBirth source "Kind ist noch nicht geboren",
    fact source "Antrag betrifft die werdende Mutter dieses Kindes" a.isExpectantMother]

def expectantWardApplicationBasis (a : ApplicantQualifications) : Guard :=
  .all [expectantMotherContext a expectantWardId,
    fact expectantWardId "Das Kind würde, wenn es bereits geboren wäre, unter Vormundschaft stehen" a.wouldBeWardIfBorn]

def eligibleApplicantForTask (a : ApplicantQualifications) (task : Task) (t : Tick) : Guard :=
  .all [fact institutionId "Die Berechtigungsbefunde betreffen genau den Antragsteller und dieses Kind"
      a.localFactsConcernThisApplicantAndChild,
    .any [soleSorgeApplicationBasis a task, jointSorgeApplicationBasis a task, volunteerGuardianApplicationBasis a,
      fosterCarerApplicationBasis a task t, expectantWardApplicationBasis a]]

inductive FilingActor where
  | personally | legalRepresentativeOfMother | anotherRepresentative | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure FilingMethod where
  actor : FilingActor := .unknown
  capacityOfExpectantMother : Capacity := .unknown
  personallyCanApplyInOrdinaryCase : Evidence := .unknown
  legallyAuthorizedRepresentativeOfThisMother : Evidence := .unknown
  deriving Repr

private def actorIs (method : FilingMethod) (actor : FilingActor) (source label : String) : Guard :=
  fact source label (match method.actor with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == actor then .yes else .no)

def ordinaryPersonalApplication (a : ApplicantQualifications) (f : FilingMethod) : Guard :=
  .all [.deny (expectantMotherContext a noProxyId),
    actorIs f .personally noProxyId "Antrag wurde vom Berechtigten selbst gestellt",
    fact noProxyId "Antragsteller kann den konkreten Antrag nach den sonst anwendbaren Vorschriften selbst vornehmen"
      f.personallyCanApplyInOrdinaryCase]

def limitedMotherPersonalApplication (a : ApplicantQualifications) (f : FilingMethod) : Guard :=
  .all [expectantMotherContext a expectantLimitedId,
    KinshipAndParentage.capacityIs expectantLimitedId "Werdende Mutter ist beschränkt geschäftsfähig" f.capacityOfExpectantMother [.limited],
    actorIs f .personally expectantLimitedId "Werdende Mutter nimmt die Antragstellung selbst vor"]

def incapableMotherRepresentativeApplication (a : ApplicantQualifications) (f : FilingMethod) : Guard :=
  .all [expectantMotherContext a expectantIncapableId,
    KinshipAndParentage.capacityIs expectantIncapableId "Werdende Mutter ist geschäftsunfähig" f.capacityOfExpectantMother [.incapable],
    actorIs f .legalRepresentativeOfMother expectantIncapableId "Der gesetzliche Vertreter nimmt die Antragstellung vor",
    fact expectantIncapableId "Gesetzliche Vertretungsbefugnis dieser Person für die werdende Mutter und den Antrag ist festgestellt"
      f.legallyAuthorizedRepresentativeOfThisMother]

def filingMethodPermitted (a : ApplicantQualifications) (f : FilingMethod) : Guard :=
  .any [ordinaryPersonalApplication a f,
    .all [expectantMotherContext a noProxyId,
      KinshipAndParentage.capacityIs noProxyId "Werdende Mutter ist geschäftsfähig" f.capacityOfExpectantMother [.capable],
      actorIs f .personally noProxyId "Werdende Mutter stellt den Antrag selbst"],
    limitedMotherPersonalApplication a f, incapableMotherRepresentativeApplication a f]

inductive ResidenceAtEntry where
  | domestic | abroad | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure Application where
  applicant : String
  child : String
  youthOffice : String
  requested : TaskSelection := {}
  qualifications : ApplicantQualifications := {}
  method : FilingMethod := {}
  madeInRequiredWriting : Evidence := .unknown
  received : Event := {}
  effectiveReceiptByThisYouthOffice : Evidence := .unknown
  ordinaryResidenceAtEntry : ResidenceAtEntry := .unknown
  residenceBasisConcernsThisChild : Evidence := .unknown
  territorialCompetenceUnder87cEstablished : Evidence := .unknown
  deriving Repr

def domesticResidenceRequirement (f : Application) : Guard :=
  .all [fact residenceAtEntryId "Befund betrifft den gewöhnlichen Aufenthalt dieses Kindes oder die entsprechende vorgeburtliche Zuordnung"
      f.residenceBasisConcernsThisChild,
    fact residenceAtEntryId "Maßgeblicher gewöhnlicher Aufenthalt liegt bei Zugang im Inland"
      (match f.ordinaryResidenceAtEntry with
        | .domestic => .yes | .abroad => .no | .unknown => .unknown | .disputed => .disputed)]

def receivedWrittenApplication (f : Application) (t : Tick) : Guard :=
  .all [.check "Antragsteller, Kind und betroffenes Jugendamt sind bezeichnet"
      (!f.applicant.isEmpty && !f.child.isEmpty && !f.youthOffice.isEmpty),
    fact institutionId "Antrag wahrt die gesetzlich erforderliche Schriftform" f.madeInRequiredWriting,
    f.received.byCutoff receiptId "Antrag ist dem Jugendamt zugegangen" t,
    fact receiptId "Zugang gerade dieses Antrags beim Jugendamt ist rechtlich festgestellt" f.effectiveReceiptByThisYouthOffice]

def assistanceStartedFor (f : Application) (task : Task) (t : Tick) : Guard :=
  .all [receivedWrittenApplication f t,
    fact limitTasksId s!"Antrag umfasst die Aufgabe {task.label}" (f.requested.forTask task),
    domesticResidenceRequirement f,
    match f.received.time with
    | some receivedAt => .all [eligibleApplicantForTask f.qualifications task receivedAt,
        filingMethodPermitted f.qualifications f.method]
    | none => fact receiptId "Zeitpunkt des rechtlich maßgeblichen Zugangs ist bestimmt" .unknown]

structure RelatedEvent where
  occurs : Event := {}
  affectsThisAssistance : Evidence := .unknown
  deriving Repr

structure Withdrawal where
  received : Event := {}
  writingValid : Evidence := .unknown
  legallyFromTheOriginalApplicant : Evidence := .unknown
  effectiveReceiptByYouthOffice : Evidence := .unknown
  tasks : TaskSelection := {}
  deriving Repr

structure EligibilityChange where
  identifiedTime : RelatedEvent := {}
  subsequentFacts : ApplicantQualifications := {}
  allAlternativesForThisApplicantChecked : Evidence := .unknown
  deriving Repr

structure EndFacts where
  withdrawal : Withdrawal := {}
  laterEligibility : EligibilityChange := {}
  applicantDied : RelatedEvent := {}
  childDied : RelatedEvent := {}
  childReachedMajority : RelatedEvent := {}
  relevantHabitualResidenceEstablishedAbroad : RelatedEvent := {}
  paternityTaskLegallyConcluded : RelatedEvent := {}
  maintenanceTaskLegallyConcluded : RelatedEvent := {}
  deriving Repr

structure Assistance where
  application : Application
  birth : Event := {}
  ending : EndFacts := {}
  deriving Repr

def birthTimelineFitsReceipt (f : Assistance) : Guard :=
  let contradicts := fact prenatalReceiptId "Geburtsbefund und eingegebene Lebensphase bei Zugang widersprechen sich" .disputed
  match f.birth.occurred with
  | .yes =>
    match f.application.received.time, f.birth.time with
    | some receivedAt, some birthAt =>
      match f.application.qualifications.stage with
      | .beforeBirth => if receivedAt < birthAt then .top else contradicts
      | .minor | .adult | .deceased => if birthAt ≤ receivedAt then .top else contradicts
      | .unknown | .disputed => .top
    | _, _ => .top
  | .no =>
    match f.application.qualifications.stage with
    | .minor | .adult | .deceased => contradicts
    | _ => .top
  | .disputed => fact prenatalReceiptId "Geburtsbefund ist widersprüchlich" .disputed
  | .unknown => .top

def assistanceEstablishedFor (f : Assistance) (task : Task) (t : Tick) : Guard :=
  .all [assistanceStartedFor f.application task t, birthTimelineFitsReceipt f]

private def afterStart (f : Application) (e : Event) (source : String) : Guard :=
  match f.received.time, e.time with
  | some start, some finish => .check "Beendigungstatbestand trat bei oder nach dem ursprünglichen Zugang ein" (start ≤ finish)
  | _, _ => fact source "Ursprünglicher Zugang und Beendigungstatbestand sind zeitlich zugeordnet" .unknown

private def relatedEndEventAt (f : Assistance) (e : RelatedEvent) (source label : String) (t : Tick) : Guard :=
  .all [e.occurs.byCutoff source label t, fact source "Beendigungstatbestand betrifft diese konkrete Beistandschaft"
      e.affectsThisAssistance, afterStart f.application e.occurs source]

def writtenTerminationFor (f : Assistance) (task : Task) (t : Tick) : Guard :=
  let request := f.ending.withdrawal
  .all [fact withdrawalId "Beendigungsverlangen ist dem ursprünglichen Antragsteller rechtlich zuzurechnen"
      request.legallyFromTheOriginalApplicant,
    fact withdrawalId "Das Beendigungsverlangen ist schriftlich erfolgt" request.writingValid,
    fact partialWithdrawalId s!"Beendigungsverlangen erfasst die Aufgabe {task.label}" (request.tasks.forTask task),
    request.received.byCutoff partialWithdrawalId "Das Beendigungsverlangen ist dem Jugendamt zugegangen" t,
    fact partialWithdrawalId "Das Beendigungsverlangen ist im Rechtssinne gerade dem Jugendamt zugegangen"
      request.effectiveReceiptByYouthOffice,
    afterStart f.application request.received withdrawalId]

def statutoryEligibilityLostFor (f : Assistance) (task : Task) (t : Tick) : Guard :=
  let change := f.ending.laterEligibility
  .all [relatedEndEventAt f change.identifiedTime lossOfEligibilityId "Zeitpunkt, auf den sich die Beurteilung des Wegfalls der Antragsvoraussetzungen bezieht" t,
    fact lossOfEligibilityId "Alle rechtlich in Betracht kommenden Berechtigungsgründe desselben Antragstellers wurden in diesem Umfang geprüft"
      change.allAlternativesForThisApplicantChecked,
    fact lossOfEligibilityId "Der spätere Berechtigungsbefund betrifft weiterhin denselben Antragsteller und dasselbe Kind"
      change.subsequentFacts.localFactsConcernThisApplicantAndChild,
    match change.identifiedTime.occurs.time with
    | some assessedAt => .deny (eligibleApplicantForTask change.subsequentFacts task assessedAt)
    | none => fact lossOfEligibilityId "Maßgeblicher Zeitpunkt des Wegfalls der letzten Antragsvoraussetzung ist bestimmt" .unknown]

def applicantDeathEndsBasis (f : Assistance) (t : Tick) : Guard :=
  relatedEndEventAt f f.ending.applicantDied lossOfEligibilityId "Ursprünglicher Antragsteller ist gestorben" t

def foreignResidenceEndsAssistance (f : Assistance) (t : Tick) : Guard :=
  relatedEndEventAt f f.ending.relevantHabitualResidenceEstablishedAbroad foreignResidenceExitId
    "Maßgeblicher gewöhnlicher Aufenthalt wurde im Ausland begründet" t

def prenatalForeignResidenceEndsAssistance (f : Assistance) (t : Tick) : Guard :=
  .all [childStageIs f.application.qualifications.stage .beforeBirth residenceBeforeBirthId
      "Beistandschaft trat vor der Geburt ein",
    foreignResidenceEndsAssistance f t,
    match f.ending.relevantHabitualResidenceEstablishedAbroad.occurs.time with
    | some movedAt => .deny (f.birth.byCutoff residenceBeforeBirthId "Kind war bei Begründung des Auslandsaufenthalts bereits geboren" movedAt)
    | none => fact residenceBeforeBirthId "Zeitpunkt der Begründung des Auslandsaufenthalts ist bestimmt" .unknown]

def childDeathEndsAssistance (f : Assistance) (t : Tick) : Guard :=
  relatedEndEventAt f f.ending.childDied custodianshipAnalogyId "Das Kind ist gestorben" t

def majorityEndsAssistance (f : Assistance) (t : Tick) : Guard :=
  relatedEndEventAt f f.ending.childReachedMajority custodianshipAnalogyId "Minderjährigkeit des Kindes endete" t

private def taskCompletion (f : Assistance) : Task → RelatedEvent
  | .paternity => f.ending.paternityTaskLegallyConcluded
  | .maintenance => f.ending.maintenanceTaskLegallyConcluded

def completedTaskEndsAssistance (f : Assistance) (task : Task) (t : Tick) : Guard :=
  relatedEndEventAt f (taskCompletion f task) custodianshipAnalogyId
    "Der übertragene Einzelaufgabenkreis ist rechtlich erledigt" t

def aGroundForEnding (f : Assistance) (task : Task) (t : Tick) : Guard :=
  .any [writtenTerminationFor f task t, statutoryEligibilityLostFor f task t, applicantDeathEndsBasis f t,
    foreignResidenceEndsAssistance f t, childDeathEndsAssistance f t, majorityEndsAssistance f t,
    completedTaskEndsAssistance f task t]

def assistanceActiveFor (f : Assistance) (task : Task) (t : Tick) : Guard :=
  .all [assistanceEstablishedFor f task t, .deny (aGroundForEnding f task t)]

inductive TaskAction where
  | pursuePaternityAscertainment | assertMaintenance | disposeOfMaintenance | satisfyPaidCarer | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

def TaskAction.task : TaskAction → Option Task
  | .pursuePaternityAscertainment => some .paternity
  | .assertMaintenance | .disposeOfMaintenance | .satisfyPaidCarer => some .maintenance
  | _ => none

structure Delegation where
  occurred : Event := {}
  sameYouthOfficeAndEmployee : Evidence := .unknown
  sameChildAndAssistance : Evidence := .unknown
  tasks : TaskSelection := {}
  stillInForceForEmployee : Evidence := .unknown
  deriving Repr

def delegatedEmployeeAuthority (f : Assistance) (d : Delegation) (a : TaskAction) (t : Tick) : Guard :=
  match a.task with
  | some task => .all [assistanceActiveFor f task t,
      d.occurred.byCutoff custodianshipAnalogyId "Wirksame Übertragung der Ausübung dieser Aufgabe auf einen Bediensteten liegt vor" t,
      fact custodianshipAnalogyId "Übertragung betrifft das konkret zuständige Jugendamt und den bezeichneten Bediensteten"
        d.sameYouthOfficeAndEmployee,
      fact custodianshipAnalogyId "Übertragung betrifft genau dieses Kind und die konkret bezeichnete Beistandschaft"
        d.sameChildAndAssistance,
      fact custodianshipAnalogyId "Der Delegationsumfang umfasst diesen Aufgabenkreis" (d.tasks.forTask task),
      fact custodianshipAnalogyId "Übertragung gilt zum maßgeblichen Zeitpunkt für diese Person fort" d.stillInForceForEmployee]
  | none => fact custodianshipAnalogyId "Handlung ist als gesetzlich bezeichnete Beistandsaufgabe zugeordnet"
      (match a with | .unknown => .unknown | .disputed => .disputed | _ => .no)

structure PaidCarerPayment where
  childIsInPaidCareOfThisThirdParty : Evidence := .unknown
  receivedMaintenance : RelatedEvent := {}
  receiptWasPaymentByThisMaintenanceDebtor : Evidence := .unknown
  balanceOfThisMaintenanceInCents : Option Nat := none
  paymentToCarerInCents : Option Nat := none
  deriving Repr

def canSatisfyPaidCarer (f : Assistance) (p : PaidCarerPayment) (t : Tick) : Guard :=
  .all [assistanceActiveFor f .maintenance t,
    fact reimburseCarerId "Genau diese dritte Person betreut das Kind entgeltlich" p.childIsInPaidCareOfThisThirdParty,
    p.receivedMaintenance.occurs.byCutoff reimburseCarerId "Die konkrete Unterhaltsleistung ist eingegangen" t,
    fact reimburseCarerId "Unterhaltsleistung ist diesem Kind und Aufgabenkreis zugeordnet"
      p.receivedMaintenance.affectsThisAssistance,
    fact reimburseCarerId "Unterhaltspflichtiger hat diese Leistung erbracht"
      p.receiptWasPaymentByThisMaintenanceDebtor,
    match p.balanceOfThisMaintenanceInCents, p.paymentToCarerInCents with
    | some received, some payment => .check "Zahlung an den Dritten wird aus der konkret erhaltenen Unterhaltsleistung bestritten"
        (0 < payment && payment ≤ received)
    | _, _ => fact reimburseCarerId "Erhaltener Anspruchsbetrag und konkret erwogene Zahlung an den Dritten sind geprüft" .unknown]

inductive CourtMatter where
  | parentage | maintenance | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ProceduralRepresentation where
  matter : CourtMatter := .unknown
  legallyRepresentedByThisYouthOfficeAsAssistant : Evidence := .unknown
  representationStarted : Event := {}
  representationCurrent : Evidence := .unknown
  parentWhoseRepresentationIsExaminedHasCustody : Evidence := .unknown
  deriving Repr

def familyCourtProceduralBar (f : Assistance) (p : ProceduralRepresentation) (t : Tick) : Guard :=
  let whileInOffice (task : Task) : Guard := .all [assistanceActiveFor f task t,
    match p.representationStarted.time with
    | some startedAt => assistanceActiveFor f task startedAt
    | none => fact parentalCustodyRetainedId "Beginn der tatsächlichen Vertretung in diesem Verfahren ist bestimmt" .unknown]
  .all [fact parentalCustodyRetainedId "Konkrete Verfahrensvertretung als Beistand durch gerade dieses Jugendamt ist festgestellt"
      p.legallyRepresentedByThisYouthOfficeAsAssistant,
    p.representationStarted.byCutoff parentalCustodyRetainedId "Verfahrensvertretung hat begonnen" t,
    fact parentalCustodyRetainedId "Das Kind wird in diesem Verfahren weiterhin durch das Jugendamt als Beistand vertreten"
      p.representationCurrent,
    fact parentalCustodyRetainedId "Betrachteter Elternteil hat für das Kind die elterliche Sorge"
      p.parentWhoseRepresentationIsExaminedHasCustody,
    match p.matter with
    | .parentage => whileInOffice .paternity
    | .maintenance => whileInOffice .maintenance
    | .other => .bottom
    | .unknown => fact parentalCustodyRetainedId "Es ist offen, ob das Verfahren § 173 oder § 234 FamFG betrifft" .unknown
    | .disputed => fact parentalCustodyRetainedId "Verfahrensart im Sinne von §§ 173 oder 234 FamFG ist widersprüchlich beurteilt" .disputed]

inductive CustodianshipQuestion where
  | regulationOfConductAndRepresentation | terminationOfSpecificAffair | familyCourtSupervision | accounting | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CustodianshipAnalogyFacts where
  question : CustodianshipQuestion := .unknown
  ruleAppliesCorrespondinglyInThisScope : Evidence := .unknown
  deriving Repr

def namedAnalogyException (f : CustodianshipAnalogyFacts) : Guard :=
  fact custodianshipAnalogyId "Betroffen ist eine Pflegschaftsregel zur Aufsicht durch das Familiengericht oder zur Rechnungslegung"
    (match f.question with
      | .familyCourtSupervision | .accounting => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def applyCustodianshipRuleCorrespondingly (f : Assistance) (task : Task) (a : CustodianshipAnalogyFacts) (t : Tick) : Guard :=
  .all [assistanceActiveFor f task t, .deny (namedAnalogyException a),
    fact custodianshipAnalogyId "Diese Vorschrift der Pflegschaft für Minderjährige passt sinngemäß auf den bezeichneten Aufgabenkreis"
      a.ruleAppliesCorrespondinglyInThisScope]

def representativeApplicationExcluded (a : ApplicantQualifications) (f : FilingMethod) : Guard :=
  .all [.any [actorIs f .anotherRepresentative noProxyId "Eine andere Person stellt den Antrag als Vertreter",
      actorIs f .legalRepresentativeOfMother noProxyId "Der Antrag wurde in gesetzlicher Vertretung abgegeben"],
    .deny (incapableMotherRepresentativeApplication a f)]

theorem effectiveWithdrawalPrecludesContinuation (f : Assistance) (task : Task) (t : Tick)
    (withdrawal : (writtenTerminationFor f task t).Holds true) :
    (assistanceActiveFor f task t).Holds false := Or.inr (Or.inl withdrawal)

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

private def applicantBasisAtReceipt (f : Assistance) (basisAt : Tick → Guard) : Guard :=
  .all [birthTimelineFitsReceipt f,
    fact institutionId "Die Berechtigungsbefunde betreffen genau den angegebenen Antragsteller und dieses Kind"
      f.application.qualifications.localFactsConcernThisApplicantAndChild,
    match f.application.received.time with
    | some receivedAt => basisAt receivedAt
    | none => fact receiptId "Zeitpunkt des rechtlich maßgeblichen Zugangs ist bestimmt" .unknown]

def applicationBranches (s : String) (f : Assistance) (task : Task) (t : Tick) : List (Branch String) :=
  let a := f.application
  let q := a.qualifications
  let method := a.method
  let started := assistanceEstablishedFor f task t
  let phaseAware := fun (guard : Guard) => Guard.all [birthTimelineFitsReceipt f, guard]
  let prenatal := phaseAware (childStageIs q.stage .beforeBirth prenatalReceiptId "Zugang und Antragseinordnung betreffen den Zeitraum vor der Geburt")
  [branch s "youth-office-became-assistant" [institutionId, receiptId]
      "Das Jugendamt erlangt die Beistandschaft für den bezeichneten Aufgabenkreis mit wirksamem Zugang"
      started a.received.time,
    branch s "admissible-before-birth" [prenatalReceiptId]
      "Das Jugendamt wurde aufgrund des vorgeburtlichen Antrags ab der ausgewiesenen Zugangszeit Beistand"
      (.all [started, prenatal]) a.received.time,
    branch s "partial-task-assignment" [limitTasksId]
      "Der wirksame Antrag ist auf den bezeichneten Aufgabenkreis beschränkt"
      (.all [started, absent limitTasksId s!"Auch die Aufgabe {task.other.label} ist beantragt" (a.requested.forTask task.other)]),
    branch s "eligible-sole-parent" [soleParentId]
      "Antragsberechtigung folgt aus Alleinsorge für die beantragte Aufgabe oder deren rechtlicher Zuordnung bei hypothetischer Geburt"
      (applicantBasisAtReceipt f (fun _ => soleSorgeApplicationBasis q task)),
    branch s "eligible-parent-with-joint-custody-and-care" [jointParentId]
      "Antragsberechtigung folgt aus gemeinsamer Sorge und Obhut über das Kind"
      (applicantBasisAtReceipt f (fun _ => jointSorgeApplicationBasis q task)),
    branch s "eligible-volunteer-guardian" [volunteerGuardianId]
      "Der amtierende ehrenamtliche Vormund ist antragsberechtigt"
      (applicantBasisAtReceipt f (fun _ => volunteerGuardianApplicationBasis q)),
    branch s "eligible-foster-carer-from-transferred-custody" [fosterCarerId]
      "Die Pflegeperson ist aufgrund der gerichtlich übertragenen Sorge für diesen Aufgabenkreis antragsberechtigt"
      (applicantBasisAtReceipt f (fun receivedAt => fosterCarerApplicationBasis q task receivedAt)),
    branch s "application-through-representative-barred" [noProxyId]
      "Die vorliegende Antragstellung durch einen Vertreter unterliegt dem gesetzlichen Ausschluss"
      (phaseAware (representativeApplicationExcluded q method)),
    branch s "eligible-expectant-mother-if-child-would-have-guardian" [expectantWardId]
      "Die werdende Mutter darf bei hypothetischer Vormundschaft die Beistandschaft beantragen"
      (applicantBasisAtReceipt f (fun _ => expectantWardApplicationBasis q)),
    branch s "limited-expectant-mother-files-personally" [expectantLimitedId]
      "Die beschränkt geschäftsfähige werdende Mutter darf den Antrag persönlich ohne Zustimmung des gesetzlichen Vertreters stellen"
      (phaseAware (limitedMotherPersonalApplication q method)),
    branch s "incapable-expectant-mother-requires-legal-representative" [expectantIncapableId]
      "Für die geschäftsunfähige werdende Mutter hat die rechtlich befugte gesetzliche Vertretung gehandelt"
      (phaseAware (incapableMotherRepresentativeApplication q method)),
    branch s "domestic-residence-at-entry" [residenceAtEntryId]
      "Maßgeblicher gewöhnlicher Aufenthalt im Inland ist für den Eintritt belegt"
      (domesticResidenceRequirement a),
    branch s "prenatal-residence-assessment" [residenceBeforeBirthId]
      "Die Voraussetzung des gewöhnlichen Aufenthalts wurde für den vorgeburtlichen Fall entsprechend geprüft"
      (.all [prenatal, domesticResidenceRequirement a]),
    branch s "youth-office-territorial-competence" [institutionId]
      "Örtliche Zuständigkeit des konkret bezeichneten Jugendamts nach § 87c Absatz 5 SGB VIII ist gesondert festgestellt"
      (fact institutionId "Örtliche Zuständigkeit des Jugendamts für diesen Antrag" a.territorialCompetenceUnder87cEstablished),
    branch s "birth-observed" [prenatalReceiptId] "Die Geburt ist als eigenes Ereignis festgestellt"
      (f.birth.byCutoff prenatalReceiptId "Kind wurde geboren" t) f.birth.time]

def transitionBranches (s : String) (f : Assistance) (task : Task) (t : Tick) : List (Branch String) :=
  let started := assistanceEstablishedFor f task t
  let complete := taskCompletion f task
  let event := f.ending.withdrawal.received
  let afterward id sources outcome g eventAt := branch s id sources outcome (.all [started, g]) eventAt
  [afterward "written-withdrawal-for-this-task" [withdrawalId, partialWithdrawalId]
      "Das schriftliche Verlangen beendet die Beistandschaft für diesen Aufgabenkreis mit Zugang"
      (writtenTerminationFor f task t) event.time,
    afterward "partial-written-withdrawal" [partialWithdrawalId]
      "Der eingegangene Beendigungsantrag ist auf diesen Aufgabenkreis beschränkt"
      (.all [writtenTerminationFor f task t,
        absent partialWithdrawalId s!"Beendigungsantrag umfasst auch {task.other.label}"
          (f.ending.withdrawal.tasks.forTask task.other)]) event.time,
    afterward "no-remaining-applicant-eligibility" [lossOfEligibilityId]
      "Der Antragsteller hat die letzte Antragsvoraussetzung in diesem Aufgabenkreis verloren"
      (statutoryEligibilityLostFor f task t) f.ending.laterEligibility.identifiedTime.occurs.time,
    afterward "applicant-death-ends-basis" [lossOfEligibilityId]
      "Tod des ursprünglichen Antragstellers beendet die Antragsgrundlage in diesem Aufgabenkreis"
      (applicantDeathEndsBasis f t) f.ending.applicantDied.occurs.time,
    afterward "foreign-residence-ends-assistance" [foreignResidenceExitId]
      "Seit Begründung des maßgeblichen gewöhnlichen Aufenthalts im Ausland ist die Beistandschaft beendet"
      (foreignResidenceEndsAssistance f t) f.ending.relevantHabitualResidenceEstablishedAbroad.occurs.time,
    afterward "prenatal-foreign-residence-ends-assistance" [foreignResidenceExitId, residenceBeforeBirthId]
      "Die entsprechende Aufenthaltsregel hat die Beistandschaft bereits vor der Geburt beendet"
      (prenatalForeignResidenceEndsAssistance f t) f.ending.relevantHabitualResidenceEstablishedAbroad.occurs.time,
    afterward "child-death-ends-assistance" [custodianshipAnalogyId]
      "Der Tod des Kindes ist für die Beistandschaft ein Beendigungstatbestand"
      (childDeathEndsAssistance f t) f.ending.childDied.occurs.time,
    afterward "majority-ends-assistance" [custodianshipAnalogyId]
      "Der Eintritt der Volljährigkeit ist für diesen Aufgabenkreis ein Beendigungstatbestand"
      (majorityEndsAssistance f t) f.ending.childReachedMajority.occurs.time,
    afterward "legal-completion-of-specific-task" [custodianshipAnalogyId]
      "Die rechtlich festgestellte Erledigung der Aufgabe steht der weiteren Beistandschaft hierfür entgegen"
      (completedTaskEndsAssistance f task t) complete.occurs.time,
    branch s "assistance-currently-active" [institutionId, lossOfEligibilityId, foreignResidenceExitId]
      "Beistandschaft besteht für diese Aufgabe zum ausgewiesenen Bezugszeitpunkt"
      (assistanceActiveFor f task t)]

def taskBranches (s : String) (f : Assistance) (task : Task) (payment : PaidCarerPayment) (t : Tick) : List (Branch String) :=
  match task with
  | .paternity => [branch s "office-pursues-ascertainment" [paternityId]
      "Die Feststellung der Vaterschaft gehört zu den wirksam übertragenen Aufgaben des Beistands"
      (assistanceActiveFor f .paternity t)]
  | .maintenance =>
    [branch s "office-asserts-maintenance" [supportClaimId]
        "Das Jugendamt als Beistand ist für die Geltendmachung der Unterhaltsansprüche zuständig"
        (assistanceActiveFor f .maintenance t),
      branch s "office-disposes-of-maintenance" [supportDispositionId]
        "Das Jugendamt als Beistand kann über Unterhaltsansprüche im gesetzlich erfassten Aufgabenkreis verfügen"
        (assistanceActiveFor f .maintenance t),
      branch s "office-can-pay-third-party-carer" [reimburseCarerId]
        "Das Jugendamt darf den entgeltlich betreuenden Dritten aus der festgestellten Unterhaltsleistung befriedigen"
        (canSatisfyPaidCarer f payment t)]

def exerciseBranches (s : String) (f : Assistance) (task : Task) (representative : ProceduralRepresentation)
    (d : Delegation) (analogy : CustodianshipAnalogyFacts) (t : Tick) : List (Branch String) :=
  let active := assistanceActiveFor f task t
  let action := match task with | .paternity => .pursuePaternityAscertainment | .maintenance => .assertMaintenance
  let proceedingMatchesTask := fact parentalCustodyRetainedId "Konkrete gerichtliche Verfahrensart betrifft diesen Aufgabenkreis"
    (match representative.matter with
      | .parentage => if task == .paternity then .yes else .no
      | .maintenance => if task == .maintenance then .yes else .no
      | .other => .no | .unknown => .unknown | .disputed => .disputed)
  [branch s "parental-custody-retained" [parentalCustodyRetainedId]
      "Die Beistandschaft als solche schränkt die elterliche Sorge nicht ein" active,
    branch s "parent-representation-barred-in-concrete-proceeding" [parentalCustodyRetainedId]
      "Tatsächliche gerichtliche Vertretung als Beistand schließt die Vertretung durch den sorgeberechtigten Elternteil in diesem Verfahren aus"
      (.all [proceedingMatchesTask, familyCourtProceduralBar f representative t]) representative.representationStarted.time,
    branch s "employee-delegated-task-authority" [custodianshipAnalogyId]
      "Der bezeichnete Bedienstete kann die ihm übertragene Aufgabe für das Kind ausüben"
      (delegatedEmployeeAuthority f d action t) d.occurred.time,
    branch s "corresponding-custodianship-rule-applies" [custodianshipAnalogyId]
      "Die konkret bezeichnete Vorschrift der Pflegschaft für Minderjährige gilt sinngemäß"
      (applyCustodianshipRuleCorrespondingly f task analogy t),
    branch s "custodianship-analogy-exception-applies" [custodianshipAnalogyId]
      "Die analoge Anwendung ist für die bezeichnete Aufsichts- oder Rechnungslegungsregel gesetzlich ausgeschlossen"
      (.all [active, namedAnalogyException analogy])]

private def noRelatedEvent : RelatedEvent := ⟨noEvent, .no⟩
private def relatedAt (t : Tick) : RelatedEvent := ⟨Event.known t, .yes⟩
private def bothTasks : TaskSelection := ⟨.yes, .yes⟩
private def paternityOnly : TaskSelection := ⟨.yes, .no⟩
private def maintenanceOnly : TaskSelection := ⟨.no, .yes⟩
private def noTasks : TaskSelection := ⟨.no, .no⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def noCare : TaskCustody := {
  hasSoleCustody := .no, wouldHaveSoleCustodyIfBorn := .no, sharedCustody := .no,
  fosterCustodyTransfer := { transferEffectiveAt := noEvent, transferIncludesMatter := .no } }
private def soleCare : TaskCustody := { noCare with hasSoleCustody := .yes }
private def nobodyEligible : ApplicantQualifications := {
  stage := .minor, localFactsConcernThisApplicantAndChild := .yes, parentOrWouldBeLegalParent := .no,
  isExpectantMother := .no, childInApplicantsCare := .no, honoraryGuardianOfChild := .no,
  sameFosterCarerOfChild := .no, wouldBeWardIfBorn := .no,
  paternityCustody := noCare, maintenanceCustody := noCare }
private def soleParent : ApplicantQualifications := {
  nobodyEligible with parentOrWouldBeLegalParent := .yes, paternityCustody := soleCare, maintenanceCustody := soleCare }
private def jointlyCaringParent : ApplicantQualifications := {
  soleParent with
  childInApplicantsCare := .yes, paternityCustody := { noCare with sharedCustody := .yes },
  maintenanceCustody := { noCare with sharedCustody := .yes } }
private def transferredCarer : ApplicantQualifications := {
  nobodyEligible with
  sameFosterCarerOfChild := .yes,
  paternityCustody := { noCare with fosterCustodyTransfer := {
    transferEffectiveAt := Event.known 6, transferIncludesMatter := .yes } } }
private def prospectiveMother : ApplicantQualifications := {
  nobodyEligible with
  stage := .beforeBirth, isExpectantMother := .yes, parentOrWouldBeLegalParent := .yes, wouldBeWardIfBorn := .yes }
private def personally : FilingMethod := { actor := .personally, personallyCanApplyInOrdinaryCase := .yes }
private def motherFiles : FilingMethod := { actor := .personally, capacityOfExpectantMother := .limited }
private def forMother : FilingMethod := {
  actor := .legalRepresentativeOfMother, capacityOfExpectantMother := .incapable,
  legallyAuthorizedRepresentativeOfThisMother := .yes }
private def filed : Application := {
  applicant := "Antragsteller A", child := "Kind K", youthOffice := "Jugendamt J", requested := bothTasks,
  qualifications := soleParent, method := personally, madeInRequiredWriting := .yes,
  received := Event.known 8, effectiveReceiptByThisYouthOffice := .yes,
  ordinaryResidenceAtEntry := .domestic, residenceBasisConcernsThisChild := .yes,
  territorialCompetenceUnder87cEstablished := .yes }
private def prenatalFiling : Application := {
  filed with
  requested := paternityOnly, qualifications := prospectiveMother, method := motherFiles }
private def noWithdrawal : Withdrawal := {
  received := noEvent, writingValid := .no, legallyFromTheOriginalApplicant := .no,
  effectiveReceiptByYouthOffice := .no, tasks := noTasks }
private def openAssistance : Assistance := {
  application := filed, birth := Event.known 1,
  ending := {
    withdrawal := noWithdrawal, laterEligibility := { identifiedTime := noRelatedEvent }, applicantDied := noRelatedEvent,
    childDied := noRelatedEvent, childReachedMajority := noRelatedEvent,
    relevantHabitualResidenceEstablishedAbroad := noRelatedEvent,
    paternityTaskLegallyConcluded := noRelatedEvent, maintenanceTaskLegallyConcluded := noRelatedEvent } }
private def prenatalAssistance : Assistance := { openAssistance with application := prenatalFiling, birth := Event.known 12 }
private def withdrawalPaternity : Withdrawal := {
  received := Event.known 16, writingValid := .yes, legallyFromTheOriginalApplicant := .yes,
  effectiveReceiptByYouthOffice := .yes, tasks := paternityOnly }
private def partialExit : Assistance := {
  openAssistance with ending := { openAssistance.ending with withdrawal := withdrawalPaternity } }
private def abroadLater : Assistance := {
  openAssistance with ending := { openAssistance.ending with relevantHabitualResidenceEstablishedAbroad := relatedAt 16 } }
private def eligibilityLater (facts : ApplicantQualifications) : Assistance := {
  openAssistance with ending := { openAssistance.ending with laterEligibility := {
    identifiedTime := relatedAt 16, subsequentFacts := facts, allAlternativesForThisApplicantChecked := .yes } } }
private def carerPayment : PaidCarerPayment := {
  childIsInPaidCareOfThisThirdParty := .yes, receivedMaintenance := relatedAt 14,
  receiptWasPaymentByThisMaintenanceDebtor := .yes,
  balanceOfThisMaintenanceInCents := some 12700, paymentToCarerInCents := some 12000 }
private def delegated : Delegation := {
  occurred := Event.known 12, sameYouthOfficeAndEmployee := .yes, sameChildAndAssistance := .yes,
  tasks := bothTasks, stillInForceForEmployee := .yes }
private def inMaintenanceCourt : ProceduralRepresentation := {
  matter := .maintenance, legallyRepresentedByThisYouthOfficeAsAssistant := .yes,
  representationStarted := Event.known 14, representationCurrent := .yes,
  parentWhoseRepresentationIsExaminedHasCustody := .yes }
private def inParentageCourt : ProceduralRepresentation := { inMaintenanceCourt with matter := .parentage }
private def scopedAnalogy : CustodianshipAnalogyFacts := ⟨.regulationOfConductAndRepresentation, .yes⟩

/-- Andere Lebensphasen und der Inhalt des Antrags wirken voneinander unabhängig. -/
theorem entryByReceiptAndScopeCases :
    (assistanceStartedFor filed .maintenance 7).established false = true ∧
    (assistanceStartedFor filed .maintenance 8).established = true ∧
    (assistanceStartedFor { filed with requested := paternityOnly } .paternity 8).established = true ∧
    (assistanceStartedFor { filed with requested := paternityOnly } .maintenance 8).established false = true ∧
    (assistanceStartedFor { filed with madeInRequiredWriting := .no } .paternity 8).established false = true ∧
    unresolved (assistanceStartedFor { filed with effectiveReceiptByThisYouthOffice := .unknown } .paternity 8) = true ∧
    (assistanceActiveFor prenatalAssistance .paternity 11).established = true ∧
    (assistanceActiveFor prenatalAssistance .paternity 12).established = true ∧
    unresolved (assistanceActiveFor { prenatalAssistance with birth := Event.known 5 } .paternity 12) = true ∧
    unresolved (assistanceEstablishedFor { openAssistance with birth := Event.known 10 } .maintenance 12) = true := by decide

theorem applicantEntitlementCases :
    (assistanceStartedFor { filed with qualifications := jointlyCaringParent } .maintenance 10).established = true ∧
    (assistanceStartedFor { filed with qualifications := { jointlyCaringParent with childInApplicantsCare := .no } }
      .maintenance 10).established false = true ∧
    (assistanceStartedFor { filed with qualifications := { nobodyEligible with honoraryGuardianOfChild := .yes } }
      .maintenance 10).established = true ∧
    (assistanceStartedFor { filed with qualifications := nobodyEligible } .maintenance 10).established false = true ∧
    (assistanceStartedFor { filed with qualifications := transferredCarer } .paternity 10).established = true ∧
    (assistanceStartedFor { filed with qualifications := transferredCarer } .maintenance 10).established false = true ∧
    (assistanceStartedFor { filed with qualifications := transferredCarer, received := Event.known 5 }
      .paternity 10).established false = true := by decide

theorem prenatalApplicationActorCases :
    (assistanceStartedFor prenatalFiling .paternity 8).established = true ∧
    (representativeApplicationExcluded prospectiveMother { motherFiles with actor := .anotherRepresentative }).established = true ∧
    (assistanceStartedFor { prenatalFiling with method := forMother } .paternity 8).established = true ∧
    (assistanceStartedFor { prenatalFiling with method := { forMother with actor := .personally } }
      .paternity 8).established false = true ∧
    (assistanceStartedFor { filed with method := { personally with actor := .anotherRepresentative } }
      .paternity 8).established false = true ∧
    (assistanceStartedFor { prenatalFiling with
      qualifications := { prospectiveMother with wouldBeWardIfBorn := .no, paternityCustody :=
        { noCare with wouldHaveSoleCustodyIfBorn := .yes } },
      method := { motherFiles with capacityOfExpectantMother := .capable } } .paternity 8).established = true := by decide

theorem residenceCases :
    (assistanceStartedFor { filed with ordinaryResidenceAtEntry := .abroad } .maintenance 8).established false = true ∧
    unresolved (assistanceStartedFor { filed with ordinaryResidenceAtEntry := .unknown } .maintenance 8) = true ∧
    (assistanceActiveFor abroadLater .maintenance 15).established = true ∧
    (assistanceActiveFor abroadLater .maintenance 16).established false = true ∧
    (prenatalForeignResidenceEndsAssistance { prenatalAssistance with ending := { prenatalAssistance.ending with
      relevantHabitualResidenceEstablishedAbroad := relatedAt 10 } } 10).established = true ∧
    (assistanceActiveFor { prenatalAssistance with ending := { prenatalAssistance.ending with
      relevantHabitualResidenceEstablishedAbroad := relatedAt 10 } } .paternity 10).established false = true := by decide

theorem withdrawalAndOtherEligibilityCases :
    (assistanceActiveFor partialExit .paternity 15).established = true ∧
    (assistanceActiveFor partialExit .paternity 16).established false = true ∧
    (assistanceActiveFor partialExit .maintenance 16).established = true ∧
    (writtenTerminationFor { partialExit with ending := { partialExit.ending with withdrawal :=
      { withdrawalPaternity with writingValid := .no } } } .paternity 16).established false = true ∧
    (assistanceActiveFor { prenatalAssistance with ending := { prenatalAssistance.ending with withdrawal :=
      { withdrawalPaternity with received := Event.known 10 } } } .paternity 10).established false = true ∧
    (assistanceActiveFor (eligibilityLater jointlyCaringParent) .paternity 16).established = true ∧
    (statutoryEligibilityLostFor (eligibilityLater nobodyEligible) .paternity 16).established = true ∧
    unresolved (assistanceActiveFor (eligibilityLater { nobodyEligible with honoraryGuardianOfChild := .unknown })
      .paternity 16) = true := by decide

theorem deathMajorityAndTaskCompletionCases :
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with applicantDied := relatedAt 17 } }
      .paternity 16).established = true ∧
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with applicantDied := relatedAt 17 } }
      .paternity 17).established false = true ∧
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with childDied := relatedAt 17 } }
      .paternity 17).established false = true ∧
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with childReachedMajority := relatedAt 17 } }
      .maintenance 17).established false = true ∧
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with paternityTaskLegallyConcluded := relatedAt 17 } }
      .paternity 17).established false = true ∧
    (assistanceActiveFor { openAssistance with ending := { openAssistance.ending with paternityTaskLegallyConcluded := relatedAt 17 } }
      .maintenance 17).established = true := by decide

theorem payThirdPartyFromReceivedMaintenanceCases :
    (canSatisfyPaidCarer openAssistance carerPayment 13).established false = true ∧
    (canSatisfyPaidCarer openAssistance carerPayment 14).established = true ∧
    (canSatisfyPaidCarer openAssistance { carerPayment with paymentToCarerInCents := some 12701 } 14).established false = true ∧
    (canSatisfyPaidCarer openAssistance { carerPayment with childIsInPaidCareOfThisThirdParty := .no } 14).established false = true ∧
    unresolved (canSatisfyPaidCarer openAssistance { carerPayment with balanceOfThisMaintenanceInCents := none } 14) = true := by decide

theorem officeDelegateAndCourtRepresentationCases :
    (assistanceActiveFor openAssistance .maintenance 11).established = true ∧
    (delegatedEmployeeAuthority openAssistance delegated .assertMaintenance 11).established false = true ∧
    (delegatedEmployeeAuthority openAssistance delegated .assertMaintenance 12).established = true ∧
    (delegatedEmployeeAuthority openAssistance { delegated with sameChildAndAssistance := .no }
      .assertMaintenance 12).established false = true ∧
    unresolved (delegatedEmployeeAuthority openAssistance { delegated with sameChildAndAssistance := .unknown }
      .assertMaintenance 12) = true ∧
    (delegatedEmployeeAuthority openAssistance { delegated with stillInForceForEmployee := .no }
      .assertMaintenance 18).established false = true ∧
    (familyCourtProceduralBar openAssistance inMaintenanceCourt 13).established false = true ∧
    (familyCourtProceduralBar openAssistance inMaintenanceCourt 14).established = true ∧
    (familyCourtProceduralBar openAssistance inParentageCourt 14).established = true ∧
    (familyCourtProceduralBar openAssistance { inParentageCourt with representationStarted := Event.known 7 }
      14).established false = true ∧
    (familyCourtProceduralBar openAssistance { inMaintenanceCourt with matter := .other } 14).established false = true ∧
    (familyCourtProceduralBar partialExit inParentageCourt 16).established false = true := by decide

theorem correspondingCustodianshipScopeCases :
    (applyCustodianshipRuleCorrespondingly openAssistance .paternity scopedAnalogy 20).established = true ∧
    (applyCustodianshipRuleCorrespondingly openAssistance .paternity
      { scopedAnalogy with question := .familyCourtSupervision } 20).established false = true ∧
    (applyCustodianshipRuleCorrespondingly openAssistance .paternity
      { scopedAnalogy with question := .accounting } 20).established false = true := by decide

private def exampleCase (id description : String) (findings : List (Branch String)) (t : Tick) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  { id := "BEISTAND-" ++ id, description, findings, asOf := some t, premises,
    issues := ((premises.filter (·.evidence == .disputed)).map (·.label)).eraseDups }

private def caseOf (id description : String) (f : Assistance) (task : Task) (t : Tick := 20)
    (payment : PaidCarerPayment := {}) (representative : ProceduralRepresentation := {})
    (delegation : Delegation := {}) (analogy : CustodianshipAnalogyFacts := {}) : PackageCase :=
  let subject := s!"{f.application.child} · {task.label}"
  exampleCase id description (applicationBranches subject f task t ++ transitionBranches subject f task t ++
    taskBranches subject f task payment t ++ exerciseBranches subject f task representative delegation analogy t) t

private def setApplication (a : Application) : Assistance := { openAssistance with application := a }

def package : Package := {
  id := "youth-office-assistance", title := "Aufgaben, Eintritt und Ende der Beistandschaft nach §§ 1712–1717 BGB", cases := [
    caseOf "ENTRY-PRE-RECEIPT" "Der schriftliche Antrag eines allein sorgeberechtigten Elternteils wird bei t8 zugestellt. Prüfung bei t7."
      openAssistance .maintenance 7,
    caseOf "ENTRY-ON-RECEIPT" "Der Antrag in Schriftform geht dem Jugendamt bei t8 wirksam zu. Der Antrag umfasst beide Aufgaben."
      openAssistance .maintenance 8,
    caseOf "PATERNITY-TASK-ONLY" "Schriftlicher Antrag ist allein auf die Feststellung der Vaterschaft beschränkt."
      (setApplication { filed with requested := paternityOnly }) .paternity,
    caseOf "SCOPE-EXCLUDES-CLAIMS" "Antrag nennt ausschließlich Feststellung der Vaterschaft. Der hier betrachtete Unterhaltsaufgabenkreis wurde ausdrücklich nicht beantragt."
      (setApplication { filed with requested := paternityOnly }) .maintenance,
    caseOf "ENTRY-NO-WRITING" "Der Zugang ist festgestellt. Das Schriftformerfordernis ist ausdrücklich nicht erfüllt."
      (setApplication { filed with madeInRequiredWriting := .no }) .paternity,
    caseOf "ENTRY-RECEIPT-OPEN" "Ob das Schreiben dem Jugendamt im Rechtssinne zugegangen ist, bleibt offen."
      (setApplication { filed with effectiveReceiptByThisYouthOffice := .unknown }) .paternity,
    caseOf "JOINT-PARENT-ACTUAL-CARE" "Gemeinsame elterliche Sorge und Obhut über das Kind beim Antragsteller sind festgestellt."
      (setApplication { filed with qualifications := jointlyCaringParent }) .maintenance,
    caseOf "JOINT-PARENT-OUTSIDE-ACTUAL-CARE" "Das Kind befindet sich ausdrücklich nicht in der Obhut des gemeinsam sorgeberechtigten Antragstellers."
      (setApplication { filed with qualifications := { jointlyCaringParent with childInApplicantsCare := .no } }) .maintenance,
    caseOf "HONORARY-GUARDIAN" "Der rechtlich bestellte und amtierende ehrenamtliche Vormund stellt den Antrag selbst."
      (setApplication { filed with qualifications := { nobodyEligible with honoraryGuardianOfChild := .yes } }) .maintenance,
    caseOf "PROFESSIONAL-GUARDIAN" "Ein berufsmäßiger Vormund handelt. Eine ehrenamtliche Vormundschaft oder eine andere gesetzlich bezeichnete Antragsrolle ist ausgeschlossen."
      (setApplication { filed with qualifications := nobodyEligible }) .maintenance,
    caseOf "FOSTER-CARE-TRANSFER" "Gerichtliche Übertragung auf die Pflegeperson nach § 1630 Abs. 3 gilt für den Aufgabenbereich Vaterschaft ab t6. Zugang des Antrags erfolgt t8."
      (setApplication { filed with qualifications := transferredCarer }) .paternity,
    caseOf "FOSTER-CARE-TRANSFER-LATER-THAN-RECEIPT" "Beim Zugang t5 liegt die Übertragung aus t6 noch nicht vor. Geprüft wird die Wirkung dieses Antrags."
      (setApplication { filed with qualifications := transferredCarer, received := Event.known 5 }) .paternity,
    caseOf "FOSTER-CARE-OUTSIDE-TRANSFER" "Die Pflegeperson hat eine rechtliche Übertragung für den Aufgabenkreis Vaterschaft. Der betrachtete Unterhaltsaufgabenkreis bleibt außerhalb der übertragenen Sorge."
      (setApplication { filed with qualifications := transferredCarer }) .maintenance,
    caseOf "ORDINARY-REPRESENTATIVE" "Der Elternteil hätte die sachliche Antragsberechtigung. Eine andere Person stellt den Antrag in Vertretung."
      (setApplication { filed with method := { personally with actor := .anotherRepresentative } }) .paternity,
    caseOf "PRENATAL-LIMITED-MOTHER-PERSONALLY" "Das Kind würde nach der Geburt unter Vormundschaft stehen. Die beschränkt geschäftsfähige werdende Mutter stellt den schriftlichen Antrag selbst."
      prenatalAssistance .paternity 8,
    caseOf "PRENATAL-LIMITED-MOTHER-REPRESENTED" "Beschränkt geschäftsfähige werdende Mutter lässt den Antrag durch eine andere Person stellen."
      { prenatalAssistance with application := { prenatalFiling with method := { motherFiles with actor := .anotherRepresentative } } } .paternity,
    caseOf "PRENATAL-INCAPABLE-MOTHER-REPRESENTED" "Der rechtlich befugte gesetzliche Vertreter stellt den Antrag für die geschäftsunfähige werdende Mutter."
      { prenatalAssistance with application := { prenatalFiling with method := forMother } } .paternity,
    caseOf "PRENATAL-INCAPABLE-MOTHER-ALONE" "Die werdende Mutter ist geschäftsunfähig und hat den Antrag selbst gestellt."
      { prenatalAssistance with application := { prenatalFiling with method := { forMother with actor := .personally } } } .paternity,
    caseOf "PRENATAL-HYPOTHETICAL-SOLE-CUSTODY" "Die geschäftsfähige werdende Mutter hätte nach der Geburt die Alleinsorge für die beantragte Aufgabe. Hypothetische Vormundschaft ist verneint."
      { prenatalAssistance with application := { prenatalFiling with
        qualifications := { prospectiveMother with
          wouldBeWardIfBorn := .no,
          paternityCustody := { noCare with wouldHaveSoleCustodyIfBorn := .yes } },
        method := { motherFiles with capacityOfExpectantMother := .capable } } } .paternity 8,
    caseOf "PRENATAL-BIRTH-AT-TWELVE" "Der vorgeburtliche Antrag war bei t8 wirksam. Die Geburt bei t12 ist als eigenes Ereignis festgestellt."
      prenatalAssistance .paternity 12,
    caseOf "BIRTH-AND-STAGE-DISAGREE" "Die eingetragene Geburt liegt bei t5. Für den Antragszugang bei t8 wird gleichzeitig eine vorgeburtliche Lebensphase behauptet."
      { prenatalAssistance with birth := Event.known 5 } .paternity 12,
    caseOf "DOMESTIC-RESIDENCE-OPEN" "Gewöhnlicher Aufenthalt des Kindes bei Zugang ist offen."
      (setApplication { filed with ordinaryResidenceAtEntry := .unknown }) .maintenance,
    caseOf "FOREIGN-RESIDENCE-AT-ENTRY" "Der gewöhnliche Aufenthalt des Kindes liegt bei Zugang im Ausland."
      (setApplication { filed with ordinaryResidenceAtEntry := .abroad }) .maintenance,
    caseOf "FOREIGN-RESIDENCE-LATER" "Für dieses Kind wird erst bei t16 gewöhnlicher Aufenthalt im Ausland begründet."
      abroadLater .maintenance 16,
    caseOf "PRENATAL-FOREIGN-RESIDENCE-LATER" "Die vorgeburtlich entsprechend maßgebliche Begründung eines gewöhnlichen Aufenthalts im Ausland wird ab t10 festgestellt."
      { prenatalAssistance with ending := { prenatalAssistance.ending with relevantHabitualResidenceEstablishedAbroad := relatedAt 10 } }
      .paternity 10,
    caseOf "WITHDRAWAL-BEFORE-RECEIPT" "Schriftliches Teilverlangen des ursprünglichen Antragstellers geht bei t16 zu. Prüfzeitpunkt liegt bei t15."
      partialExit .paternity 15,
    caseOf "PRENATAL-WITHDRAWAL" "Nach vorgeburtlichem Eintritt bei t8 geht bei t10 ein schriftliches Beendigungsverlangen wirksam zu. Die Geburt ist für t12 belegt."
      { prenatalAssistance with ending := { prenatalAssistance.ending with withdrawal :=
        { withdrawalPaternity with received := Event.known 10 } } } .paternity 10,
    caseOf "WITHDRAWAL-LIMITED-TO-PATERNITY" "Der Zugang des schriftlichen Verlangens bei t16 ist für die Aufgabe Vaterschaft wirksam."
      partialExit .paternity 16,
    caseOf "OTHER-TASK-REMAINS-AFTER-WITHDRAWAL" "Das Beendigungsverlangen umfasst nur die Feststellung der Vaterschaft. Unterhalt bleibt außerhalb seines Wirkungsumfangs."
      partialExit .maintenance 16,
    caseOf "WITHDRAWAL-ALL-TASKS" "Ursprünglicher Antragsteller verlangt die Beendigung für beide Aufgaben schriftlich. Erklärung geht dem Jugendamt bei t16 wirksam zu."
      { partialExit with ending := { partialExit.ending with withdrawal := { withdrawalPaternity with tasks := bothTasks } } }
      .maintenance 16,
    caseOf "WITHDRAWAL-ORAL-ONLY" "Ursprünglicher Antragsteller äußert das Beendigungsverlangen mündlich. Schriftform ist ausdrücklich nicht erfüllt."
      { partialExit with ending := { partialExit.ending with withdrawal := { withdrawalPaternity with writingValid := .no } } }
      .paternity,
    caseOf "ELIGIBILITY-LOST" "Die Sachlage ändert sich bei t16. Für denselben Antragsteller gibt es keinen der gesetzlichen Berechtigungsgründe mehr."
      (eligibilityLater nobodyEligible) .paternity 16,
    caseOf "ELIGIBILITY-ALTERNATIVE-REMAINS" "Alleinsorge entfällt bei t16. Gemeinsame Sorge und Obhut beim selben Antragsteller sind ab dann belegt."
      (eligibilityLater jointlyCaringParent) .paternity 16,
    caseOf "ELIGIBILITY-ANOTHER-ALTERNATIVE-OPEN" "Ob derselbe Antragsteller nach dem Wechsel zum maßgeblichen Zeitpunkt ehrenamtlicher Vormund war, bleibt offen."
      (eligibilityLater { nobodyEligible with honoraryGuardianOfChild := .unknown }) .paternity 16,
    caseOf "APPLICANT-DEATH" "Tod des ursprünglichen Antragstellers ist bei t17 rechtlich festgestellt."
      { openAssistance with ending := { openAssistance.ending with applicantDied := relatedAt 17 } } .paternity 17,
    caseOf "CHILD-DEATH" "Tod des Kindes und Zeitbezug für diese Beistandschaft sind festgestellt."
      { openAssistance with ending := { openAssistance.ending with childDied := relatedAt 17 } } .maintenance 17,
    caseOf "CHILD-MAJORITY" "Die Volljährigkeit tritt nach rechtlichem Geburts- und Altersbefund bei t17 ein."
      { openAssistance with ending := { openAssistance.ending with childReachedMajority := relatedAt 17 } } .maintenance 17,
    caseOf "PATERNITY-INDIVIDUAL-TASK-COMPLETED" "Der Aufgabenkreis Feststellung der Vaterschaft ist bei t17 rechtlich erledigt."
      { openAssistance with ending := { openAssistance.ending with paternityTaskLegallyConcluded := relatedAt 17 } } .paternity 17,
    caseOf "PENDING-MAINTENANCE-AFTER-PATERNITY" "Der Aufgabenkreis Vaterschaft ist erledigt. Unterhaltsansprüche sind davon unabhängig noch Gegenstand der Beistandschaft."
      { openAssistance with ending := { openAssistance.ending with paternityTaskLegallyConcluded := relatedAt 17 } } .maintenance 17,
    caseOf "PAID-CARER-WITHIN-RECEIPT" "Dritter hat das Kind entgeltlich in Pflege. Der Unterhaltspflichtige hat bei t14 geleistet. Die erwogene Zahlung an den Dritten bleibt innerhalb des festgestellten Leistungsrests."
      openAssistance .maintenance 14 carerPayment,
    caseOf "PAID-CARER-PAYMENT-OVER-RECEIPT" "Die erwogene Zahlung an den Dritten würde den vorhandenen gesetzlichen Zahlungstopf um einen Cent übersteigen."
      openAssistance .maintenance 14 { carerPayment with paymentToCarerInCents := some 12701 },
    caseOf "PAID-CARER-RECEIPT-STILL-PENDING" "Der Unterhaltspflichtige leistet erst bei t14. Betrachtet wird eine Zahlung an den Dritten bei t13."
      openAssistance .maintenance 13 carerPayment,
    caseOf "FREE-FOSTER-CARE-NO-DIRECT-PAYMENT" "Bei sonst gleichen Voraussetzungen ist die Pflege durch den Dritten unentgeltlich."
      openAssistance .maintenance 14 { carerPayment with childIsInPaidCareOfThisThirdParty := .no },
    caseOf "DELEGATION-HAS-NOT-BEGUN" "Beistandschaft besteht bereits ab t8. Die Übertragung an den Bediensteten beginnt bei t12."
      openAssistance .maintenance 11 {} {} delegated,
    caseOf "DELEGATION-CHANGED-EMPLOYEE" "Die Übertragung war wirksam. Sie gilt für den betrachteten Bediensteten inzwischen nicht mehr fort."
      openAssistance .maintenance 20 {} {} { delegated with stillInForceForEmployee := .no },
    caseOf "DELEGATION-REFERS-TO-OTHER-CHILD" "Dasselbe Jugendamt hat demselben Bediensteten Unterhaltsaufgaben übertragen. Die Übertragung betrifft ein anderes Kind."
      openAssistance .maintenance 20 {} {} { delegated with sameChildAndAssistance := .no },
    caseOf "MAINTENANCE-COURT-REPRESENTED" "Das Jugendamt vertritt das Kind tatsächlich als Beistand im Unterhaltsverfahren. Die elterliche Sorge des betrachteten Elternteils besteht."
      openAssistance .maintenance 14 {} inMaintenanceCourt delegated scopedAnalogy,
    caseOf "PARENTAGE-COURT-REPRESENTED" "Das Jugendamt vertritt das Kind tatsächlich als Beistand im Abstammungsverfahren. Die elterliche Sorge besteht weiter."
      openAssistance .paternity 14 {} inParentageCourt delegated scopedAnalogy,
    caseOf "PARENTAGE-COURT-BEFORE-ASSISTANCE-START" "Das Jugendamt trat bei t7 auf. Die Beistandschaft beginnt erst t8. Der frühere Auftritt belegt keine Vertretung als Beistand."
      openAssistance .paternity 14 {} { inParentageCourt with representationStarted := Event.known 7 } delegated,
    caseOf "OUTSIDE-LISTED-COURT-PROCEEDINGS" "Es fehlt ein Abstammungs- oder Unterhaltsverfahren im Sinne der bezeichneten FamFG-Vorschriften."
      openAssistance .paternity 14 {} { inParentageCourt with matter := .other } delegated,
    caseOf "NO-SUPERVISION-BY-CORRESPONDENCE" "Die betrachtete Vorschrift betrifft die Aufsicht des Familiengerichts über die Pflegschaft."
      openAssistance .maintenance 20 {} {} {} { scopedAnalogy with question := .familyCourtSupervision },
    caseOf "NO-ACCOUNTING-BY-CORRESPONDENCE" "Die betrachtete Vorschrift betrifft die Rechnungslegung der Pflegschaft."
      openAssistance .maintenance 20 {} {} {} { scopedAnalogy with question := .accounting } ] }

end GermanLegalLean.BGB.YouthOfficeAssistance
