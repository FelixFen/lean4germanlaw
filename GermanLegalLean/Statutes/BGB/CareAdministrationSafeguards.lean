import GermanLegalLean.Statutes.BGB.CareAdministration

namespace GermanLegalLean.BGB.CareAdministrationSafeguards

open KinshipAndParentage (Event)

abbrev InventoryRecorder := CareAdministration.InventoryRecorder

private def reimbursementId := "bgb.1648.1.reimbursement-for-necessary-expenses"
private def parentsOwnBurdenId := "bgb.1648.1.parents-own-cost-exception"
private def assetIncomeChildId := "bgb.1649.1.1.asset-income-for-child-maintenance"
private def earningsChildId := "bgb.1649.1.2.earnings-only-on-shortfall"
private def surplusIncomeId := "bgb.1649.2.1.surplus-income-other-maintenance"
private def equityId := "bgb.1649.2.1.equity-limitation"
private def ownCareId := "bgb.1664.1.1.own-care-standard"
private def jointLiabilityId := "bgb.1664.2.1.joint-liability-for-same-damage"
private def protectionDutyId := "bgb.1666.1.1.court-duty-to-protect"
private def assetRiskPresumptionId := "bgb.1666.2.1.property-risk-presumption"
private def measuresCatalogId := "bgb.1666.3.1.protective-measures"
private def usePublicAssistanceId := "bgb.1666.3.1.1.use-public-assistance"
private def schoolAttendanceId := "bgb.1666.3.1.2.ensure-school-attendance"
private def housingAndPlacesId := "bgb.1666.3.1.3.restrict-housing-or-places"
private def personalContactId := "bgb.1666.3.1.4.restrict-contact"
private def replaceStatementId := "bgb.1666.3.1.5.replace-custodians-declaration"
private def custodyWithdrawalId := "bgb.1666.3.1.6.withdraw-custody"
private def againstThirdPartyId := "bgb.1666.4.1.personal-custody-third-party"
private def avoidSeparationId := "bgb.1666a.1.1.separation-only-without-adequate-alternative"
private def parentHousingAlternativeId := "bgb.1666a.1.2.family-home-use-restriction"
private def substantialHousingTitleId := "bgb.1666a.1.3.duration-land-rights"
private def otherHousingTitleId := "bgb.1666a.1.3.duration-apartment-rights-or-tenancy"
private def fullPersonalCareId := "bgb.1666a.2.1.total-personal-custody-last-resort"
private def inventoryAndAccountsId := "bgb.1667.1.1.inventory-and-accounting-order"
private def attestInventoryId := "bgb.1667.1.2.inventory-assurance"
private def recorderIfInadequateId := "bgb.1667.1.3.inadequate-inventory-recorder"
private def placeChildMoneyId := "bgb.1667.2.1.investment-direction"
private def withdrawalApprovalId := "bgb.1667.2.1.withdrawal-needs-approval"
private def securitiesObligationsId := "bgb.1667.2.2.securities-and-valuables-safeguards"
private def financialInstitutionId := "bgb.1667.2.2.corresponding-section1842"
private def disposalApprovalId := "bgb.1667.2.2.corresponding-section1849-one"
private def imposeSecurityId := "bgb.1667.3.1.impose-security"
private def discretionId := "bgb.1667.3.2.discretion-security-nature-and-extent"
private def substituteChildParticipationId := "bgb.1667.3.3.substitute-child-participation"
private def securityEnforcementId := "bgb.1667.3.4.enforce-by-property-custody-withdrawal"
private def protectiveCostsId := "bgb.1667.4.1.parent-causing-measure-bears-costs"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive CareArea where
  | personal | property | outside | unknown | disputed
  deriving BEq, DecidableEq, Repr

def areaMatches (value expected : CareArea) (source label : String) : Guard :=
  fact source label (match value with
    | .unknown => .unknown | .disputed => .disputed | _ => if value == expected then .yes else .no)

structure ReimbursementFacts where
  actualParentExpense : Evidence := .unknown
  careArea : CareArea := .unknown
  parentsMayConsiderNecessary : Evidence := .unknown
  chargedToParentsIndependently : Evidence := .unknown
  deriving Repr

def reimbursementConditions (f : ReimbursementFacts) : Guard :=
  .all [fact reimbursementId "Eltern haben die konkrete Aufwendung tatsächlich gemacht" f.actualParentExpense,
    fact reimbursementId "Aufwendung erfolgte bei Ausübung der Personen- oder Vermögenssorge" (match f.careArea with
      | .personal | .property => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed),
    fact reimbursementId "Eltern durften die Aufwendung den Umständen nach für erforderlich halten"
      f.parentsMayConsiderNecessary]

def reimbursementClaim (f : ReimbursementFacts) : Guard :=
  .all [reimbursementConditions f,
    absent parentsOwnBurdenId "Die Aufwendung fällt den Eltern aus einem anderen Grund selbst zur Last" f.chargedToParentsIndependently]

def parentsBearExpense (f : ReimbursementFacts) : Guard :=
  .all [reimbursementConditions f,
    fact parentsOwnBurdenId "Die Aufwendung fällt den Eltern selbst zur Last" f.chargedToParentsIndependently]

inductive IncomeKind where
  | incomeOfAssets | workIncome | selfEmploymentIncome | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive MaintenanceRecipient where
  | child | parent | sibling | unrelated | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure IncomeFacts where
  selectedIncomeBelongsToChild : Evidence := .unknown
  kind : IncomeKind := .unknown
  recipient : MaintenanceRecipient := .unknown
  neededForProperAssetManagement : Evidence := .unknown
  neededForChildMaintenance : Evidence := .unknown
  assetIncomeDoesNotCoverChildMaintenance : Evidence := .unknown
  selectedPortionNeededForShortfall : Evidence := .unknown
  selfEmploymentCoveredBy112 : Evidence := .unknown
  siblingIsMinor : Evidence := .unknown
  equitableConsideringPropertyAndEarnings : Evidence := .unknown
  deriving Repr

private def incomeIs (f : IncomeFacts) (expected : IncomeKind) (source label : String) : Guard :=
  fact source label (match f.kind with
    | .unknown => .unknown | .disputed => .disputed | _ => if f.kind == expected then .yes else .no)

private def recipientIs (f : IncomeFacts) (expected : MaintenanceRecipient) (source label : String) : Guard :=
  fact source label (match f.recipient with
    | .unknown => .unknown | .disputed => .disputed | _ => if f.recipient == expected then .yes else .no)

def availableAssetIncome (f : IncomeFacts) : Guard :=
  .all [fact assetIncomeChildId "Der betrachtete Einkunftsanteil steht dem Kind zu" f.selectedIncomeBelongsToChild,
    incomeIs f .incomeOfAssets assetIncomeChildId "Es handelt sich um Einkünfte des Vermögens des Kindes",
    absent assetIncomeChildId "Einkunftsanteil wird zur ordnungsmäßigen Vermögensverwaltung benötigt"
      f.neededForProperAssetManagement]

def assetIncomeMustCoverChild (f : IncomeFacts) : Guard :=
  .all [availableAssetIncome f, recipientIs f .child assetIncomeChildId "Unterhalt des Kindes selbst ist Gegenstand der Prüfung",
    fact assetIncomeChildId "Einkunftsanteil wird für diesen Kindesunterhalt benötigt" f.neededForChildMaintenance]

def earningsCanCoverChildShortfall (f : IncomeFacts) : Guard :=
  .all [fact earningsChildId "Der betrachtete Einkunftsanteil steht dem Kind zu" f.selectedIncomeBelongsToChild,
    recipientIs f .child earningsChildId "Gegenstand ist der Unterhalt des Kindes selbst",
    fact earningsChildId "Vermögenseinkünfte reichen dafür nicht aus" f.assetIncomeDoesNotCoverChildMaintenance,
    fact earningsChildId "Der betrachtete Anteil wird für die verbleibende Unterhaltslücke benötigt"
      f.selectedPortionNeededForShortfall,
    .any [incomeIs f .workIncome earningsChildId "Es handelt sich um Arbeitseinkünfte des Kindes",
      .all [incomeIs f .selfEmploymentIncome earningsChildId "Einkünfte aus eigenem selbständigen Erwerbsgeschäft",
        fact earningsChildId "Gestattung nach § 112 erfasst genau dieses Geschäft" f.selfEmploymentCoveredBy112]]]

def surplusAssetIncomeAvailable (f : IncomeFacts) : Guard :=
  .all [availableAssetIncome f,
    absent surplusIncomeId "Der Kindesunterhalt benötigt diesen Anteil" f.neededForChildMaintenance]

def surplusCanMaintainOtherFamily (f : IncomeFacts) : Guard :=
  .all [surplusAssetIncomeAvailable f,
    .any [recipientIs f .parent surplusIncomeId "Eltern wollen Einkünfte für eigenen Unterhalt verwenden",
      .all [recipientIs f .sibling surplusIncomeId "Unterhaltszweck betrifft ein Geschwister des Kindes",
        fact surplusIncomeId "Geschwister ist minderjährig" f.siblingIsMinor]],
    fact equityId "Verwendung entspricht unter Berücksichtigung der Vermögens- und Erwerbsverhältnisse der Beteiligten der Billigkeit"
      f.equitableConsideringPropertyAndEarnings]

structure LiabilityFacts where
  parentExercisedParentalCare : Evidence := .unknown
  dutyOwedToThisChild : Evidence := .unknown
  fallsBelowCareNormallyUsedInOwnAffairs : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  sameSpecificDamage : Evidence := .unknown
  twoDistinctLegalParentsEstablished : Evidence := .unknown
  firstParentResponsibleForThatDamage : Evidence := .unknown
  secondParentResponsibleForThatDamage : Evidence := .unknown
  deriving Repr

def ownCareStandardApplies (f : LiabilityFacts) : Guard :=
  .all [fact ownCareId "Elternteil handelte bei Ausübung der elterlichen Sorge" f.parentExercisedParentalCare,
    fact ownCareId "Sorgfalt war dem Kind gegenüber geschuldet" f.dutyOwedToThisChild]

def faultUnderOwnCareStandard (f : LiabilityFacts) : Guard :=
  .all [ownCareStandardApplies f,
    .any [fact ownCareId "Elternteil unterschreitet die in eigenen Angelegenheiten übliche Sorgfalt"
        f.fallsBelowCareNormallyUsedInOwnAffairs,
      fact ownCareId "Grobe Fahrlässigkeit im Sinne der Begrenzung nach § 277 ist festgestellt" f.grossNegligence]]

def parentsJointlyLiable (f : LiabilityFacts) : Guard :=
  .all [ownCareStandardApplies f, fact jointLiabilityId "Beurteilt wird derselbe Schaden des Kindes" f.sameSpecificDamage,
    fact jointLiabilityId "Zwei verschiedene rechtliche Eltern dieses Kindes sind eindeutig festgestellt"
      f.twoDistinctLegalParentsEstablished,
    fact jointLiabilityId "Verantwortlichkeit des ersten Elternteils für diesen Schaden steht fest"
      f.firstParentResponsibleForThatDamage,
    fact jointLiabilityId "Verantwortlichkeit des zweiten Elternteils für diesen Schaden steht fest"
      f.secondParentResponsibleForThatDamage]

structure ProtectionFacts where
  identifiedChildInCase : Evidence := .unknown
  physicalWelfareAtRisk : Evidence := .unknown
  intellectualWelfareAtRisk : Evidence := .unknown
  emotionalWelfareAtRisk : Evidence := .unknown
  directlyEstablishedPropertyRisk : Evidence := .unknown
  parentalCustodyHolderRelevant : Evidence := .unknown
  holderViolatesChildMaintenanceDuty : Evidence := .unknown
  holderViolatesAssetAdministrationDuty : Evidence := .unknown
  holderDisobeysRelevantCourtOrder : Evidence := .unknown
  ordinaryPropertyInferenceCarries : Evidence := .unknown
  parentsCanAvertDanger : Evidence := .unknown
  parentsWillingToAvertDanger : Evidence := .unknown
  deriving Repr

def propertyPresumptionBasis (f : ProtectionFacts) : Guard :=
  .all [fact assetRiskPresumptionId "Betroffen ist der Inhaber der einschlägigen Vermögenssorge" f.parentalCustodyHolderRelevant,
    .any [fact assetRiskPresumptionId "Inhaber verletzt seine Unterhaltspflicht gegenüber dem Kind"
        f.holderViolatesChildMaintenanceDuty,
      fact assetRiskPresumptionId "Inhaber verletzt mit der Vermögenssorge verbundene Pflichten"
        f.holderViolatesAssetAdministrationDuty,
      fact assetRiskPresumptionId "Inhaber befolgt vermögensbezogene gerichtliche Anordnung nicht"
        f.holderDisobeysRelevantCourtOrder],
    fact assetRiskPresumptionId "Die gesetzliche Regelannahme trägt nach Einzelfallprüfung" f.ordinaryPropertyInferenceCarries]

def propertyRiskPresumed (f : ProtectionFacts) : Guard :=
  let unrebutted := match f.directlyEstablishedPropertyRisk with
    | .yes | .unknown => .top
    | .no => .bottom
    | .disputed => fact assetRiskPresumptionId "Entgegenstehende Einzelfallbeurteilung ist widersprüchlich" .disputed
  .all [propertyPresumptionBasis f, unrebutted]

def propertyRiskForProtection (f : ProtectionFacts) : Guard :=
  let direct := fact protectionDutyId "Gefahr für das Kindesvermögen ist im Einzelfall unmittelbar festgestellt" f.directlyEstablishedPropertyRisk
  match f.directlyEstablishedPropertyRisk with
  | .unknown => .any [direct, propertyRiskPresumed f]
  | _ => direct

def caregiverCannotProtect (f : ProtectionFacts) : Guard :=
  .any [absent protectionDutyId "Rechtlich maßgebliche Eltern sind gewillt, die Gefahr abzuwenden" f.parentsWillingToAvertDanger,
    absent protectionDutyId "Rechtlich maßgebliche Eltern sind zur Gefahrenabwehr in der Lage" f.parentsCanAvertDanger]

def identifiedChildRisk (f : ProtectionFacts) : Guard :=
  .any [fact protectionDutyId "Körperliches Wohl des Kindes ist gefährdet" f.physicalWelfareAtRisk,
    fact protectionDutyId "Geistiges Wohl des Kindes ist gefährdet" f.intellectualWelfareAtRisk,
    fact protectionDutyId "Seelisches Wohl des Kindes ist gefährdet" f.emotionalWelfareAtRisk,
    propertyRiskForProtection f]

def familyCourtMustProtect (f : ProtectionFacts) : Guard :=
  .all [fact protectionDutyId "Vorbringen ist auf dieses rechtlich betroffene Kind bezogen" f.identifiedChildInCase,
    identifiedChildRisk f, caregiverCannotProtect f]

def courtProtectsProperty (f : ProtectionFacts) : Guard :=
  .all [fact protectionDutyId "Vorbringen ist auf dieses rechtlich betroffene Kind bezogen" f.identifiedChildInCase,
    propertyRiskForProtection f, caregiverCannotProtect f]

inductive CustodyWithdrawal where
  | partialPersonal | totalPersonal | partialProperty | totalProperty | allParental
  deriving BEq, DecidableEq, Repr

inductive MeasureKind where
  | requirePublicAssistance | requireSchoolAttendance
  | prohibitFamilyHomeUse | prohibitOtherHomeUse | prohibitPresenceNearby | prohibitFrequentedPlaces
  | prohibitCommunication | prohibitMeeting
  | substituteCustodyDeclaration | withdrawCustody (scope : CustodyWithdrawal)
  | outsideListedKinds | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive MeasureTarget where
  | parent | thirdParty | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive HousingTitle where
  | ownership | hereditaryBuildingRight | usufruct | apartmentOwnership
  | permanentOccupancyRight | inRemOccupancyRight | tenancy | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ProtectiveOrderDuration where
  | fixedEnd (lastEffectiveAt : Tick) | indefinite | externallyVerified | disputed
  deriving Repr

structure MeasureFacts where
  kind : MeasureKind := .unknown
  target : MeasureTarget := .unknown
  targetAndCaseMatched : Evidence := .unknown
  careArea : CareArea := .unknown
  measureNecessaryToAvertDanger : Evidence := .unknown
  separatesChildFromParentalFamily : Evidence := .unknown
  adequatePublicHelp : Evidence := .unknown
  adequateOtherNonseparatingMeasure : Evidence := .unknown
  lessIntrusiveMeasuresFailed : Evidence := .unknown
  lessIntrusiveMeasuresExpectedInsufficient : Evidence := .unknown
  housingTitle : HousingTitle := .unknown
  durationAssessmentConsideredHousingTitle : Evidence := .unknown
  effectiveOrder : Event := {}
  duration : ProtectiveOrderDuration := .externallyVerified
  orderInForceForThisScope : Evidence := .unknown
  deriving Repr

private def targetIs (f : MeasureFacts) (target : MeasureTarget) (source label : String) : Guard :=
  fact source label (match f.target with
    | .unknown => .unknown | .disputed => .disputed | _ => if f.target == target then .yes else .no)

private def measureMatches (f : MeasureFacts) (test : MeasureKind → Bool) (source label : String) : Guard :=
  fact source label (match f.kind with
    | .unknown => .unknown | .disputed => .disputed | value => if test value then .yes else .no)

def typedMeasureScope (f : MeasureFacts) : Guard :=
  match f.kind with
  | .outsideListedKinds => fact measuresCatalogId
      "Rechtliche Einordnung außerhalb der sechs hier modellierten Maßnahmengruppen ist offen" .unknown
  | _ => measureMatches f (fun _ => true) measuresCatalogId
      "Maßnahme gehört zu einer im Paket erfassten gesetzlichen Kategorie"

def displacementOfCustodialPowers (f : MeasureFacts) : Guard :=
  measureMatches f (fun k => match k with
    | .substituteCustodyDeclaration | .withdrawCustody _ => true | _ => false)
    custodyWithdrawalId "Gerichtliche Maßnahme ersetzt eine Sorgeerklärung oder entzieht Sorgebefugnisse"

def personalCareAgainstThirdParty (f : MeasureFacts) : Guard :=
  .all [targetIs f .thirdParty againstThirdPartyId "Maßnahme richtet sich gegen eine rechtlich zugeordnete dritte Person",
    areaMatches f.careArea .personal againstThirdPartyId "Angelegenheit der Personensorge",
    .deny (displacementOfCustodialPowers f)]

def validMeasureTarget (f : MeasureFacts) : Guard :=
  .all [fact measuresCatalogId "Rechtlich betroffene Person ist der Maßnahme und dem Sachverhalt eindeutig zugeordnet"
      f.targetAndCaseMatched,
    .any [targetIs f .parent measuresCatalogId "Gerichtliche Maßnahme richtet sich an den betroffenen Elternteil",
      personalCareAgainstThirdParty f]]

def parentFamilyHomeProhibition (f : MeasureFacts) : Guard :=
  .all [targetIs f .parent parentHousingAlternativeId "Das Verbot richtet sich an einen Elternteil",
    measureMatches f (· == .prohibitFamilyHomeUse) parentHousingAlternativeId
      "Die gerichtliche Maßnahme betrifft die Nutzung der Familienwohnung"]

def stricterAlternativeCheckApplies (f : MeasureFacts) : Guard :=
  .any [fact avoidSeparationId "Die Maßnahme trennt das Kind von der elterlichen Familie"
      f.separatesChildFromParentalFamily,
    parentFamilyHomeProhibition f]

def noAdequateOtherMeans (f : MeasureFacts) : Guard :=
  .all [absent avoidSeparationId "Öffentliche Hilfen können der Gefahr hinreichend begegnen" f.adequatePublicHelp,
    absent avoidSeparationId "Ein anderes geeignetes Mittel kann die Gefahr abwenden" f.adequateOtherNonseparatingMeasure]

def removalOfEntirePersonalCare (f : MeasureFacts) : Guard :=
  measureMatches f (fun k => k == .withdrawCustody .totalPersonal || k == .withdrawCustody .allParental)
    fullPersonalCareId "Die Maßnahme entzieht die gesamte Personensorge"

def narrowerMeasuresInsufficient (f : MeasureFacts) : Guard :=
  .any [fact fullPersonalCareId "Andere Maßnahmen sind bereits erfolglos geblieben" f.lessIntrusiveMeasuresFailed,
    fact fullPersonalCareId "Andere Maßnahmen reichen nach rechtlicher Einschätzung zur Gefahrenabwehr nicht aus"
      f.lessIntrusiveMeasuresExpectedInsufficient]

def courtMayUseMeasure (p : ProtectionFacts) (f : MeasureFacts) : Guard :=
  .all [familyCourtMustProtect p, typedMeasureScope f, validMeasureTarget f,
    fact protectionDutyId "Genau diese Maßnahme ist erforderlich, um der konkreten Gefahr zu begegnen"
      f.measureNecessaryToAvertDanger,
    .any [.deny (stricterAlternativeCheckApplies f), noAdequateOtherMeans f],
    .any [.deny (removalOfEntirePersonalCare f), narrowerMeasuresInsufficient f]]

def statutoryHousingDurationConsideration (f : MeasureFacts) : Guard :=
  .all [measureMatches f (fun k => k == .prohibitFamilyHomeUse || k == .prohibitOtherHomeUse)
      substantialHousingTitleId "Eine vom Wohnungsnutzungsverbot betroffene Wohnung ist identifiziert",
    .any [targetIs f .parent substantialHousingTitleId "Wohnungssachverhalt betrifft einen Elternteil",
      targetIs f .thirdParty otherHousingTitleId "Wohnungssachverhalt betrifft einen Dritten"]]

def primaryHousingRight (f : MeasureFacts) : Guard :=
  fact substantialHousingTitleId "Eigentum, Erbbaurecht oder Nießbrauch an dem betroffenen Grundstück ist festgestellt"
    (match f.housingTitle with
      | .ownership | .hereditaryBuildingRight | .usufruct => .yes
      | .unknown => .unknown | .disputed => .disputed | _ => .no)

def otherHousingRight (f : MeasureFacts) : Guard :=
  fact otherHousingTitleId "Wohnungseigentum, Dauerwohnrecht, dingliches Wohnrecht oder Miete ist festgestellt"
    (match f.housingTitle with
      | .apartmentOwnership | .permanentOccupancyRight | .inRemOccupancyRight | .tenancy => .yes
      | .unknown => .unknown | .disputed => .disputed | _ => .no)

def measuredHousingDuration (f : MeasureFacts) : Guard :=
  .all [statutoryHousingDurationConsideration f,
    fact substantialHousingTitleId "Wohnungsrechtliche Zuordnung wurde bei der Bemessung der Dauer berücksichtigt"
      f.durationAssessmentConsideredHousingTitle]

def protectiveOrderTimeCovered (f : MeasureFacts) (t : Tick) : Guard :=
  match f.duration, f.effectiveOrder.time with
  | .fixedEnd last, some start =>
    if start ≤ last then .check "Rechtlich bestimmter letzter Wirkungszeitpunkt umfasst den Bezugszeitpunkt" (t ≤ last)
    else fact measuresCatalogId "Festgelegtes Ende liegt vor dem Beginn der Anordnung" .disputed
  | .fixedEnd _, none => fact measuresCatalogId "Maßgeblicher Beginn der Anordnung ist zeitlich festgestellt" .unknown
  | .indefinite, _ | .externallyVerified, _ => .top
  | .disputed, _ => fact measuresCatalogId "Angaben zur Dauer der Anordnung widersprechen sich" .disputed

def protectiveOrderInForce (f : MeasureFacts) (t : Tick) : Guard :=
  .all [typedMeasureScope f, f.effectiveOrder.byCutoff measuresCatalogId "Gerichtliche Anordnung ist zum Bezugszeitpunkt wirksam" t,
    fact measuresCatalogId "Anordnung gilt im konkreten Umfang fort" f.orderInForceForThisScope,
    protectiveOrderTimeCovered f t]

structure PropertyInventoryFacts where
  protection : ProtectionFacts := {}
  inventoryOrAccountsNeeded : Evidence := .unknown
  inventoryOrderEffective : Event := {}
  accountingOrderEffective : Event := {}
  inventoryWasSubmitted : Event := {}
  submittedInventoryInadequate : Evidence := .unknown
  confirmsAccuracyAndCompleteness : Evidence := .unknown
  recordingOrderEffective : Event := {}
  recorder : Option InventoryRecorder := none
  recorderCompetent : Evidence := .unknown
  deriving Repr

def courtMayRequireInventoryAndAccounts (f : PropertyInventoryFacts) : Guard :=
  .all [courtProtectsProperty f.protection,
    fact inventoryAndAccountsId "Bestandsaufnahme oder Rechnungslegung ist zum Schutz des Kindesvermögens erforderlich"
      f.inventoryOrAccountsNeeded]

def courtOrderedInventory (f : PropertyInventoryFacts) (t : Tick) : Guard :=
  f.inventoryOrderEffective.byCutoff inventoryAndAccountsId "Gerichtliche Anordnung eines Vermögensverzeichnisses ist wirksam" t

def courtOrderedAccounting (f : PropertyInventoryFacts) (t : Tick) : Guard :=
  f.accountingOrderEffective.byCutoff inventoryAndAccountsId "Gerichtliche Anordnung von Rechnungslegung ist wirksam" t

def statutoryInventoryAssurance (f : PropertyInventoryFacts) (t : Tick) : Guard := courtOrderedInventory f t

def courtMayAssignRecorderForInadequacy (f : PropertyInventoryFacts) (t : Tick) : Guard :=
  .all [courtMayRequireInventoryAndAccounts f, courtOrderedInventory f t,
    f.inventoryWasSubmitted.byCutoff recorderIfInadequateId "Vermögensverzeichnis wurde tatsächlich eingereicht" t,
    fact recorderIfInadequateId "Das eingereichte Verzeichnis genügt den gesetzlichen Anforderungen nicht"
      f.submittedInventoryInadequate]

def appointedRecorderForInadequacy (f : PropertyInventoryFacts) (t : Tick) : Guard :=
  .all [f.recordingOrderEffective.byCutoff recorderIfInadequateId "Aufnahme des Verzeichnisses wurde wirksam angeordnet" t,
    .check "Behörde, Beamter oder Notar gesetzlich bezeichnet" f.recorder.isSome,
    fact recorderIfInadequateId "Gerichtlich bezeichnete Stelle oder Person ist zuständig" f.recorderCompetent]

inductive FinancialAssetKind where
  | savings | depotSecurity | otherSecurity | valuable | outside | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive FinancialDutyKind where
  | safeKeeping1843 | valuablesSafekeeping1844 | restrictionAgreement1845 | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure FinancialProtectionFacts where
  protection : ProtectionFacts := {}
  childOwnsSubjectAsset : Evidence := .unknown
  assetKind : FinancialAssetKind := .unknown
  associatedSafeguardNecessary : Evidence := .unknown
  investmentOrderEffective : Event := {}
  withdrawalControlEffective : Event := {}
  parentRepresentsChildForAsset : Evidence := .unknown
  referredDutyKind : FinancialDutyKind := .unknown
  referredDutyAppliesForAsset : Evidence := .unknown
  orderForReferredDutyEffective : Event := {}
  statutoryInstitutionRequirementApplies : Evidence := .unknown
  institutionProtectsInvestmentAsRequired : Evidence := .unknown
  statutoryDispositionCovered1849One : Evidence := .unknown
  disposalApprovedSeparately : Event := {}
  deriving Repr

private def financialAssetMatches (f : FinancialProtectionFacts) (test : FinancialAssetKind → Bool)
    (source label : String) : Guard :=
  fact source label (match f.assetKind with
    | .unknown => .unknown | .disputed => .disputed | value => if test value then .yes else .no)

def courtMayDirectMoney (f : FinancialProtectionFacts) : Guard :=
  .all [courtProtectsProperty f.protection,
    fact placeChildMoneyId "Betrachteter Betrag ist Vermögen des Kindes" f.childOwnsSubjectAsset,
    financialAssetMatches f (· == .savings) placeChildMoneyId "Betroffen ist Geld des Kindes",
    fact placeChildMoneyId "Bestimmte Anlagerichtung oder Genehmigungskontrolle ist zum Schutz dieses Geldes erforderlich"
      f.associatedSafeguardNecessary]

def investmentDirectionBinds (f : FinancialProtectionFacts) (t : Tick) : Guard :=
  f.investmentOrderEffective.byCutoff placeChildMoneyId "Bestimmte Anlageweise wurde wirksam angeordnet" t

def withdrawalNeedsApproval (f : FinancialProtectionFacts) (t : Tick) : Guard :=
  f.withdrawalControlEffective.byCutoff withdrawalApprovalId "Wirksame Anordnung erfordert gerichtliche Genehmigung der Abhebung" t

def securitiesDutyContext (f : FinancialProtectionFacts) : Guard :=
  .all [fact securitiesObligationsId "Bezeichnetes Wertpapier oder bezeichneter Wertgegenstand steht dem Kind zu"
      f.childOwnsSubjectAsset,
    financialAssetMatches f (fun k => k == .depotSecurity || k == .otherSecurity || k == .valuable)
      securitiesObligationsId "Kindesvermögen enthält ein gesetzlich erfasstes Wertpapier oder einen Wertgegenstand",
    fact securitiesObligationsId "Elternteil vertritt das Kind für diesen Vermögensgegenstand" f.parentRepresentsChildForAsset,
    fact securitiesObligationsId "Die genaue nach §§ 1843 bis 1845 bezeichnete Pflicht ist fachlich zugeordnet"
      (match f.referredDutyKind with
        | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => f.referredDutyAppliesForAsset)]

def courtMayImposeSecuritiesDuty (f : FinancialProtectionFacts) : Guard :=
  .all [courtProtectsProperty f.protection, securitiesDutyContext f,
    fact securitiesObligationsId "Gerade diese Pflicht ist zum Vermögensschutz erforderlich"
      f.associatedSafeguardNecessary]

def securitiesDutyEffective (f : FinancialProtectionFacts) (t : Tick) : Guard :=
  .all [securitiesDutyContext f,
    f.orderForReferredDutyEffective.byCutoff securitiesObligationsId "Die konkret bezeichnete Pflicht wurde wirksam auferlegt" t]

def institutionRequirementsApply (f : FinancialProtectionFacts) (t : Tick) : Guard :=
  .all [securitiesDutyEffective f t,
    fact financialInstitutionId "Anwendungsbereich des § 1842 ist rechtlich auf diesen Fall übertragen"
      f.statutoryInstitutionRequirementApplies]

def dispositionRequiresApproval (f : FinancialProtectionFacts) (t : Tick) : Guard :=
  .all [securitiesDutyEffective f t,
    fact disposalApprovalId "Verfügung oder Verpflichtung fällt entsprechend § 1849 Absatz 1 in die Genehmigungspflicht"
      f.statutoryDispositionCovered1849One]

inductive SecurityOperation where
  | create | release | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SecurityFacts where
  protection : ProtectionFacts := {}
  addressedParentEndangersAssets : Evidence := .unknown
  riskAffectsAssetUnderThatParentsManagement : Evidence := .unknown
  securityNecessaryForChildAssets : Evidence := .unknown
  securityOrderEffective : Event := {}
  discretionaryKindAndExtentDetermined : Evidence := .unknown
  operation : SecurityOperation := .unknown
  operationCoveredByOrder : Evidence := .unknown
  securityNotProvided : Evidence := .unknown
  withdrawalTargetIsSameParent : Evidence := .unknown
  deriving Repr

def courtMayRequireSecurity (f : SecurityFacts) : Guard :=
  .all [courtProtectsProperty f.protection,
    fact imposeSecurityId "Dieser Elternteil gefährdet das Kindesvermögen" f.addressedParentEndangersAssets,
    fact imposeSecurityId "Sicherheit betrifft Vermögen gerade in der Verwaltung dieses Elternteils"
      f.riskAffectsAssetUnderThatParentsManagement,
    fact imposeSecurityId "Sicherheitsleistung ist zum Schutz des bezeichneten Vermögens erforderlich"
      f.securityNecessaryForChildAssets]

def securityDutyEffective (f : SecurityFacts) (t : Tick) : Guard :=
  f.securityOrderEffective.byCutoff imposeSecurityId "Gerichtliche Sicherheitsanordnung ist wirksam" t

def discretionarySecurityScopeDetermined (f : SecurityFacts) (t : Tick) : Guard :=
  .all [securityDutyEffective f t, fact discretionId "Art und Umfang der Sicherheit wurden gerichtlich im Ermessen bestimmt"
      f.discretionaryKindAndExtentDetermined]

def childParticipationReplaced (f : SecurityFacts) (t : Tick) : Guard :=
  .all [securityDutyEffective f t, fact substituteChildParticipationId "Gerade dieser Vorgang ist von der gerichtlichen Anordnung erfasst"
      f.operationCoveredByOrder,
    fact substituteChildParticipationId "Es handelt sich um Bestellung oder Aufhebung einer Sicherheit" (match f.operation with
      | .create | .release => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)]

def onlyPropertyWithdrawal (f : MeasureFacts) : Guard :=
  measureMatches f (fun k => k == .withdrawCustody .partialProperty || k == .withdrawCustody .totalProperty)
    securityEnforcementId "Maßnahme ist gerade teilweiser oder vollständiger Entzug der Vermögenssorge"

def securityMayBeEnforcedBy (f : SecurityFacts) (m : MeasureFacts) (t : Tick) : Guard :=
  .all [securityDutyEffective f t, fact securityEnforcementId "Auferlegte Sicherheit ist noch nicht geleistet" f.securityNotProvided,
    fact securityEnforcementId "Entzug betrifft denselben Elternteil und dieselbe Vermögensangelegenheit" f.withdrawalTargetIsSameParent,
    onlyPropertyWithdrawal m, courtMayUseMeasure f.protection m]

structure CostsFacts where
  protectiveOrderEffective : Event := {}
  parentLegallyCausedOrderedMeasure : Evidence := .unknown
  costsIncurredByOrderedMeasure : Evidence := .unknown
  deriving Repr

def parentBearsProtectiveCosts (f : CostsFacts) (t : Tick) : Guard :=
  .all [f.protectiveOrderEffective.byCutoff protectiveCostsId "Schutzmaßnahme ist wirksam angeordnet" t,
    fact protectiveCostsId "Konkrete Kosten sind der angeordneten Maßnahme zugeordnet" f.costsIncurredByOrderedMeasure,
    fact protectiveCostsId "Gerade dieser Elternteil hat die Maßnahme rechtlich veranlasst" f.parentLegallyCausedOrderedMeasure]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String := { id, sources, subject, outcome, guard }

def reimbursementBranches (s : String) (f : ReimbursementFacts) : List (Branch String) :=
  [branch s "child-reimburses-parent" [reimbursementId, parentsOwnBurdenId]
      "Eltern können vom Kind Ersatz der konkret bezeichneten Aufwendung verlangen" (reimbursementClaim f),
    branch s "parents-own-expense" [parentsOwnBurdenId]
      "Aufwendung fällt den Eltern selbst zur Last und wird vom Ersatzanspruch nicht erfasst" (parentsBearExpense f)]

def incomeBranches (s : String) (f : IncomeFacts) : List (Branch String) :=
  [branch s "asset-income-child-maintenance" [assetIncomeChildId]
      "Verfügbarer Vermögensertrag ist für den Unterhalt des Kindes zu verwenden" (assetIncomeMustCoverChild f),
    branch s "earnings-child-shortfall" [earningsChildId]
      "Der bezeichnete Anteil der eigenen Einkünfte kann zur Deckung der verbleibenden Unterhaltslücke des Kindes verwendet werden"
      (earningsCanCoverChildShortfall f),
    branch s "surplus-other-maintenance" [surplusIncomeId, equityId]
      "Dieser Überschuss aus Kindesvermögen darf für den konkret bezeichneten Unterhalt verwendet werden"
      (surplusCanMaintainOtherFamily f)]

def liabilityBranches (s : String) (f : LiabilityFacts) : List (Branch String) :=
  [branch s "own-care-standard" [ownCareId] "Bei elterlicher Sorge gilt dem Kind gegenüber der Maßstab eigener Angelegenheiten"
      (ownCareStandardApplies f),
    branch s "responsibility-standard-not-met" [ownCareId]
      "Sorgfaltsmaßstab ist unterschritten oder grobe Fahrlässigkeit schließt die Haftungserleichterung aus"
      (faultUnderOwnCareStandard f),
    branch s "parents-jointly-liable" [jointLiabilityId] "Beide verantwortlichen Eltern haften für denselben Schaden als Gesamtschuldner"
      (parentsJointlyLiable f)]

def protectionBranches (s : String) (p : ProtectionFacts) : List (Branch String) :=
  [branch s "protective-duty" [protectionDutyId] "Das Familiengericht hat eine erforderliche Schutzmaßnahme zu treffen"
      (familyCourtMustProtect p),
    branch s "property-risk-presumed" [assetRiskPresumptionId] "Die widerlegliche Regelannahme einer Vermögensgefährdung trägt in diesem Fall"
      (propertyRiskPresumed p),
    branch s "property-protection-context" [protectionDutyId, assetRiskPresumptionId]
      "Vermögensgefährdung und fehlender elterlicher Schutz begründen den gerichtlichen Schutzkontext"
      (courtProtectsProperty p)]

private def measureProvenance (k : MeasureKind) : List String :=
  match k with
  | .requirePublicAssistance => [usePublicAssistanceId]
  | .requireSchoolAttendance => [schoolAttendanceId]
  | .prohibitFamilyHomeUse | .prohibitOtherHomeUse | .prohibitPresenceNearby | .prohibitFrequentedPlaces => [housingAndPlacesId]
  | .prohibitCommunication | .prohibitMeeting => [personalContactId]
  | .substituteCustodyDeclaration => [replaceStatementId]
  | .withdrawCustody _ => [custodyWithdrawalId]
  | _ => []

def MeasureKind.legalDescription : MeasureKind → String
  | .requirePublicAssistance => "Gebot zur Inanspruchnahme öffentlicher Hilfe"
  | .requireSchoolAttendance => "Gebot zur Sicherstellung der Schulpflicht"
  | .prohibitFamilyHomeUse => "Verbot der Nutzung der Familienwohnung"
  | .prohibitOtherHomeUse => "Verbot der Nutzung einer anderen Wohnung"
  | .prohibitPresenceNearby => "Verbot des Aufenthalts in einem gerichtlich umgrenzten Wohnungsbereich"
  | .prohibitFrequentedPlaces => "Verbot des Aufsuchens gerichtlich bestimmter regelmäßiger Aufenthaltsorte des Kindes"
  | .prohibitCommunication => "Verbot der Kontaktaufnahme"
  | .prohibitMeeting => "Verbot des Herbeiführens eines Zusammentreffens"
  | .substituteCustodyDeclaration => "Ersetzung der bezeichneten Erklärung des Sorgeinhabers"
  | .withdrawCustody .partialPersonal => "Teilweiser Entzug der Personensorge"
  | .withdrawCustody .totalPersonal => "Vollständiger Entzug der Personensorge"
  | .withdrawCustody .partialProperty => "Teilweiser Entzug der Vermögenssorge"
  | .withdrawCustody .totalProperty => "Vollständiger Entzug der Vermögenssorge"
  | .withdrawCustody .allParental => "Vollständiger Entzug der elterlichen Sorge"
  | .outsideListedKinds => "Andere gerichtliche Maßnahme"
  | .unknown | .disputed => "Konkrete gerichtliche Maßnahme"

def measureBranches (s : String) (p : ProtectionFacts) (f : MeasureFacts) (t : Tick) : List (Branch String) :=
  [branch s "court-may-use-considered-measure" ([protectionDutyId, measuresCatalogId] ++ measureProvenance f.kind)
      ("Grundvoraussetzungen für die bezeichnete Maßnahme sind belegt · " ++ f.kind.legalDescription)
      (courtMayUseMeasure p f),
    branch s "court-measure-effective" ([measuresCatalogId] ++ measureProvenance f.kind)
      "Gerichtlich angeordnete Maßnahme gilt im bezeichneten Umfang fort" (protectiveOrderInForce f t),
    branch s "measure-against-third-party" [againstThirdPartyId]
      "Personensorgerechtliche Schutzmaßnahme kommt im konkreten Umfang mit Wirkung gegen den Dritten in Betracht"
      (.all [courtMayUseMeasure p f, personalCareAgainstThirdParty f]),
    branch s "no-other-means-for-separation" [avoidSeparationId]
      "Für die trennende Maßnahme sind geeignete anderweitige Mittel einschließlich öffentlicher Hilfen ausgeschlossen"
      (.all [fact avoidSeparationId "Kind und Familie werden durch diese Maßnahme getrennt" f.separatesChildFromParentalFamily,
        noAdequateOtherMeans f]),
    branch s "no-other-means-for-family-home" [parentHousingAlternativeId, avoidSeparationId]
      "Für das Verbot der Familienwohnungsnutzung durch den Elternteil fehlen geeignete andere Mittel"
      (.all [parentFamilyHomeProhibition f, noAdequateOtherMeans f]),
    branch s "consider-property-title-in-duration" [substantialHousingTitleId, otherHousingTitleId]
      "Bei der Dauerbemessung sind die gesetzlich bezeichneten Grundstücks-, Wohnungs- oder Mietrechte zu berücksichtigen"
      (statutoryHousingDurationConsideration f),
    branch s "primary-housing-title-considered" [substantialHousingTitleId]
      "Maßgebliches Grundstücksrecht steht fest und wurde bei der Dauerbemessung berücksichtigt"
      (.all [measuredHousingDuration f, primaryHousingRight f]),
    branch s "other-housing-title-considered" [otherHousingTitleId]
      "Maßgebliches Wohnungsrecht oder Mietverhältnis ist bei der Dauerbemessung berücksichtigt"
      (.all [measuredHousingDuration f, otherHousingRight f]),
    branch s "total-personal-custody-last-resort" [fullPersonalCareId, custodyWithdrawalId]
      "Beim Entzug der gesamten Personensorge ist die gesetzliche Grenze zu anderen Maßnahmen berücksichtigt"
      (.all [removalOfEntirePersonalCare f, narrowerMeasuresInsufficient f])]

def propertyInventoryBranches (s : String) (f : PropertyInventoryFacts) (t : Tick) : List (Branch String) :=
  [branch s "may-order-inventory" [inventoryAndAccountsId] "Gericht kann zur Vermögenssicherung ein Verzeichnis anordnen"
      (courtMayRequireInventoryAndAccounts f),
    branch s "may-require-accounting" [inventoryAndAccountsId] "Gericht kann zur Vermögenssicherung Rechnungslegung anordnen"
      (courtMayRequireInventoryAndAccounts f),
    branch s "court-inventory-ordered" [inventoryAndAccountsId] "Die Anordnung zur Einreichung eines Verzeichnisses ist wirksam"
      (courtOrderedInventory f t),
    branch s "court-accounting-ordered" [inventoryAndAccountsId] "Die Anordnung zur Rechnungslegung ist wirksam"
      (courtOrderedAccounting f t),
    branch s "assurance-required" [attestInventoryId] "Das Verzeichnis ist mit der Versicherung der Richtigkeit und Vollständigkeit zu versehen"
      (statutoryInventoryAssurance f t),
    branch s "assurance-provided" [attestInventoryId] "Die vorgeschriebene Versicherung ist tatsächlich beigefügt"
      (.all [statutoryInventoryAssurance f t, f.inventoryWasSubmitted.byCutoff attestInventoryId "Verzeichnis eingereicht" t,
        fact attestInventoryId "Richtigkeit und Vollständigkeit wurden versichert" f.confirmsAccuracyAndCompleteness]),
    branch s "may-order-official-recording" [recorderIfInadequateId]
      "Wegen des ungenügenden Verzeichnisses kann das Gericht eine behördliche, amtliche oder notarielle Aufnahme anordnen"
      (courtMayAssignRecorderForInadequacy f t),
    branch s "recorder-appointment-effective" [recorderIfInadequateId] "Die zuständige Stelle oder Amtsperson ist wirksam bestellt"
      (appointedRecorderForInadequacy f t)]

def financialBranches (s : String) (f : FinancialProtectionFacts) (t : Tick) : List (Branch String) :=
  [branch s "may-direct-investment" [placeChildMoneyId] "Gericht kann eine bestimmte Anlageweise für das Geld des Kindes anordnen"
      (courtMayDirectMoney f),
    branch s "may-control-withdrawal" [withdrawalApprovalId] "Gericht kann Abhebung von gerichtlicher Genehmigung abhängig machen"
      (courtMayDirectMoney f),
    branch s "investment-direction-binding" [placeChildMoneyId] "Gerichtlich bestimmte Anlageweise für das Kindesgeld ist verbindlich"
      (investmentDirectionBinds f t),
    branch s "withdrawal-control-binding" [withdrawalApprovalId] "Die Abhebung bedarf nach der wirksamen Anordnung der gerichtlichen Genehmigung"
      (withdrawalNeedsApproval f t),
    branch s "may-impose-securities-duty" [securitiesObligationsId]
      "Gericht kann dem vertretenden Elternteil die konkret bezeichnete Schutzpflicht nach §§ 1843 bis 1845 auferlegen"
      (courtMayImposeSecuritiesDuty f),
    branch s "securities-duty-effective" [securitiesObligationsId] "Gerichtlich auferlegte Schutzpflicht für den Wertgegenstand ist wirksam"
      (securitiesDutyEffective f t),
    branch s "institution-requirements" [financialInstitutionId] "Die Voraussetzungen an das Kreditinstitut gelten entsprechend"
      (institutionRequirementsApply f t),
    branch s "institution-requirements-met" [financialInstitutionId] "Anforderungen zum institutionellen Schutz sind rechtlich erfüllt"
      (.all [institutionRequirementsApply f t,
        fact financialInstitutionId "Einschlägige Sicherungseinrichtung erfüllt die gesetzliche Anforderung" f.institutionProtectsInvestmentAsRequired]),
    branch s "disposal-approval" [disposalApprovalId]
      "Für die konkret bezeichnete Verfügung oder Verpflichtung ist entsprechend § 1849 Absatz 1 eine Genehmigung erforderlich"
      (dispositionRequiresApproval f t),
    branch s "disposal-approved" [disposalApprovalId] "Gerichtliche Genehmigung des bezeichneten Vorgangs ist wirksam"
      (.all [dispositionRequiresApproval f t,
        f.disposalApprovedSeparately.byCutoff disposalApprovalId "Wirksame Genehmigung gerade dieses Vorgangs liegt vor" t])]

def securityBranches (s : String) (f : SecurityFacts) (m : MeasureFacts) (t : Tick) : List (Branch String) :=
  [branch s "may-require-security" [imposeSecurityId] "Gericht kann vom gefährdenden Elternteil Sicherheit für das erfasste Kindesvermögen verlangen"
      (courtMayRequireSecurity f),
    branch s "security-order-effective" [imposeSecurityId] "Gerichtlich auferlegte Pflicht zur Sicherheitsleistung ist wirksam"
      (securityDutyEffective f t),
    branch s "discretion-kind-and-extent" [discretionId] "Art und Umfang der Sicherheitsleistung stehen im gerichtlichen Ermessen"
      (courtMayRequireSecurity f),
    branch s "discretion-exercised" [discretionId] "Das Gericht hat Art und Umfang der Sicherheit in der Anordnung rechtlich bestimmt"
      (discretionarySecurityScopeDetermined f t),
    branch s "security-order-replaces-child" [substituteChildParticipationId]
      "Bei Bestellung oder Aufhebung der Sicherheit ersetzt die gerichtliche Anordnung die Mitwirkung des Kindes"
      (childParticipationReplaced f t),
    branch s "security-enforcement-restricted" [securityEnforcementId]
      "Die Erzwingung der aufgegebenen Sicherheitsleistung ist auf einen zulässigen Entzug der Vermögenssorge beschränkt"
      (securityDutyEffective f t),
    branch s "security-enforcement-via-withdrawal" [securityEnforcementId, custodyWithdrawalId, protectionDutyId]
      "Für gerade diesen Entzug von Vermögenssorge als Mittel zur Erzwingung liegen die rechtlichen Voraussetzungen vor"
      (securityMayBeEnforcedBy f m t)]

private def necessaryExpense : ReimbursementFacts := {
  actualParentExpense := .yes, careArea := .property, parentsMayConsiderNecessary := .yes,
  chargedToParentsIndependently := .no }

private def childAssetIncome : IncomeFacts := {
  selectedIncomeBelongsToChild := .yes, kind := .incomeOfAssets, recipient := .child,
  neededForProperAssetManagement := .no, neededForChildMaintenance := .yes,
  assetIncomeDoesNotCoverChildMaintenance := .no, selectedPortionNeededForShortfall := .no,
  selfEmploymentCoveredBy112 := .no, siblingIsMinor := .no, equitableConsideringPropertyAndEarnings := .no }

private def workForShortfall : IncomeFacts := {
  childAssetIncome with
  kind := .workIncome, assetIncomeDoesNotCoverChildMaintenance := .yes,
  selectedPortionNeededForShortfall := .yes }

private def businessForShortfall : IncomeFacts := {
  workForShortfall with kind := .selfEmploymentIncome, selfEmploymentCoveredBy112 := .yes }

private def surplusForParent : IncomeFacts := {
  childAssetIncome with recipient := .parent, neededForChildMaintenance := .no, equitableConsideringPropertyAndEarnings := .yes }

private def surplusForSibling : IncomeFacts := { surplusForParent with recipient := .sibling, siblingIsMinor := .yes }

private def actualOwnCare : LiabilityFacts := {
  parentExercisedParentalCare := .yes, dutyOwedToThisChild := .yes, fallsBelowCareNormallyUsedInOwnAffairs := .no,
  grossNegligence := .no, sameSpecificDamage := .yes, twoDistinctLegalParentsEstablished := .yes,
  firstParentResponsibleForThatDamage := .no, secondParentResponsibleForThatDamage := .no }

private def bothResponsible : LiabilityFacts := {
  actualOwnCare with
  fallsBelowCareNormallyUsedInOwnAffairs := .yes,
  firstParentResponsibleForThatDamage := .yes, secondParentResponsibleForThatDamage := .yes }

private def presumedPropertyDanger : ProtectionFacts := {
  identifiedChildInCase := .yes, physicalWelfareAtRisk := .no, intellectualWelfareAtRisk := .no,
  emotionalWelfareAtRisk := .no, directlyEstablishedPropertyRisk := .unknown,
  parentalCustodyHolderRelevant := .yes, holderViolatesChildMaintenanceDuty := .no,
  holderViolatesAssetAdministrationDuty := .yes, holderDisobeysRelevantCourtOrder := .no,
  ordinaryPropertyInferenceCarries := .yes, parentsCanAvertDanger := .no, parentsWillingToAvertDanger := .yes }

private def rebuttedRisk : ProtectionFacts := { presumedPropertyDanger with directlyEstablishedPropertyRisk := .no }

private def clearedBreach : ProtectionFacts := { presumedPropertyDanger with holderViolatesAssetAdministrationDuty := .no }

private def concretePhysicalRisk : ProtectionFacts := {
  rebuttedRisk with physicalWelfareAtRisk := .yes, parentsCanAvertDanger := .yes, parentsWillingToAvertDanger := .no }

private def ordinaryProtectiveMeasure : MeasureFacts := {
  kind := .requirePublicAssistance, target := .parent, targetAndCaseMatched := .yes, careArea := .personal,
  measureNecessaryToAvertDanger := .yes, separatesChildFromParentalFamily := .no,
  adequatePublicHelp := .yes, adequateOtherNonseparatingMeasure := .no, lessIntrusiveMeasuresFailed := .no,
  lessIntrusiveMeasuresExpectedInsufficient := .no, housingTitle := .none,
  durationAssessmentConsideredHousingTitle := .no, effectiveOrder := noEvent, orderInForceForThisScope := .no }

private def familyHomeWithAid : MeasureFacts := { ordinaryProtectiveMeasure with kind := .prohibitFamilyHomeUse }

private def familyHomeWithoutAlternative : MeasureFacts := {
  familyHomeWithAid with
  adequatePublicHelp := .no, housingTitle := .ownership,
  durationAssessmentConsideredHousingTitle := .yes, effectiveOrder := Event.known 15,
  duration := .fixedEnd 25, orderInForceForThisScope := .yes }

private def otherHomeTenant : MeasureFacts := {
  familyHomeWithoutAlternative with
  kind := .prohibitOtherHomeUse, target := .thirdParty, housingTitle := .tenancy,
  duration := .indefinite }

private def temporarySeparation : MeasureFacts := {
  familyHomeWithoutAlternative with
  kind := .withdrawCustody .partialPersonal, separatesChildFromParentalFamily := .yes,
  housingTitle := .none, durationAssessmentConsideredHousingTitle := .no }

private def allPersonalNoGround : MeasureFacts := { ordinaryProtectiveMeasure with kind := .withdrawCustody .totalPersonal }

private def allPersonalGround : MeasureFacts := { allPersonalNoGround with lessIntrusiveMeasuresExpectedInsufficient := .yes }

private def contactThird : MeasureFacts := { ordinaryProtectiveMeasure with kind := .prohibitCommunication, target := .thirdParty }

private def takeoverProperty : MeasureFacts := {
  ordinaryProtectiveMeasure with kind := .withdrawCustody .partialProperty, careArea := .property }

private def insufficientInventory : PropertyInventoryFacts := {
  protection := presumedPropertyDanger, inventoryOrAccountsNeeded := .yes,
  inventoryOrderEffective := Event.known 11, accountingOrderEffective := Event.known 12,
  inventoryWasSubmitted := Event.known 14, submittedInventoryInadequate := .yes,
  confirmsAccuracyAndCompleteness := .no, recordingOrderEffective := Event.known 15,
  recorder := some .authority, recorderCompetent := .yes }

private def unfiledInventory : PropertyInventoryFacts := {
  insufficientInventory with
  inventoryWasSubmitted := noEvent, submittedInventoryInadequate := .unknown,
  recordingOrderEffective := noEvent, recorder := none, recorderCompetent := .no }

private def protectsMoney : FinancialProtectionFacts := {
  protection := presumedPropertyDanger, childOwnsSubjectAsset := .yes, assetKind := .savings,
  associatedSafeguardNecessary := .yes, investmentOrderEffective := Event.known 11,
  withdrawalControlEffective := Event.known 12, parentRepresentsChildForAsset := .yes,
  referredDutyKind := .other, referredDutyAppliesForAsset := .no, orderForReferredDutyEffective := noEvent,
  statutoryInstitutionRequirementApplies := .no, institutionProtectsInvestmentAsRequired := .no,
  statutoryDispositionCovered1849One := .no, disposalApprovedSeparately := noEvent }

private def protectsSecurities : FinancialProtectionFacts := {
  protectsMoney with
  assetKind := .depotSecurity, referredDutyKind := .safeKeeping1843, referredDutyAppliesForAsset := .yes,
  investmentOrderEffective := noEvent, withdrawalControlEffective := noEvent,
  orderForReferredDutyEffective := Event.known 15, statutoryInstitutionRequirementApplies := .yes,
  institutionProtectsInvestmentAsRequired := .yes, statutoryDispositionCovered1849One := .yes,
  disposalApprovedSeparately := Event.known 19 }

private def protectsValuable : FinancialProtectionFacts := {
  protectsSecurities with
  assetKind := .valuable, referredDutyKind := .valuablesSafekeeping1844,
  statutoryInstitutionRequirementApplies := .no, institutionProtectsInvestmentAsRequired := .unknown }

private def protectedSecurity : SecurityFacts := {
  protection := presumedPropertyDanger, addressedParentEndangersAssets := .yes,
  riskAffectsAssetUnderThatParentsManagement := .yes, securityNecessaryForChildAssets := .yes,
  securityOrderEffective := Event.known 13, discretionaryKindAndExtentDetermined := .yes,
  operation := .create, operationCoveredByOrder := .yes, securityNotProvided := .yes,
  withdrawalTargetIsSameParent := .yes }

private def causedCosts : CostsFacts := {
  protectiveOrderEffective := Event.known 15, parentLegallyCausedOrderedMeasure := .yes,
  costsIncurredByOrderedMeasure := .yes }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem reimbursementCases :
    (reimbursementClaim necessaryExpense).established = true ∧
    (reimbursementClaim { necessaryExpense with careArea := .personal }).established = true ∧
    (reimbursementClaim { necessaryExpense with chargedToParentsIndependently := .yes }).established false = true ∧
    (reimbursementClaim { necessaryExpense with parentsMayConsiderNecessary := .no }).established false = true ∧
    unresolved (reimbursementClaim { necessaryExpense with chargedToParentsIndependently := .unknown }) = true := by decide

theorem incomePriorityCases :
    (assetIncomeMustCoverChild childAssetIncome).established = true ∧
    (assetIncomeMustCoverChild { childAssetIncome with neededForProperAssetManagement := .yes }).established false = true ∧
    (earningsCanCoverChildShortfall workForShortfall).established = true ∧
    (earningsCanCoverChildShortfall { workForShortfall with selectedPortionNeededForShortfall := .no }).established false = true ∧
    (earningsCanCoverChildShortfall { workForShortfall with assetIncomeDoesNotCoverChildMaintenance := .no }).established false = true ∧
    (earningsCanCoverChildShortfall businessForShortfall).established = true ∧
    (earningsCanCoverChildShortfall { businessForShortfall with selfEmploymentCoveredBy112 := .no }).established false = true ∧
    (surplusCanMaintainOtherFamily surplusForParent).established = true ∧
    (surplusCanMaintainOtherFamily surplusForSibling).established = true ∧
    (surplusCanMaintainOtherFamily { surplusForSibling with siblingIsMinor := .no }).established false = true ∧
    (surplusCanMaintainOtherFamily { surplusForParent with kind := .workIncome }).established false = true ∧
    unresolved (surplusCanMaintainOtherFamily { surplusForParent with equitableConsideringPropertyAndEarnings := .unknown }) = true := by decide

theorem ownStandardAndJointLiabilityCases :
    (ownCareStandardApplies actualOwnCare).established = true ∧
    (faultUnderOwnCareStandard actualOwnCare).established false = true ∧
    (faultUnderOwnCareStandard { actualOwnCare with grossNegligence := .yes }).established = true ∧
    (parentsJointlyLiable bothResponsible).established = true ∧
    (parentsJointlyLiable { bothResponsible with secondParentResponsibleForThatDamage := .no }).established false = true ∧
    (parentsJointlyLiable { bothResponsible with twoDistinctLegalParentsEstablished := .no }).established false = true ∧
    unresolved (parentsJointlyLiable { bothResponsible with twoDistinctLegalParentsEstablished := .unknown }) = true := by decide

theorem riskAndParentalProtectionCases :
    (propertyRiskPresumed presumedPropertyDanger).established = true ∧
    (familyCourtMustProtect presumedPropertyDanger).established = true ∧
    (propertyRiskPresumed rebuttedRisk).established false = true ∧ (familyCourtMustProtect rebuttedRisk).established false = true ∧
    unresolved (familyCourtMustProtect clearedBreach) = true ∧
    (familyCourtMustProtect { presumedPropertyDanger with parentsCanAvertDanger := .yes }).established false = true ∧
    (familyCourtMustProtect concretePhysicalRisk).established = true ∧
    (familyCourtMustProtect { concretePhysicalRisk with physicalWelfareAtRisk := .no, intellectualWelfareAtRisk := .yes }).established = true ∧
    (familyCourtMustProtect { concretePhysicalRisk with physicalWelfareAtRisk := .no, emotionalWelfareAtRisk := .yes }).established = true := by decide

theorem measureAlternativesAndTargetsCases :
    (courtMayUseMeasure concretePhysicalRisk ordinaryProtectiveMeasure).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk familyHomeWithAid).established false = true ∧
    (courtMayUseMeasure concretePhysicalRisk familyHomeWithoutAlternative).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk temporarySeparation).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk { temporarySeparation with adequatePublicHelp := .yes }).established false = true ∧
    (courtMayUseMeasure concretePhysicalRisk allPersonalNoGround).established false = true ∧
    (courtMayUseMeasure concretePhysicalRisk allPersonalGround).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk { allPersonalNoGround with lessIntrusiveMeasuresFailed := .yes }).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk contactThird).established = true ∧
    (courtMayUseMeasure concretePhysicalRisk { contactThird with careArea := .property }).established false = true ∧
    (courtMayUseMeasure concretePhysicalRisk { contactThird with kind := .withdrawCustody .partialPersonal }).established false = true ∧
    unresolved (courtMayUseMeasure concretePhysicalRisk { ordinaryProtectiveMeasure with kind := .outsideListedKinds }) = true := by decide

theorem housingRightsAndTemporalCases :
    (measuredHousingDuration familyHomeWithoutAlternative).established = true ∧
    (primaryHousingRight familyHomeWithoutAlternative).established = true ∧
    (otherHousingRight otherHomeTenant).established = true ∧
    (protectiveOrderInForce familyHomeWithoutAlternative 14).established false = true ∧
    (protectiveOrderInForce familyHomeWithoutAlternative 15).established = true ∧
    (protectiveOrderInForce familyHomeWithoutAlternative 25).established = true ∧
    (protectiveOrderInForce familyHomeWithoutAlternative 26).established false = true ∧
    (protectiveOrderInForce otherHomeTenant 26).established = true := by decide

theorem officialInventoryCases :
    (courtMayRequireInventoryAndAccounts insufficientInventory).established = true ∧
    (courtOrderedAccounting insufficientInventory 11).established false = true ∧
    (statutoryInventoryAssurance insufficientInventory 11).established = true ∧
    (courtMayAssignRecorderForInadequacy unfiledInventory 15).established false = true ∧
    (courtMayAssignRecorderForInadequacy insufficientInventory 14).established = true ∧
    (appointedRecorderForInadequacy insufficientInventory 14).established false = true ∧
    (appointedRecorderForInadequacy insufficientInventory 15).established = true := by decide

theorem investmentAndSecuritiesCases :
    (courtMayDirectMoney protectsMoney).established = true ∧
    (investmentDirectionBinds protectsMoney 11).established = true ∧ (withdrawalNeedsApproval protectsMoney 11).established false = true ∧
    (withdrawalNeedsApproval protectsMoney 12).established = true ∧
    (courtMayImposeSecuritiesDuty protectsSecurities).established = true ∧
    (courtMayImposeSecuritiesDuty { protectsSecurities with parentRepresentsChildForAsset := .no }).established false = true ∧
    (courtMayImposeSecuritiesDuty protectsValuable).established = true ∧
    (securitiesDutyEffective protectsSecurities 14).established false = true ∧
    (institutionRequirementsApply protectsSecurities 15).established = true ∧
    (dispositionRequiresApproval protectsSecurities 15).established = true := by decide

theorem securityAndCostsCases :
    (courtMayRequireSecurity protectedSecurity).established = true ∧
    (courtMayRequireSecurity { protectedSecurity with riskAffectsAssetUnderThatParentsManagement := .no }).established false = true ∧
    (childParticipationReplaced protectedSecurity 13).established = true ∧
    (childParticipationReplaced { protectedSecurity with operation := .release } 13).established = true ∧
    (childParticipationReplaced { protectedSecurity with operation := .other } 13).established false = true ∧
    (securityMayBeEnforcedBy protectedSecurity takeoverProperty 12).established false = true ∧
    (securityMayBeEnforcedBy protectedSecurity takeoverProperty 13).established = true ∧
    (securityMayBeEnforcedBy protectedSecurity allPersonalGround 13).established false = true ∧
    (securityMayBeEnforcedBy { protectedSecurity with withdrawalTargetIsSameParent := .no } takeoverProperty 13).established false = true ∧
    (parentBearsProtectiveCosts causedCosts 15).established = true ∧
    (parentBearsProtectiveCosts { causedCosts with parentLegallyCausedOrderedMeasure := .no } 15).established false = true := by decide

/-- Die als einschlägig belegte Subsidiaritätsgrenze sperrt im Modell eine trennende
    Schutzmaßnahme, wenn fachlich ausreichende öffentliche Hilfe belegt ist. -/
theorem adequatePublicHelpBlocksSeparation (p : ProtectionFacts) (f : MeasureFacts) :
    (stricterAlternativeCheckApplies f).Holds true → f.adequatePublicHelp = .yes →
    (courtMayUseMeasure p f).Holds false := by
  intro applies help
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨applies, Or.inl help⟩))))

private def demo (id description : String) (findings : List (Branch String)) (t : Tick := 20) : PackageCase :=
  { id, description, findings, asOf := some t }

private def expenseCase (id text : String) (f : ReimbursementFacts) : PackageCase :=
  demo id text (reimbursementBranches "Aufwendung A für Kind K" f)

private def incomeCase (id text : String) (f : IncomeFacts) : PackageCase :=
  demo id text (incomeBranches "Einkunftsanteil E des Kindes K" f)

private def liabilityCase (id text : String) (f : LiabilityFacts) : PackageCase :=
  demo id text (liabilityBranches "Elterliche Verantwortlichkeit für Schaden S des Kindes" f)

private def protectionCase (id text : String) (f : ProtectionFacts) : PackageCase :=
  demo id text (protectionBranches "Rechtlich eingeordnete Gefährdung des Kindes K" f)

private def measureCase (id text : String) (f : MeasureFacts) (t : Tick := 20)
    (risk : ProtectionFacts := concretePhysicalRisk) : PackageCase :=
  demo id text (protectionBranches "Rechtlich eingeordnete Gefährdung des Kindes K" risk ++
    measureBranches "Vorgeschlagene gerichtliche Maßnahme in der Sache von Kind K" risk f t) t

private def inventoryCase (id text : String) (f : PropertyInventoryFacts) (t : Tick := 20) : PackageCase :=
  demo id text (propertyInventoryBranches "Vermögensverzeichnis und Rechnungslegung für Kind K" f t) t

private def financeCase (id text : String) (f : FinancialProtectionFacts) (t : Tick := 20) : PackageCase :=
  demo id text (financialBranches "Gerichtlich geprüfter Vermögensgegenstand A des Kindes K" f t) t

private def securityCase (id text : String) (f : SecurityFacts) (m : MeasureFacts := takeoverProperty) (t : Tick := 20) : PackageCase :=
  demo id text (securityBranches "Sicherheitsleistung für Kindesvermögen A" f m t) t

def package : Package := {
  id := "care-administration-safeguards", title := "Aufwendungen, Sorgfalt und gerichtlicher Schutz nach §§ 1648–1667 BGB", cases := [
    expenseCase "SCHUTZ-EXPENSE-PROPERTY" "Aufwendung in der Vermögenssorge durfte für erforderlich gehalten werden und fällt den Eltern nicht selbst zur Last." necessaryExpense,
    expenseCase "SCHUTZ-EXPENSE-PERSONAL" "Gleiche Voraussetzungen einer Aufwendung in der Personensorge sind rechtlich festgestellt."
      { necessaryExpense with careArea := .personal },
    expenseCase "SCHUTZ-EXPENSE-OWN-BURDEN" "Aufwendung war aus Sicht der Eltern erforderlich, fällt ihnen rechtlich aber selbst zur Last."
      { necessaryExpense with chargedToParentsIndependently := .yes },
    expenseCase "SCHUTZ-EXPENSE-OPEN" "Ob die erforderliche Aufwendung den Eltern selbst zur Last fällt, ist offen."
      { necessaryExpense with chargedToParentsIndependently := .unknown },
    incomeCase "SCHUTZ-INCOME-ASSET-FOR-CHILD" "Der Vermögensertrag ist für den Kindesunterhalt verfügbar und wird dafür benötigt." childAssetIncome,
    incomeCase "SCHUTZ-INCOME-NEEDED-FOR-MANAGEMENT" "Der betrachtete Ertrag wird zur ordnungsmäßigen Vermögensverwaltung benötigt."
      { childAssetIncome with neededForProperAssetManagement := .yes },
    incomeCase "SCHUTZ-INCOME-WORK-SHORTFALL" "Der betrachtete Anteil des Arbeitseinkommens entspricht dem nach Vermögenserträgen verbleibenden Bedarf des Kindes." workForShortfall,
    incomeCase "SCHUTZ-INCOME-WORK-NO-SHORTFALL" "Vermögenserträge decken den Bedarf des Kindes. Die zusätzliche Verwendung von Arbeitseinkommen wird erwogen."
      { workForShortfall with assetIncomeDoesNotCoverChildMaintenance := .no, selectedPortionNeededForShortfall := .no },
    incomeCase "SCHUTZ-INCOME-BUSINESS-112" "Für die verbleibende Unterhaltslücke stehen Einkünfte aus wirksam gestattetem eigenem Erwerbsgeschäft zur Verfügung." businessForShortfall,
    incomeCase "SCHUTZ-INCOME-BUSINESS-OUTSIDE" "Die Gestattung nach § 112 umfasst dieses Erwerbsgeschäft ausdrücklich nicht."
      { businessForShortfall with selfEmploymentCoveredBy112 := .no },
    incomeCase "SCHUTZ-INCOME-PARENT-SURPLUS" "Verfügbarer Vermögensertrag übersteigt den Bedarf der Verwaltung und des Kindes. Einsatz für den Elternunterhalt ist als billig beurteilt." surplusForParent,
    incomeCase "SCHUTZ-INCOME-MINOR-SIBLING" "Der Überschuss wird im Rahmen der festgestellten Billigkeit für ein minderjähriges Geschwister betrachtet." surplusForSibling,
    incomeCase "SCHUTZ-INCOME-ADULT-SIBLING" "Das Geschwister ist bereits volljährig."
      { surplusForSibling with siblingIsMinor := .no },
    incomeCase "SCHUTZ-INCOME-EQUITY-OPEN" "Ob die Verwendung des Überschusses für den Elternunterhalt den Vermögens- und Erwerbsverhältnissen angemessen ist, bleibt offen."
      { surplusForParent with equitableConsideringPropertyAndEarnings := .unknown },
    liabilityCase "SCHUTZ-RISK-OWN-CARE" "Der Elternteil wahrte die gewöhnliche Sorgfalt in eigenen Angelegenheiten. Grobe Fahrlässigkeit liegt ausdrücklich nicht vor." actualOwnCare,
    liabilityCase "SCHUTZ-RISK-GROSS-NEGLIGENCE" "Trotz gewöhnlicher Eigenpraxis liegt im Fall grobe Fahrlässigkeit vor."
      { actualOwnCare with grossNegligence := .yes },
    liabilityCase "SCHUTZ-RISK-JOINT-LIABILITY" "Beide Eltern sind gesondert für denselben Schaden des Kindes verantwortlich." bothResponsible,
    liabilityCase "SCHUTZ-RISK-ADOPTIVE-PARENTS" "Zwei gemeinsam adoptierende rechtliche Eltern sind für denselben Schaden des Kindes verantwortlich." bothResponsible,
    liabilityCase "SCHUTZ-RISK-ONE-RESPONSIBLE" "Für denselben Schaden ist nur ein Elternteil verantwortlich."
      { bothResponsible with secondParentResponsibleForThatDamage := .no },
    protectionCase "SCHUTZ-PROPERTY-RISK-PREVIEW" "Vermögenssorgepflicht wurde verletzt. Die tragfähige Regelannahme begründet Gefährdung und die Eltern können diese nicht abwenden." presumedPropertyDanger,
    protectionCase "SCHUTZ-PROPERTY-RISK-NONCOMPLIANCE" "Die auf Vermögenssorge bezogene gerichtliche Anordnung wurde missachtet. Die Regelannahme ist im Einzelfall tragfähig."
      { presumedPropertyDanger with holderViolatesAssetAdministrationDuty := .no, holderDisobeysRelevantCourtOrder := .yes },
    protectionCase "SCHUTZ-PROPERTY-RISK-MAINTENANCE" "Der Inhaber der Vermögenssorge verletzt seine Unterhaltspflicht gegenüber dem Kind. Die Regelannahme ist tragfähig."
      { presumedPropertyDanger with holderViolatesAssetAdministrationDuty := .no, holderViolatesChildMaintenanceDuty := .yes },
    protectionCase "SCHUTZ-PROPERTY-RISK-REBUTTED" "Trotz Pflichtverstoßes ist Gefahr für Kindesvermögen nach Einzelfallprüfung ausgeschlossen." rebuttedRisk,
    protectionCase "SCHUTZ-PROPERTY-RISK-OPEN" "Kein Regelbeispiel ist nachgewiesen. Ob unmittelbar eine Vermögensgefährdung festgestellt werden kann, ist offen." clearedBreach,
    protectionCase "SCHUTZ-PARENTS-CAN-PROTECT" "Die Eltern sind willens und in der Lage, die festgestellte Gefahr abzuwenden."
      { presumedPropertyDanger with parentsCanAvertDanger := .yes },
    protectionCase "SCHUTZ-INTELLECTUAL-RISK" "Gefahr für das geistige Wohl ist rechtlich festgestellt und wird von den Eltern nicht abgewendet."
      { concretePhysicalRisk with physicalWelfareAtRisk := .no, intellectualWelfareAtRisk := .yes },
    protectionCase "SCHUTZ-EMOTIONAL-RISK" "Gefahr für das seelische Wohl ist rechtlich festgestellt und wird von den Eltern nicht abgewendet."
      { concretePhysicalRisk with physicalWelfareAtRisk := .no, emotionalWelfareAtRisk := .yes },
    measureCase "SCHUTZ-MEASURE-AID" "Geeignete öffentliche Hilfe kann durch eine nicht trennende gerichtliche Maßnahme in Anspruch genommen werden." ordinaryProtectiveMeasure,
    measureCase "SCHUTZ-MEASURE-OUTSIDE-CATALOG" "Die rechtlich betrachtete Maßnahme fällt außerhalb der sechs hier geprüften gesetzlichen Beispiele. Ihre rechtliche Einordnung bleibt offen."
      { ordinaryProtectiveMeasure with kind := .outsideListedKinds },
    measureCase "SCHUTZ-MEASURE-SCHOOL" "Konkrete Schutzmaßnahme zur Sicherstellung der Schulpflicht ist rechtlich erforderlich."
      { ordinaryProtectiveMeasure with kind := .requireSchoolAttendance },
    measureCase "SCHUTZ-MEASURE-FAMILY-HOME-AID" "Für ein Verbot der Familienwohnungsnutzung steht eine geeignete öffentliche Hilfe zur Verfügung." familyHomeWithAid,
    measureCase "SCHUTZ-MEASURE-FAMILY-HOME-TITLE" "Andere geeignete Mittel sind ausgeschlossen. Das Eigentum an der Familienwohnung wird bei der Dauerbemessung berücksichtigt." familyHomeWithoutAlternative,
    measureCase "SCHUTZ-MEASURE-FAMILY-HOME-END" "Der rechtlich bestimmte letzte Wirkungszeitpunkt der befristeten Maßnahme ist verstrichen." familyHomeWithoutAlternative 26,
    measureCase "SCHUTZ-MEASURE-THIRD-TENANCY" "Der Dritte ist Mieter der betroffenen Wohnung. Die rechtliche Vorgabe zur Berücksichtigung der Miete bei der Dauer wird erfüllt." otherHomeTenant,
    measureCase "SCHUTZ-MEASURE-SEPARATION" "Trennende Maßnahme ist erforderlich. Geeignete öffentliche und sonstige Hilfen sind ausgeschlossen." temporarySeparation,
    measureCase "SCHUTZ-MEASURE-SEPARATION-HELP" "Geeignete öffentliche Hilfe könnte die Gefahr ohne Trennung abwenden."
      { temporarySeparation with adequatePublicHelp := .yes, effectiveOrder := noEvent, orderInForceForThisScope := .no },
    measureCase "SCHUTZ-MEASURE-TOTAL-INSUFFICIENT" "Andere Maßnahmen reichen nach rechtlicher Einschätzung zur Gefahrabwendung nicht aus." allPersonalGround,
    measureCase "SCHUTZ-MEASURE-TOTAL-FAILED" "Andere geeignete Maßnahmen sind bereits erfolglos geblieben."
      { allPersonalNoGround with lessIntrusiveMeasuresFailed := .yes },
    measureCase "SCHUTZ-MEASURE-TOTAL-BLOCKED" "Für den Entzug der gesamten Personensorge ist die strengere Voraussetzung anderer unzureichender Maßnahmen ausdrücklich verneint." allPersonalNoGround,
    measureCase "SCHUTZ-MEASURE-THIRD-CONTACT" "Personensorgerechtlich erforderliche Kontaktregelung betrifft einen rechtlich zugeordneten Dritten." contactThird,
    measureCase "SCHUTZ-MEASURE-THIRD-PROPERTY" "Der Versuch einer Maßnahme gegen einen Dritten betrifft eine reine Vermögenssorgefrage."
      { contactThird with careArea := .property },
    measureCase "SCHUTZ-MEASURE-REPLACE" "Als erforderliche gerichtliche Maßnahme ist die Ersetzung einer konkret zugeordneten Sorgeerklärung geprüft."
      { ordinaryProtectiveMeasure with kind := .substituteCustodyDeclaration },
    measureCase "SCHUTZ-MEASURE-PROXIMITY" "Die rechtlich betrachtete Schutzmaßnahme begrenzt den Aufenthalt in einem gerichtlich umgrenzten Wohnungsbereich."
      { ordinaryProtectiveMeasure with kind := .prohibitPresenceNearby },
    measureCase "SCHUTZ-MEASURE-PLACES" "Das Familiengericht prüft ein Verbot bezüglich gesetzlich erfasster regelmäßiger Aufenthaltsorte."
      { ordinaryProtectiveMeasure with kind := .prohibitFrequentedPlaces },
    measureCase "SCHUTZ-MEASURE-MEETING" "Das Familiengericht prüft ein Verbot, ein Zusammentreffen mit dem Kind herbeizuführen."
      { ordinaryProtectiveMeasure with kind := .prohibitMeeting },
    inventoryCase "SCHUTZ-INVENTORY-INADEQUATE" "Verzeichnis und Rechnungslegung wurden wirksam angeordnet. Das eingereichte Verzeichnis ist ungenügend. Eine zuständige Stelle ist bestellt." insufficientInventory,
    inventoryCase "SCHUTZ-INVENTORY-NOT-FILED" "Für ein angeordnetes Verzeichnis liegt noch keine Einreichung vor. Die spezielle Rechtsfolge setzt ein ungenügend eingereichtes Verzeichnis voraus." unfiledInventory,
    financeCase "SCHUTZ-MONEY-DIRECTIONS" "Für Kindesgeld wurden gerichtliche Anlagevorgabe und Genehmigungskontrolle bei Abhebung wirksam angeordnet." protectsMoney,
    financeCase "SCHUTZ-MONEY-TEMPORAL" "Die Anlagevorgabe ist bereits wirksam, die Anordnung des Genehmigungsvorbehalts tritt erst später ein." protectsMoney 11,
    financeCase "SCHUTZ-SECURITIES" "Vertretungsberechtigtem Elternteil sind gesetzlich bezeichnete Schutzpflichten für ein Wertpapier auferlegt. Über die gesondert geordnete Verfügung liegt eine Genehmigung vor." protectsSecurities,
    financeCase "SCHUTZ-VALUABLE" "Eine für einen Wertgegenstand nach § 1844 rechtlich eingeordnete Pflicht wurde wirksam angeordnet." protectsValuable,
    financeCase "SCHUTZ-SECURITIES-RESTRICTION" "Eine rechtlich nach § 1845 eingeordnete beschränkende Vereinbarung ist gerichtlich auferlegt."
      { protectsSecurities with referredDutyKind := .restrictionAgreement1845 },
    financeCase "SCHUTZ-NONREPRESENTING-PARENT" "Elternteil vertritt das Kind für diesen Vermögensgegenstand ausdrücklich nicht."
      { protectsSecurities with parentRepresentsChildForAsset := .no, orderForReferredDutyEffective := noEvent },
    securityCase "SCHUTZ-SECURITY-PROPERTY-WITHDRAWAL" "Gefährdender Elternteil hat wirksam auferlegte Sicherheit nicht geleistet. Voraussetzungen einer teilweisen Entziehung der Vermögenssorge sind konkret belegt." protectedSecurity,
    securityCase "SCHUTZ-SECURITY-PERSONAL-WITHDRAWAL" "Anstelle des rechtlich bezeichneten Vermögenssorgeentzugs wird ein Personensorgeentzug als Erzwingungsmittel geprüft." protectedSecurity allPersonalGround,
    securityCase "SCHUTZ-SECURITY-BEFORE-ORDER" "Die auf einen späteren Zeitpunkt datierte Anordnung ist zum Bezugszeitpunkt noch nicht wirksam." protectedSecurity takeoverProperty 12,
    securityCase "SCHUTZ-SECURITY-RELEASE" "Eine gerichtliche Anordnung erfasst die Aufhebung der Sicherheit und ersetzt dabei die gesetzlich bezeichnete Mitwirkung des Kindes."
      { protectedSecurity with operation := .release, securityNotProvided := .no },
    demo "SCHUTZ-COSTS-CAUSED" "Der bezeichnete Elternteil hat die Maßnahme veranlasst. Die Kosten sind dieser Anordnung rechtlich zugeordnet."
      [branch "Kosten der gerichtlichen Maßnahme K" "parent-caused-costs" [protectiveCostsId]
        "Veranlassender Elternteil trägt die Kosten der angeordneten Maßnahme" (parentBearsProtectiveCosts causedCosts 20)],
    demo "SCHUTZ-COSTS-NOT-CAUSED" "Der bezeichnete andere Elternteil hat die angeordnete Maßnahme ausdrücklich nicht veranlasst."
      [branch "Kosten der gerichtlichen Maßnahme K" "parent-caused-costs" [protectiveCostsId]
        "Veranlassender Elternteil trägt die Kosten der angeordneten Maßnahme"
        (parentBearsProtectiveCosts { causedCosts with parentLegallyCausedOrderedMeasure := .no } 20)]] }

end GermanLegalLean.BGB.CareAdministrationSafeguards
