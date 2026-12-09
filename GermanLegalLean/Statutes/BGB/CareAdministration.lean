import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.CareAdministration

open KinshipAndParentage (Event)

private def parentExclusionId := "bgb.1638.1.1.excluded-parent-administration"
private def surrogatesId := "bgb.1638.2.1.surrogate-assets"
private def otherParentManagesId := "bgb.1638.3.1.other-parent-administers"
private def otherParentRepresentsId := "bgb.1638.3.2.other-parent-represents"
private def administrateByDirectionsId := "bgb.1639.1.1.follow-disposition-directions"
private def modifyForDangerId := "bgb.1639.2.1.dispensation-for-danger"
private def donorConsentId := "bgb.1639.2.1.living-donor-consent"
private def replaceConsentId := "bgb.1639.2.1.court-replacement"
private def inventoryEstateId := "bgb.1640.1.1.estate-inventory"
private def inventoryOtherId := "bgb.1640.1.2.other-inventory"
private def householdSummaryId := "bgb.1640.1.3.household-total-value"
private def inventoryExceptionsId := "bgb.1640.2.1.inventory-exceptions"
private def inventoryThresholdId := "bgb.1640.2.1.1.threshold-15000"
private def inventoryContraryDirectionId := "bgb.1640.2.1.2.contrary-donor-direction"
private def inventoryCourtId := "bgb.1640.3.1.court-inventory-order"
private def giftBanId := "bgb.1641.1.gift-ban"
private def giftExceptionId := "bgb.1641.2.duty-or-decency-gift"
private def investMoneyId := "bgb.1642.1.economic-investment"
private def heldForExpensesId := "bgb.1642.1.held-for-expenses"
private def parentalCourtApprovalId := "bgb.1643.1.1.parental-court-approval"
private def lienExceptionId := "bgb.1643.2.1.land-charge-exception"
private def waiverAfterParentId := "bgb.1643.3.1.successive-calling"
private def estatePartitionId := "bgb.1643.3.2.partition-and-exit"
private def ongoingContractId := "bgb.1643.4.1.recurring-contract-after-majority"
private def recurringExceptionsId := "bgb.1643.4.2.recurring-exceptions"
private def trainingContractId := "bgb.1643.4.2.1.training-service-employment"
private def smallContractId := "bgb.1643.4.2.2.little-economic-significance"
private def rightToExitContractId := "bgb.1643.4.2.3.termination-by-nineteen"
private def operatingLeaseId := "bgb.1643.4.3.no-1853-second-category"
private def noOtherApprovalId := "bgb.1643.5.1.no-1854-six-to-eight"
private def approveWhenWelfareId := "bgb.1644.1.1.court-approves-if-welfare-compatible"
private def exemptionsByCourtId := "bgb.1644.2.1.court-dispensation"
private def courtApprovalRecipientId := "bgb.1644.3.1.court-approval-recipient"
private def deferredContractApprovalId := "bgb.1644.3.1.deferred-contract-approval"
private def communicateDecisionId := "bgb.1644.3.1.communication-of-decision"
private def demandDecisionId := "bgb.1644.3.1.second-month-period"
private def fictionalRefusalId := "bgb.1644.3.1.fictional-refusal"
private def withdrawalRightId := "bgb.1644.3.1.withdrawal-misstatement"
private def unilateralInvalidityId := "bgb.1644.3.1.unilateral-absence-of-approval"
private def rejectionId := "bgb.1644.3.1.unilateral-rejection"
private def unilateralToAuthorityId := "bgb.1644.3.1.unilateral-to-court-or-authority"
private def approvalFinalOrderId := "bgb.1644.3.1.effect-from-final-order"
private def suspendStatutoryPeriodId := "bgb.1644.3.1.suspension-until-final-decision"
private def courtCommunicationId := "bgb.1644.3.1.court-communicates-final-decision"
private def approvalByAdultId := "bgb.1644.3.2.adult-child-approval"
private def notifyBusinessId := "bgb.1645.1.notify-new-enterprise"
private def ownershipFromChildFundsId := "bgb.1646.1.1.ownership-acquired-with-child-funds"
private def ownAccountExceptionId := "bgb.1646.1.1.not-for-child-account"
private def securityFormsId := "bgb.1646.1.2.bearer-and-blank-endorsed-paper"
private def acquireOtherRightsId := "bgb.1646.2.1.transferable-rights"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive Parent where
  | mother | father
  deriving BEq, DecidableEq, Repr

inductive AcquisitionSource where
  | succession | gratuitousOnDeath | gratuitousLifetime | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive DirectionOrigin where
  | testament | givenAtTransfer | other | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ParentExclusion where
  | both | one (parent : Parent) | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive LinkToOriginalAsset where
  | original | rightBelongingToAsset | compensationForLossOrDamageOrTaking | relatedTransaction
  | outside | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AdministrationFacts where
  identifiedChildAcquired : Evidence := .unknown
  originalAcquisition : AcquisitionSource := .unknown
  originOfDirections : DirectionOrigin := .unknown
  dispositionsLegallyApply : Evidence := .unknown
  exclusion : ParentExclusion := .unknown
  assetLink : LinkToOriginalAsset := .unknown
  otherParentHoldsCareForThisAsset : Evidence := .unknown
  custodianAppointed : Event := {}
  custodianAssignmentIncludesAsset : Evidence := .unknown
  deriving Repr

def qualifyingAcquisitionAndDirection (f : AdministrationFacts) (source : String) : Guard :=
  .all [fact source "Kind hat das zugeordnete Ausgangsvermögen erworben" f.identifiedChildAcquired,
    fact source "Anordnung ist dem Erblasser oder Zuwendenden zugeordnet und rechtlich einschlägig" f.dispositionsLegallyApply,
    fact source "Erwerbs- und Anordnungsform entsprechen dem Gesetz" (match f.originalAcquisition, f.originOfDirections with
      | .disputed, _ | _, .disputed => .disputed
      | .unknown, _ | _, .unknown => .unknown
      | .succession, .testament | .gratuitousOnDeath, .givenAtTransfer | .gratuitousLifetime, .givenAtTransfer => .yes
      | _, _ => .no)]

def exclusionEvidence (f : AdministrationFacts) (predicate : ParentExclusion → Bool) : Evidence :=
  match f.exclusion with
  | .unknown => .unknown | .disputed => .disputed
  | value => if predicate value then .yes else .no

def originalAssetExcluded (f : AdministrationFacts) : Guard :=
  .all [qualifyingAcquisitionAndDirection f parentExclusionId,
    fact parentExclusionId "Erblasser oder Zuwendender verlangt den Ausschluss beider Eltern"
      (exclusionEvidence f (· == .both))]

def linkQualifies (f : AdministrationFacts) (includeOriginal : Bool) : Guard :=
  fact surrogatesId "Vermögensgegenstand gehört aufgrund eines gesetzlich bezeichneten Zusammenhangs zum selben Vermögen"
    (match f.assetLink with
      | .original => if includeOriginal then .yes else .no
      | .rightBelongingToAsset | .compensationForLossOrDamageOrTaking | .relatedTransaction => .yes
      | .outside => .no | .unknown => .unknown | .disputed => .disputed)

def parentsCannotAdministerAsset (f : AdministrationFacts) : Guard :=
  .all [originalAssetExcluded f, linkQualifies f true]

def parentsCannotAdministerSurrogate (f : AdministrationFacts) : Guard :=
  .all [originalAssetExcluded f, linkQualifies f false]

def otherParentAdministers (f : AdministrationFacts) (candidate : Parent) : Guard :=
  .all [qualifyingAcquisitionAndDirection f otherParentManagesId,
    fact otherParentManagesId "Ausschluss bestimmt gerade den anderen Elternteil" (exclusionEvidence f (fun exclusion =>
      match exclusion with | .one other => other != candidate | _ => false)),
    fact otherParentManagesId "Der verbleibende Elternteil übt insoweit rechtlich Sorge aus" f.otherParentHoldsCareForThisAsset,
    linkQualifies f true]

def otherParentRepresents (f : AdministrationFacts) (candidate : Parent) : Guard := otherParentAdministers f candidate

def designatedCustodianAdministers (f : AdministrationFacts) (t : Tick) : Guard :=
  .all [parentsCannotAdministerAsset f, f.custodianAppointed.byCutoff parentExclusionId "Ergänzungspfleger ist wirksam bestellt" t,
    fact parentExclusionId "Pflegschaft umfasst diesen Vermögensgegenstand" f.custodianAssignmentIncludesAsset]

structure DirectedManagementFacts where
  administration : AdministrationFacts := {}
  subjectToParentalManagement : Evidence := .unknown
  directionContainsAdministrationInstruction : Evidence := .unknown
  instructionWouldSubstantiallyEndangerAssets : Evidence := .unknown
  donorAlive : Evidence := .unknown
  donorConsentToDeviation : Event := {}
  donorPermanentlyUnableToDeclare : Evidence := .unknown
  donorWhereaboutsPermanentlyUnknown : Evidence := .unknown
  courtSetAsideInstruction : Event := {}
  courtReplacedDonorConsent : Event := {}
  deriving Repr

def validManagementInstruction (f : DirectedManagementFacts) : Guard :=
  .all [qualifyingAcquisitionAndDirection f.administration administrateByDirectionsId,
    fact administrateByDirectionsId "Elterliche Verwaltungszuständigkeit für den Gegenstand besteht"
      f.subjectToParentalManagement,
    fact administrateByDirectionsId "Konkrete inhaltliche Verwaltungsanordnung ist festgestellt"
      f.directionContainsAdministrationInstruction]

def dangerFromInstruction (f : DirectedManagementFacts) : Guard :=
  fact modifyForDangerId "Befolgung würde das Kindesvermögen erheblich gefährden" f.instructionWouldSubstantiallyEndangerAssets

def livingDonorContext (f : DirectedManagementFacts) : Guard :=
  .all [validManagementInstruction f, fact donorConsentId "Anordnung stammt von einem Zuwendenden und er lebt"
    (match f.administration.originOfDirections with
      | .givenAtTransfer => f.donorAlive | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def courtMaySetAsideInstruction (f : DirectedManagementFacts) : Guard :=
  .all [validManagementInstruction f, .deny (livingDonorContext f), dangerFromInstruction f]

def donorPermitsDeviation (f : DirectedManagementFacts) (t : Tick) : Guard :=
  .all [livingDonorContext f, f.donorConsentToDeviation.byCutoff donorConsentId "Zuwendender stimmt der Abweichung wirksam zu" t]

def courtMayReplaceDonorConsent (f : DirectedManagementFacts) : Guard :=
  .all [livingDonorContext f, dangerFromInstruction f,
    .any [fact replaceConsentId "Zuwendender ist dauerhaft zur Erklärung außerstande" f.donorPermanentlyUnableToDeclare,
      fact replaceConsentId "Aufenthalt des Zuwendenden ist dauerhaft unbekannt" f.donorWhereaboutsPermanentlyUnknown]]

def validCourtInstructionDeviation (f : DirectedManagementFacts) (t : Tick) : Guard :=
  .any [.all [courtMaySetAsideInstruction f,
      f.courtSetAsideInstruction.byCutoff modifyForDangerId "Wirksame gerichtliche Aufhebung der Anordnung" t],
    .all [courtMayReplaceDonorConsent f,
      f.courtReplacedDonorConsent.byCutoff replaceConsentId "Wirksame gerichtliche Ersetzung der Zustimmung" t]]

def dutyToFollowInstructions (f : DirectedManagementFacts) (t : Tick) : Guard :=
  .all [validManagementInstruction f, .deny (.any [donorPermitsDeviation f t, validCourtInstructionDeviation f t])]

inductive InventorySource where
  | estate | otherDeathRelated | maintenanceSubstitution | gratuitousTransfer | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ValueInEuroCents where
  | known (value : Nat) | unknown | disputed
  deriving Repr

inductive InventoryRecorder where
  | authority | official | notary
  deriving BEq, DecidableEq, Repr

structure InventoryFacts where
  legalParentManagementForAcquisition : Evidence := .unknown
  source : InventorySource := .unknown
  valueForWholeAcquisition : ValueInEuroCents := .unknown
  validContraryDirectionAppliesToAsset : Evidence := .unknown
  containsHouseholdGoods : Evidence := .unknown
  householdValueTogetherStated : Evidence := .unknown
  requiredOtherAssetsListed : Evidence := .unknown
  declarationOfAccuracyAndCompleteness : Evidence := .unknown
  properlyFiledWithCourt : Event := {}
  filingRequirementPastDue : Evidence := .unknown
  actualRecorder : Option InventoryRecorder := none
  recorderIsLegallyCompetent : Evidence := .unknown
  requiredCourtOrderEffective : Event := {}
  deriving Repr

def inventorySourceIs (f : InventoryFacts) (test : InventorySource → Bool) (source : String) : Guard :=
  fact source "Erwerb ist der bezeichneten gesetzlichen Fallgruppe zugeordnet" (match f.source with
    | .unknown => .unknown | .disputed => .disputed | value => if test value then .yes else .no)

def kindRequiresInventory (f : InventoryFacts) : Guard :=
  .all [fact inventoryEstateId "Gerade dieser Erwerb unterliegt elterlicher Verwaltung" f.legalParentManagementForAcquisition,
    inventorySourceIs f (· != .other) inventoryEstateId]

def valueAtMostFifteenThousand (f : InventoryFacts) : Guard :=
  fact inventoryThresholdId "Wert des gesamten Erwerbs übersteigt 15.000 Euro nicht" (match f.valueForWholeAcquisition with
    | .known cents => if cents ≤ 1500000 then .yes else .no | .unknown => .unknown | .disputed => .disputed)

def inventoryExceptions (f : InventoryFacts) : Guard :=
  .any [valueAtMostFifteenThousand f,
    fact inventoryContraryDirectionId "Eine wirksame abweichende Anordnung erfasst gerade diesen Erwerb"
      f.validContraryDirectionAppliesToAsset]

def inventoryRequired (f : InventoryFacts) : Guard := .all [kindRequiresInventory f, .deny (inventoryExceptions f)]

def inventoryFormAndContent (f : InventoryFacts) : Guard :=
  .all [fact inventoryEstateId "Die erforderlichen übrigen Vermögensgegenstände sind aufgenommen" f.requiredOtherAssetsListed,
    .any [absent householdSummaryId "Der erfasste Erwerb enthält Haushaltsgegenstände" f.containsHouseholdGoods,
      fact householdSummaryId "Haushaltsgegenstände sind mindestens mit ihrem Gesamtwert aufgenommen" f.householdValueTogetherStated],
    fact inventoryEstateId "Eltern versichern Richtigkeit und Vollständigkeit des Verzeichnisses"
      f.declarationOfAccuracyAndCompleteness]

def inventoryComplied (f : InventoryFacts) (t : Tick) : Guard :=
  .all [inventoryRequired f, inventoryFormAndContent f,
    f.properlyFiledWithCourt.byCutoff inventoryEstateId "Verzeichnis beim Familiengericht eingereicht" t]

def missingOrInadequateInventory (f : InventoryFacts) (t : Tick) : Guard :=
  let filed := f.properlyFiledWithCourt.byCutoff inventoryCourtId "Verzeichnis beim Familiengericht eingereicht" t
  .all [inventoryRequired f,
    .any [.all [.deny filed, fact inventoryCourtId "Eine gesetzlich geschuldete Einreichung ist überfällig" f.filingRequirementPastDue],
      .all [filed, .deny (inventoryFormAndContent f)]]]

def assignedInventoryRecorder (f : InventoryFacts) (t : Tick) : Guard :=
  .all [f.requiredCourtOrderEffective.byCutoff inventoryCourtId "Gerichtliche Bestandsaufnahme ist wirksam angeordnet" t,
    fact inventoryCourtId "Gerichtlich bezeichnete Behörde, bezeichneter Beamter oder Notar ist zuständig"
      f.recorderIsLegallyCompetent, .check "Gesetzlich zulässige Amtsperson oder Behörde wurde ausgewählt" f.actualRecorder.isSome]

inductive TransferKind where
  | representativeGift | ordinaryHandingOver | giftReceived | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure GiftFacts where
  actsAsParentRepresentative : Evidence := .unknown
  kind : TransferKind := .unknown
  meetsMoralDuty : Evidence := .unknown
  meetsConsiderationOfDecency : Evidence := .unknown
  deriving Repr

def representativeGiftOfChild (f : GiftFacts) : Guard :=
  .all [fact giftBanId "Eltern handeln in gesetzlicher Vertretung des Kindes" f.actsAsParentRepresentative,
    fact giftBanId "Rechtlich ist eine Schenkung aus Kindesvermögen festgestellt" (match f.kind with
      | .representativeGift => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def giftException (f : GiftFacts) : Guard :=
  .any [fact giftExceptionId "Schenkung entspricht einer sittlichen Pflicht" f.meetsMoralDuty,
    fact giftExceptionId "Schenkung entspricht einer Rücksicht des Anstands" f.meetsConsiderationOfDecency]

def statutorilyBarredGift (f : GiftFacts) : Guard := .all [representativeGiftOfChild f, .deny (giftException f)]

def giftNotBarredBy1641 (f : GiftFacts) : Guard := .all [representativeGiftOfChild f, giftException f]

structure MoneyFacts where
  portionIsChildMoneyUnderParentalManagement : Evidence := .unknown
  mustBeHeldForExpenses : Evidence := .unknown
  compliesWithEconomicAdministration : Evidence := .unknown
  deriving Repr

def mustInvestMoney (f : MoneyFacts) : Guard :=
  .all [fact investMoneyId "Betrachteter Geldanteil des Kindes unterliegt elterlicher Vermögensverwaltung"
      f.portionIsChildMoneyUnderParentalManagement,
    absent heldForExpensesId "Dieser Geldanteil ist zur Bestreitung von Ausgaben bereitzuhalten" f.mustBeHeldForExpenses]

def heldForExpenses (f : MoneyFacts) : Guard :=
  .all [fact investMoneyId "Betrachteter Geldanteil des Kindes unterliegt elterlicher Vermögensverwaltung"
      f.portionIsChildMoneyUnderParentalManagement,
    fact heldForExpensesId "Dieser Geldanteil ist zur Bestreitung von Ausgaben bereitzuhalten" f.mustBeHeldForExpenses]

inductive LandAct where
  | disposalOfCharge | commitmentToDisposeOfCharge | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive InheritanceAct where
  | disclaimerOfInheritanceOrLegacy | estatePartitionContract | withdrawalAgreementFromEstateCommunity | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ContractKind where
  | rentLeaseOrOtherPeriodic | training | service | employment | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure RecurringContractFacts where
  kind : ContractKind := .unknown
  bindsChildToRecurringPayments : Evidence := .unknown
  continuesMoreThanYearAfterMajority : Evidence := .unknown
  littleEconomicImportanceToChild : Evidence := .unknown
  childCanTerminateAfterMajority : Evidence := .unknown
  terminableByEndOfNineteenthYear : Evidence := .unknown
  noDisadvantageOnTermination : Evidence := .unknown
  deriving Repr

def trainingOrWorkException (f : RecurringContractFacts) : Guard :=
  fact trainingContractId "Es handelt sich um einen Ausbildungs-, Dienst- oder Arbeitsvertrag" (match f.kind with
    | .training | .service | .employment => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def favorableTermination (f : RecurringContractFacts) : Guard :=
  .all [fact rightToExitContractId "Das Kind kann nach Eintritt der Volljährigkeit selbst kündigen" f.childCanTerminateAfterMajority,
    fact rightToExitContractId "Kündigung ist spätestens zum Ablauf des 19. Lebensjahres möglich" f.terminableByEndOfNineteenthYear,
    fact rightToExitContractId "Das Kind erleidet hierdurch keinen eigenen Nachteil" f.noDisadvantageOnTermination]

def withinExtendedRecurringDuration (f : RecurringContractFacts) : Guard :=
  .all [fact ongoingContractId "Das bezeichnete Vertragsverhältnis verpflichtet das Kind zu wiederkehrenden Leistungen"
      f.bindsChildToRecurringPayments,
    fact ongoingContractId "Vertrag soll länger als ein Jahr nach Eintritt der Volljährigkeit fortdauern"
      f.continuesMoreThanYearAfterMajority]

def recurringExceptions (f : RecurringContractFacts) : Guard :=
  .any [trainingOrWorkException f,
    fact smallContractId "Vertrag hat für das Kind geringe wirtschaftliche Bedeutung" f.littleEconomicImportanceToChild,
    favorableTermination f]

def approvalForParentRecurringContract (f : RecurringContractFacts) : Guard :=
  .all [withinExtendedRecurringDuration f, .deny (recurringExceptions f)]

inductive CourtExemptionKind where
  | section1848 | section1849OneOneOne | section1849OneOneTwo | section1849OneTwo
  | section1854Two | section1854Three | section1854Four | section1854Five
  | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CourtExemptionFacts where
  kind : CourtExemptionKind := .unknown
  parentsApplied : Evidence := .unknown
  managingAssetsIncludesBusiness : Evidence := .unknown
  otherSpecialAssetManagementReasons : Evidence := .unknown
  exemptionEffective : Event := {}
  coversActUnderReview : Evidence := .unknown
  deriving Repr

def exemptionGroundCovered (f : CourtExemptionFacts) : Guard :=
  fact exemptionsByCourtId "Betroffen ist eine der in § 1860 Absatz 2 bezeichneten Beschränkungen"
    (match f.kind with
      | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

def courtMayGrantExemption (f : CourtExemptionFacts) : Guard :=
  .all [exemptionGroundCovered f, fact exemptionsByCourtId "Eltern haben Befreiung beantragt" f.parentsApplied,
    .any [fact exemptionsByCourtId "Vermögensverwaltung ist mit dem Betrieb eines Erwerbsgeschäfts verbunden"
        f.managingAssetsIncludesBusiness,
      fact exemptionsByCourtId "Besondere Gründe der Vermögensverwaltung erfordern die Befreiung"
        f.otherSpecialAssetManagementReasons]]

def exemptionActuallyApplies (f : CourtExemptionFacts) (t : Tick) : Guard :=
  .all [exemptionGroundCovered f, f.exemptionEffective.byCutoff exemptionsByCourtId "Gerichtliche Befreiung ist wirksam" t,
    fact exemptionsByCourtId "Gerichtliche Befreiung umfasst genau den fraglichen Vorgang"
      f.coversActUnderReview]

structure ApprovalFacts where
  parentRepresentsChildInAct : Evidence := .unknown
  land1850Ground : Evidence := .unknown
  landAct : LandAct := .unknown
  estate1851Number1Ground : Evidence := .unknown
  estate1851Number3Ground : Evidence := .unknown
  estate1851OtherGround : Evidence := .unknown
  inheritanceAct : InheritanceAct := .unknown
  childCalledOnlyAfterRepresentingParentDisclaimer : Evidence := .unknown
  parentAlsoCalledAlongsideChild : Evidence := .unknown
  company1852Ground : Evidence := .unknown
  recurring : RecurringContractFacts := {}
  operatingLease1853Number2Ground : Evidence := .unknown
  other1854Number1Ground : Evidence := .unknown
  credit1854Number2Ground : Evidence := .unknown
  negotiablePaper1854Number3Ground : Evidence := .unknown
  assumption1854Number4Ground : Evidence := .unknown
  guarantee1854Number5Ground : Evidence := .unknown
  other1854Number6To8Ground : Evidence := .unknown
  exemption : CourtExemptionFacts := {}
  deriving Repr

def groundChargeException (f : ApprovalFacts) : Guard :=
  fact lienExceptionId "Verfügung über ein Grundpfandrecht oder Verpflichtung gerade hierzu"
    (match f.landAct with
      | .disposalOfCharge | .commitmentToDisposeOfCharge => .yes | .other => .no
      | .unknown => .unknown | .disputed => .disputed)

private def inheritanceActIs (f : ApprovalFacts) (expected : InheritanceAct) (source label : String) : Guard :=
  fact source label (match f.inheritanceAct with
    | .unknown => .unknown | .disputed => .disputed | value => if value == expected then .yes else .no)

def successiveCallingException (f : ApprovalFacts) : Guard :=
  .all [inheritanceActIs f .disclaimerOfInheritanceOrLegacy waiverAfterParentId "Erbschaft oder Vermächtnis des Kindes soll ausgeschlagen werden",
    fact waiverAfterParentId "Anfall an das Kind beruht erst auf Ausschlagung des allein oder gemeinsam vertretenden Elternteils"
      f.childCalledOnlyAfterRepresentingParentDisclaimer,
    absent waiverAfterParentId "Dieser Elternteil war neben dem Kind berufen" f.parentAlsoCalledAlongsideChild]

def estatePartitionException (f : ApprovalFacts) : Guard :=
  .any [inheritanceActIs f .estatePartitionContract estatePartitionId "Der konkret geprüfte Vertrag regelt die Erbauseinandersetzung",
    inheritanceActIs f .withdrawalAgreementFromEstateCommunity estatePartitionId
      "Die Vereinbarung lässt das Kind aus der Erbengemeinschaft ausscheiden"]

def relevant1854Exemption (f : ApprovalFacts) (expected : CourtExemptionKind) (t : Tick) : Guard :=
  .all [fact exemptionsByCourtId "Befreiung bezieht sich auf genau die im Fall geprüfte Genehmigungsgrundlage"
      (match f.exemption.kind with
        | .unknown => .unknown | .disputed => .disputed | actual => if actual == expected then .yes else .no),
    exemptionActuallyApplies f.exemption t]

def assess1854Ground (f : ApprovalFacts) (kind : CourtExemptionKind) (label : String) (evidence : Evidence) (t : Tick) : Guard :=
  .all [fact parentalCourtApprovalId label evidence, .deny (relevant1854Exemption f kind t)]

def approvalRequired (f : ApprovalFacts) (t : Tick) : Guard :=
  .all [fact parentalCourtApprovalId "Eltern handeln in gesetzlicher Vertretung in der bezeichneten Frage" f.parentRepresentsChildInAct,
    .any [.all [fact parentalCourtApprovalId "Rechtlich einschlägige Fallgruppe des § 1850 ist festgestellt" f.land1850Ground,
        .deny (groundChargeException f)],
      .all [fact parentalCourtApprovalId "Genehmigungstatbestand des § 1851 Nummer 1 liegt vor" f.estate1851Number1Ground,
        .deny (successiveCallingException f),
        .deny (inheritanceActIs f .estatePartitionContract estatePartitionId "Erbauseinandersetzungsvertrag")],
      .all [fact parentalCourtApprovalId "Genehmigungstatbestand des § 1851 Nummer 3 liegt vor" f.estate1851Number3Ground,
        .deny (inheritanceActIs f .withdrawalAgreementFromEstateCommunity estatePartitionId "Vereinbarung über Ausscheiden aus der Erbengemeinschaft")],
      fact parentalCourtApprovalId "Anderer einschlägiger Genehmigungstatbestand des § 1851" f.estate1851OtherGround,
      fact parentalCourtApprovalId "Handels- oder gesellschaftsrechtlicher Genehmigungstatbestand nach § 1852" f.company1852Ground,
      approvalForParentRecurringContract f.recurring,
      fact parentalCourtApprovalId "Verfügung über Vermögen im Ganzen im Sinne des § 1854 Nummer 1" f.other1854Number1Ground,
      assess1854Ground f .section1854Two "Einschlägiger Kredit im Sinne von § 1854 Nummer 2" f.credit1854Number2Ground t,
      assess1854Ground f .section1854Three "Einschlägiges Wertpapiergeschäft im Sinne von § 1854 Nummer 3" f.negotiablePaper1854Number3Ground t,
      assess1854Ground f .section1854Four "Übernahme fremder Verbindlichkeit im Sinne von § 1854 Nummer 4" f.assumption1854Number4Ground t,
      assess1854Ground f .section1854Five "Bürgschaft im Sinne von § 1854 Nummer 5" f.guarantee1854Number5Ground t]]

def determineCourtApprovalDuty (f : ApprovalFacts) (contraryToWelfareConsideringEconomy : Evidence) (t : Tick) : Guard :=
  .all [approvalRequired f t,
    absent approveWhenWelfareId "Geschäft widerspricht dem Kindeswohl unter Berücksichtigung wirtschaftlicher Vermögensverwaltung"
      contraryToWelfareConsideringEconomy]

inductive TransactionForm where
  | contract | unilateralToPrivatePerson | unilateralWithoutPrivateAddressee | unilateralToCourtOrAuthority
  | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive DecisionKind where
  | approval | refusal | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ApprovalHistory where
  requirements : ApprovalFacts := {}
  kind : TransactionForm := .unknown
  actAt : Event := {}
  priorCourtApprovalToParents : Event := {}
  reachedMajority : Event := {}
  subsequentDecision : DecisionKind := .unknown
  courtDecisionToParents : Event := {}
  courtDecisionLegallyFinal : Event := {}
  subsequentNoticeByParents : Event := {}
  noticeCorrectlyCommunicatesDecision : Evidence := .unknown
  requestForNoticeReceivedByParent : Event := {}
  verifiedEndOfSecondMonth : Event := {}
  adultPersonallyApprovedEffectively : Event := {}
  priorApprovalFalselyAsserted : Evidence := .unknown
  counterpartyKnewAtContractFormation : Evidence := .unknown
  priorApprovalPresented : Evidence := .unknown
  immediateRejectionForNonPresentation : Event := {}
  hasApplicableStatutoryPeriod : Evidence := .unknown
  proceedingForApprovalOngoing : Evidence := .unknown
  courtNoticeToOtherCourtOrAuthority : Event := {}
  adultApprovalEffectiveInAuthorityProceeding : Evidence := .unknown
  deriving Repr

private def formIs (f : ApprovalHistory) (expected : TransactionForm) (source : String) : Guard :=
  fact source "Rechtsgeschäft ist der bezeichneten Erklärungsart zugeordnet" (match f.kind with
    | .unknown => .unknown | .disputed => .disputed | value => if value == expected then .yes else .no)

private def decisionIs (f : ApprovalHistory) (expected : DecisionKind) (source : String) : Guard :=
  fact source "Verfahrensausgang ist rechtlich als Erteilung oder Versagung eingeordnet" (match f.subsequentDecision with
    | .unknown => .unknown | .disputed => .disputed | value => if value == expected then .yes else .no)

private def strictlyPrecedes (source label : String) (earlier later : Event) : Guard :=
  .all [fact source (label ++ " · früheres Ereignis") earlier.occurred,
    fact source (label ++ " · späteres Ereignis") later.occurred,
    match earlier.time, later.time with
    | some a, some b => if a == b then fact source (label ++ " · Reihenfolge in derselben Zeitmarke offen") .unknown
        else .check label (a < b)
    | _, _ => fact source (label ++ " · zeitliche Reihenfolge offen") .unknown]

def caseNeedsApproval (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [f.actAt.byCutoff parentalCourtApprovalId "Rechtsgeschäft vorgenommen" t,
    match f.actAt.time with
    | some a => approvalRequired f.requirements a
    | none => fact parentalCourtApprovalId "Maßgeblicher Zeitpunkt und Genehmigungserfordernis" .unknown]

def priorApprovalEffective (f : ApprovalHistory) : Guard :=
  strictlyPrecedes courtApprovalRecipientId "Familiengericht hat den gesetzlichen Vertretern die wirksame Genehmigung vor dem Geschäft erklärt"
    f.priorCourtApprovalToParents f.actAt

def lackedPriorApproval (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [caseNeedsApproval f t, .deny (priorApprovalEffective f)]

def courtDecisionApplicable (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [f.courtDecisionToParents.byCutoff courtApprovalRecipientId "Wirksame Entscheidung des Familiengerichts wurde gegenüber den vertretenden Eltern erklärt" t,
    strictlyPrecedes deferredContractApprovalId "Gerichtliche Entscheidung folgt erst auf das Rechtsgeschäft" f.actAt f.courtDecisionToParents,
    match f.courtDecisionToParents.time with
    | some atTime => .deny (f.reachedMajority.byCutoff approvalByAdultId "Die betroffene Person ist bei gerichtlicher Entscheidung bereits volljährig" atTime)
    | none => fact approvalByAdultId "Zeitliche Einordnung der gerichtlichen Entscheidung zur Volljährigkeit" .unknown]

def communicatedDecision (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [courtDecisionApplicable f t,
    fact communicateDecisionId "Eltern teilten dem anderen Teil die wirksame Entscheidung rechtlich zutreffend mit"
      f.noticeCorrectlyCommunicatesDecision,
    f.subsequentNoticeByParents.byCutoff communicateDecisionId "Mitteilung wirksam zugegangen" t,
    strictlyPrecedes communicateDecisionId "Mitteilung erfolgt erst nach der wirksamen gerichtlichen Entscheidung"
      f.courtDecisionToParents f.subsequentNoticeByParents]

def applicableNoticePeriod (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [formIs f .contract demandDecisionId, lackedPriorApproval f t,
    f.requestForNoticeReceivedByParent.byCutoff demandDecisionId "Eltern haben eine rechtlich wirksame Aufforderung des anderen Teils empfangen" t,
    strictlyPrecedes demandDecisionId "Aufforderung zur Mitteilung folgt auf das Vertragsereignis" f.actAt f.requestForNoticeReceivedByParent,
    fact demandDecisionId "Ende des zweiten Monats nach Empfang der Aufforderung ist rechtlich bestimmt"
      f.verifiedEndOfSecondMonth.occurred,
    strictlyPrecedes demandDecisionId "Ende des zweiten Monats liegt nach dem Empfang der Aufforderung"
      f.requestForNoticeReceivedByParent f.verifiedEndOfSecondMonth]

def approvalNoticeByPeriodEnd (f : ApprovalHistory) (t : Tick) : Guard :=
  let within := match f.verifiedEndOfSecondMonth.time with
    | some endAt => communicatedDecision f (min endAt t)
    | none => fact demandDecisionId "Maßgebliches Fristende ist als Zeitmarke bestimmt" .unknown
  .all [decisionIs f .approval communicateDecisionId, within]

def approvalCommunicatedBeforeRequest (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [decisionIs f .approval communicateDecisionId, communicatedDecision f t,
    strictlyPrecedes demandDecisionId "Wirksame Mitteilung liegt zeitlich vor der späteren Aufforderung"
      f.subsequentNoticeByParents f.requestForNoticeReceivedByParent]

def courtApprovalCommunicatedInTime (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [decisionIs f .approval communicateDecisionId, communicatedDecision f t,
    .any [.deny (f.requestForNoticeReceivedByParent.byCutoff demandDecisionId "Eine wirksame Aufforderung wurde empfangen" t),
      approvalCommunicatedBeforeRequest f t,
      .all [applicableNoticePeriod f t, approvalNoticeByPeriodEnd f t]]]

def legallyEffectiveAdultConsent (f : ApprovalHistory) (t : Tick) : Guard :=
  let source := approvalByAdultId
  .all [lackedPriorApproval f t,
    .any [formIs f .contract source,
      .all [formIs f .unilateralToCourtOrAuthority source,
        fact unilateralToAuthorityId "Die eigene Genehmigung ist im konkreten Verfahren für das einseitige Geschäft gegenüber dem Gericht oder der Behörde rechtlich zugeordnet"
          f.adultApprovalEffectiveInAuthorityProceeding]],
    strictlyPrecedes source "Das durch die Eltern vorgenommene Geschäft ging der Volljährigkeit voraus" f.actAt f.reachedMajority,
    f.adultPersonallyApprovedEffectively.byCutoff approvalByAdultId "Eigene Genehmigungserklärung nach Volljährigkeit ist im Übrigen wirksam" t,
    strictlyPrecedes approvalByAdultId "Eigene wirksame Genehmigung folgt auf Eintritt der Volljährigkeit"
      f.reachedMajority f.adultPersonallyApprovedEffectively]

def adultApprovalByPeriodEnd (f : ApprovalHistory) (t : Tick) : Guard :=
  match f.verifiedEndOfSecondMonth.time with
  | some endAt => legallyEffectiveAdultConsent f (min endAt t)
  | none => fact demandDecisionId "Maßgebliches Fristende ist als Zeitmarke bestimmt" .unknown

def refusalBySilenceAfterDemand (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [applicableNoticePeriod f t,
    match f.verifiedEndOfSecondMonth.time with
    | some endAt => .check "Rechtlich bestimmter letzter Mitteilungszeitpunkt ist abgelaufen" (endAt < t)
    | none => fact fictionalRefusalId "Ende der gesetzlichen Mitteilungsfrist ist bestimmt" .unknown,
    .deny (.any [approvalNoticeByPeriodEnd f t, approvalCommunicatedBeforeRequest f t,
      adultApprovalByPeriodEnd f t])]

def refusalCommunicated (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [formIs f .contract communicateDecisionId, lackedPriorApproval f t,
    decisionIs f .refusal communicateDecisionId, communicatedDecision f t]

def adultApprovalInPlaceOfCourt (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [legallyEffectiveAdultConsent f t, .deny (.any [refusalCommunicated f t, refusalBySilenceAfterDemand f t])]

def contractApprovedAfterward (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [formIs f .contract deferredContractApprovalId, lackedPriorApproval f t,
    .any [courtApprovalCommunicatedInTime f t, adultApprovalInPlaceOfCourt f t],
    .deny (.any [refusalCommunicated f t, refusalBySilenceAfterDemand f t])]

def contractPendingApproval (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [formIs f .contract deferredContractApprovalId, lackedPriorApproval f t,
    .deny (.any [courtApprovalCommunicatedInTime f t, adultApprovalInPlaceOfCourt f t,
      refusalCommunicated f t, refusalBySilenceAfterDemand f t])]

def mayWithdrawForFalseAssertion (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [formIs f .contract withdrawalRightId, lackedPriorApproval f t,
    fact withdrawalRightId "Eltern haben dem anderen Teil eine Genehmigung wahrheitswidrig behauptet" f.priorApprovalFalselyAsserted,
    absent withdrawalRightId "Der andere Teil kannte bei Vertragsschluss das Fehlen der Genehmigung" f.counterpartyKnewAtContractFormation,
    .deny (.any [courtApprovalCommunicatedInTime f t, adultApprovalInPlaceOfCourt f t,
      refusalCommunicated f t, refusalBySilenceAfterDemand f t])]

def unilateralInvalidWithoutCourt (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [lackedPriorApproval f t,
    .any [formIs f .unilateralToPrivatePerson unilateralInvalidityId,
      formIs f .unilateralWithoutPrivateAddressee unilateralInvalidityId]]

def rejectedUnilateralDespiteApproval (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [caseNeedsApproval f t, formIs f .unilateralToPrivatePerson rejectionId, priorApprovalEffective f,
    absent rejectionId "Genehmigung wurde dem Empfänger vorgelegt" f.priorApprovalPresented,
    f.immediateRejectionForNonPresentation.byCutoff rejectionId "Empfänger wies die Erklärung gerade deswegen unverzüglich zurück" t,
    strictlyPrecedes rejectionId "Zurückweisung folgt auf die einseitige Erklärung" f.actAt f.immediateRejectionForNonPresentation]

def authorityActWaitsForApproval (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [lackedPriorApproval f t, formIs f .unilateralToCourtOrAuthority unilateralToAuthorityId]

private def finalAuthorityDecisionBy (f : ApprovalHistory) (t : Tick) (source : String) : Guard :=
  .all [courtDecisionApplicable f t,
    f.courtDecisionLegallyFinal.byCutoff source "Der dem einseitigen Geschäft zugeordnete Beschluss ist rechtskräftig" t,
    strictlyPrecedes source "Die Rechtskraft des nachträglichen Beschlusses folgte dem einseitigen Geschäft"
      f.actAt f.courtDecisionLegallyFinal,
    match f.courtDecisionToParents.time, f.courtDecisionLegallyFinal.time with
    | some decisionAt, some finalAt => .all [
        .check "Rechtskraft liegt bei oder nach der Erklärung gerade dieses Beschlusses" (decisionAt ≤ finalAt),
        if f.reachedMajority.time == some finalAt then
          fact source "Reihenfolge von Rechtskraft und Volljährigkeit bei gleicher Zeitmarke ist geklärt" .unknown
        else .deny (f.reachedMajority.byCutoff source "Volljährigkeit war bei Eintritt der Rechtskraft bereits eingetreten" finalAt)]
    | _, _ => fact source "Zeitliche Einordnung der Rechtskraft zur Beschlusserklärung und Volljährigkeit" .unknown]

def authorityActApproved (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [authorityActWaitsForApproval f t,
    .any [.all [decisionIs f .approval approvalFinalOrderId, finalAuthorityDecisionBy f t approvalFinalOrderId],
      adultApprovalInPlaceOfCourt f t]]

def statutoryPeriodSuspended (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [authorityActWaitsForApproval f t,
    fact suspendStatutoryPeriodId "Für das Rechtsgeschäft gilt eine gesetzliche Frist" f.hasApplicableStatutoryPeriod,
    fact suspendStatutoryPeriodId "Maßgebliches Genehmigungsverfahren dauert an" f.proceedingForApprovalOngoing,
    .deny (.all [decisionIs f .approval suspendStatutoryPeriodId,
      finalAuthorityDecisionBy f t suspendStatutoryPeriodId])]

def courtOwesNoticeOfFinalDecision (f : ApprovalHistory) (t : Tick) : Guard :=
  .all [authorityActWaitsForApproval f t,
    .any [decisionIs f .approval courtCommunicationId, decisionIs f .refusal courtCommunicationId],
    finalAuthorityDecisionBy f t courtCommunicationId]

structure BusinessNoticeFacts where
  parentsOperateNewBusinessForChild : Evidence := .unknown
  filedWithFamilyCourt : Event := {}
  includesBeginning : Evidence := .unknown
  includesKind : Evidence := .unknown
  includesExtent : Evidence := .unknown
  deriving Repr

def businessReportRequired (f : BusinessNoticeFacts) : Guard :=
  fact notifyBusinessId "Eltern haben ein neues Erwerbsgeschäft im Namen des Kindes begonnen"
    f.parentsOperateNewBusinessForChild

def businessReportComplied (f : BusinessNoticeFacts) (t : Tick) : Guard :=
  .all [businessReportRequired f, f.filedWithFamilyCourt.byCutoff notifyBusinessId "Anzeige ist beim Familiengericht eingegangen" t,
    fact notifyBusinessId "Anzeige nennt Beginn" f.includesBeginning, fact notifyBusinessId "Anzeige nennt Art" f.includesKind,
    fact notifyBusinessId "Anzeige nennt Umfang" f.includesExtent]

inductive ChildFundsObject where
  | movable | bearerPaper | blankEndorsedOrderPaper | rightOnSuchObject | otherAssignableRight | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ChildFundsFacts where
  parentsCausedAcquisition : Evidence := .unknown
  usedChildsFunds : Evidence := .unknown
  acquisitionLegallyObtained : Event := {}
  object : ChildFundsObject := .unknown
  parentsIntendOtherAccount : Evidence := .unknown
  assignmentSuffices : Evidence := .unknown
  deriving Repr

def acquisitionWithChildFunds (f : ChildFundsFacts) (t : Tick) : Guard :=
  .all [fact ownershipFromChildFundsId "Eltern veranlassten den konkreten Rechtserwerb" f.parentsCausedAcquisition,
    fact ownershipFromChildFundsId "Gerade dieser Erwerb wurde mit Mitteln des Kindes getätigt" f.usedChildsFunds,
    f.acquisitionLegallyObtained.byCutoff ownershipFromChildFundsId "Rechtserwerb ist im Übrigen wirksam eingetreten" t]

def movableInSection1646 (f : ChildFundsFacts) : Guard :=
  fact ownershipFromChildFundsId "Gegenstand ist eine bewegliche Sache oder eines der bezeichneten Papiere" (match f.object with
    | .movable | .bearerPaper | .blankEndorsedOrderPaper => .yes
    | .unknown => .unknown | .disputed => .disputed | _ => .no)

def ownershipPassesToChild (f : ChildFundsFacts) (t : Tick) : Guard :=
  .all [acquisitionWithChildFunds f t, movableInSection1646 f,
    absent ownAccountExceptionId "Eltern wollen für eine andere Rechnung als die des Kindes erwerben"
      f.parentsIntendOtherAccount]

def otherRightPassesToChild (f : ChildFundsFacts) (t : Tick) : Guard :=
  let object := match f.object with
    | .rightOnSuchObject => .top
    | .otherAssignableRight => fact acquireOtherRightsId "Für dieses andere Recht genügt zur Übertragung ein Abtretungsvertrag"
        f.assignmentSuffices
    | .unknown => fact acquireOtherRightsId "Konkrete Rechtsart ist festgestellt" .unknown
    | .disputed => fact acquireOtherRightsId "Rechtsart ist bestritten" .disputed
    | _ => .bottom
  .all [acquisitionWithChildFunds f t, object,
    absent ownAccountExceptionId "Eltern wollen für eine andere Rechnung als die des Kindes erwerben"
      f.parentsIntendOtherAccount]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String := { id, sources, subject, outcome, guard }

def administrationBranches (s : String) (f : AdministrationFacts) (candidate : Parent) (t : Tick) : List (Branch String) :=
  [branch s "excluded-parent-administration" [parentExclusionId] "Eltern sind von der Verwaltung des konkret bezeichneten Vermögens ausgeschlossen"
      (parentsCannotAdministerAsset f),
    branch s "excluded-surrogate" [surrogatesId, parentExclusionId] "Der zugeordnete Ersatz- oder Folgeerwerb unterliegt demselben Ausschluss"
      (parentsCannotAdministerSurrogate f),
    branch s "other-parent-administers" [otherParentManagesId, surrogatesId] "Der andere Elternteil verwaltet diesen Vermögensgegenstand allein"
      (otherParentAdministers f candidate),
    branch s "other-parent-represents" [otherParentRepresentsId, otherParentManagesId] "Der andere Elternteil vertritt das Kind insoweit"
      (otherParentRepresents f candidate),
    branch s "custodian-administers" [parentExclusionId] "Ein wirksam bestellter Pfleger erfasst diesen Vermögensgegenstand"
      (designatedCustodianAdministers f t)]

def directionBranches (s : String) (f : DirectedManagementFacts) (t : Tick) : List (Branch String) :=
  [branch s "follow-directions" [administrateByDirectionsId] "Eltern haben den einschlägigen Verwaltungsanordnungen zu folgen"
      (dutyToFollowInstructions f t),
    branch s "court-may-set-aside-direction" [modifyForDangerId] "Gericht kann bei erheblicher Gefährdung die Anordnung aufheben"
      (courtMaySetAsideInstruction f),
    branch s "requires-living-donor-consent" [donorConsentId] "Abweichung bedarf grundsätzlich der Zustimmung des lebenden Zuwendenden"
      (livingDonorContext f),
    branch s "living-donor-consented" [donorConsentId] "Wirksame Zustimmung des lebenden Zuwendenden gestattet die Abweichung"
      (donorPermitsDeviation f t),
    branch s "court-may-replace-donor-consent" [replaceConsentId] "Das Gericht kann unter den gesetzlichen Voraussetzungen die Zustimmung ersetzen"
      (courtMayReplaceDonorConsent f),
    branch s "court-deviation-effective" [modifyForDangerId, replaceConsentId] "Die gerichtliche Abweichung ist im betreffenden Umfang wirksam"
      (validCourtInstructionDeviation f t)]

def inventoryBranches (s : String) (f : InventoryFacts) (t : Tick) : List (Branch String) :=
  let duty := inventoryRequired f
  [branch s "estate-inventory" [inventoryEstateId] "Erwerb von Todes wegen ist zu verzeichnen, auf Richtigkeit und Vollständigkeit zu versichern und einzureichen"
      (.all [duty, inventorySourceIs f (· == .estate) inventoryEstateId]),
    branch s "other-inventory" [inventoryOtherId, inventoryEstateId] "Für den gesetzlich bezeichneten sonstigen Erwerb gilt dieselbe Verzeichnispflicht"
      (.all [duty, inventorySourceIs f (fun k => k == .otherDeathRelated || k == .maintenanceSubstitution || k == .gratuitousTransfer) inventoryOtherId]),
    branch s "household-value-sufficient" [householdSummaryId] "Für Haushaltsgegenstände genügt die Angabe des Gesamtwerts"
      (.all [duty, fact householdSummaryId "Erwerb enthält Haushaltsgegenstände" f.containsHouseholdGoods]),
    branch s "inventory-exempt-by-value" [inventoryThresholdId, inventoryExceptionsId] "Bei diesem Wert des Erwerbs greift die Verzeichnispflicht nicht"
      (.all [kindRequiresInventory f, valueAtMostFifteenThousand f]),
    branch s "inventory-exempt-by-direction" [inventoryContraryDirectionId, inventoryExceptionsId] "Die wirksame abweichende Anordnung nimmt diesen Erwerbsteil aus"
      (.all [kindRequiresInventory f, fact inventoryContraryDirectionId "Abweichende Anordnung erfasst genau den betrachteten Teil"
          f.validContraryDirectionAppliesToAsset]),
    branch s "inventory-filed-sufficiently" [inventoryEstateId, inventoryOtherId, householdSummaryId] "Verzeichnis ist vollständig, entsprechend versichert und eingereicht"
      (inventoryComplied f t),
    branch s "court-may-order-recording" [inventoryCourtId] "Das Gericht kann eine behördliche, amtliche oder notarielle Aufnahme anordnen"
      (missingOrInadequateInventory f t),
    branch s "court-recording-assigned" [inventoryCourtId] "Für die Aufnahme wurde eine zuständige Behörde oder Amtsperson wirksam bestimmt"
      (assignedInventoryRecorder f t)]

def giftBranches (s : String) (f : GiftFacts) : List (Branch String) :=
  [branch s "representative-gift-barred" [giftBanId] "Die gesetzlich als Schenkung eingeordnete Handlung ist in dieser Vertretung ausgeschlossen"
      (statutorilyBarredGift f),
    branch s "representative-gift-exception" [giftExceptionId, giftBanId] "Die belegte Pflicht- oder Anstandsausnahme verdrängt das Schenkungsverbot"
      (giftNotBarredBy1641 f)]

def moneyBranches (s : String) (f : MoneyFacts) : List (Branch String) :=
  [branch s "investment-required" [investMoneyId] "Dieser Geldanteil ist nach den Grundsätzen wirtschaftlicher Vermögensverwaltung anzulegen"
      (mustInvestMoney f),
    branch s "hold-for-expenses" [heldForExpensesId] "Dieser Teil ist für Ausgaben bereitzuhalten und fällt aus der Anlagepflicht"
      (heldForExpenses f),
    branch s "economic-management-complied" [investMoneyId] "Die einschlägigen Grundsätze wirtschaftlicher Vermögensverwaltung wurden nach Beurteilung eingehalten"
      (.all [mustInvestMoney f, fact investMoneyId "Geprüfte Anlagetätigkeit entspricht den gesetzlichen Grundsätzen"
        f.compliesWithEconomicAdministration])]

def approvalBranches (s : String) (f : ApprovalFacts) (welfareContrary : Evidence) (t : Tick) : List (Branch String) :=
  let parent := fact parentalCourtApprovalId "Eltern vertreten das Kind für diesen Vorgang" f.parentRepresentsChildInAct
  [branch s "approval-required" [parentalCourtApprovalId] "Das konkret betrachtete Geschäft bedarf der familiengerichtlichen Genehmigung"
      (approvalRequired f t),
    branch s "land-charge-exception" [lienExceptionId] "Der genau bezeichnete Grundpfandrechtsvorgang ist von § 1850 ausgenommen"
      (.all [parent, fact parentalCourtApprovalId "Fallgruppe des § 1850 liegt zugrunde" f.land1850Ground, groundChargeException f]),
    branch s "successive-inheritance-exception" [waiverAfterParentId] "Beim bezeichneten Anfall infolge elterlicher Ausschlagung greift die Ausnahme zu § 1851 Nummer 1"
      (.all [parent, successiveCallingException f]),
    branch s "outgoing-estate-partition-exception" [estatePartitionId] "Auseinandersetzung oder Ausscheiden ist im bezeichneten erbrechtlichen Genehmigungszweig ausgenommen"
      (.all [parent, estatePartitionException f]),
    branch s "long-recurring-contract" [ongoingContractId] "Das wiederkehrende Vertragsverhältnis bedarf im speziell geregelten Zeitraum der Genehmigung"
      (.all [parent, approvalForParentRecurringContract f.recurring]),
    branch s "training-contract-exception" [recurringExceptionsId, trainingContractId] "Ausbildungs-, Dienst- oder Arbeitsvertrag unterliegt dieser Dauerregel nicht"
      (.all [parent, withinExtendedRecurringDuration f.recurring, trainingOrWorkException f.recurring]),
    branch s "small-contract-exception" [recurringExceptionsId, smallContractId] "Geringe wirtschaftliche Bedeutung begründet die eigene Ausnahme"
      (.all [parent, withinExtendedRecurringDuration f.recurring,
        fact smallContractId "Geringe wirtschaftliche Bedeutung belegt" f.recurring.littleEconomicImportanceToChild]),
    branch s "favorable-termination-exception" [recurringExceptionsId, rightToExitContractId] "Nachteilfreie Kündbarkeit bis zum maßgeblichen Alter begründet die eigene Ausnahme"
      (.all [parent, withinExtendedRecurringDuration f.recurring, favorableTermination f.recurring]),
    branch s "operating-lease-excluded" [operatingLeaseId] "§ 1853 Satz 1 Nummer 2 ist in der elterlichen Genehmigungsprüfung ausgeschlossen"
      (.all [parent, fact operatingLeaseId "Die Betriebsverpachtung würde unter die ausgeschlossene Vorschrift fallen"
        f.operatingLease1853Number2Ground]),
    branch s "other-referred-grounds-excluded" [noOtherApprovalId] "Der bezeichnete Fall des § 1854 Nummer 6 bis 8 liefert hier keine Genehmigungsgrundlage"
      (.all [parent, fact noOtherApprovalId "Einschlägiger Fall der ausgeschlossenen Nummern ist juristisch festgestellt" f.other1854Number6To8Ground]),
    branch s "court-must-approve" [approveWhenWelfareId] "Das Familiengericht erteilt die Genehmigung bei belegt fehlendem Widerspruch zu den gesetzlichen Maßstäben"
      (determineCourtApprovalDuty f welfareContrary t),
    branch s "court-may-grant-exemption" [exemptionsByCourtId] "Das Familiengericht kann die beantragte Befreiung aus dem gesetzlich eingegrenzten Grund erteilen"
      (courtMayGrantExemption f.exemption),
    branch s "court-exemption-applies" [exemptionsByCourtId] "Eine wirksame gerichtliche Befreiung trägt den bezeichneten Befreiungsausschnitt"
      (exemptionActuallyApplies f.exemption t)]

def historyBranches (s : String) (f : ApprovalHistory) (t : Tick) : List (Branch String) :=
  [branch s "approval-to-parents-before-act" [courtApprovalRecipientId]
      "Die familiengerichtliche Genehmigung wurde dem gesetzlichen Vertreter vor dem Geschäft erklärt"
      (.all [caseNeedsApproval f t, priorApprovalEffective f]),
    branch s "contract-awaits-approval" [deferredContractApprovalId] "Der Vertrag hängt in diesem Genehmigungsausschnitt weiterhin von Genehmigung ab"
      (contractPendingApproval f t),
    branch s "post-approval-effect" [deferredContractApprovalId, communicateDecisionId, courtApprovalRecipientId]
      "Nachträgliche Genehmigung trägt nun den Genehmigungsausschnitt dieses Vertrags" (contractApprovedAfterward f t),
    branch s "refusal-communicated" [communicateDecisionId] "Die dem anderen Teil wirksam mitgeteilte gerichtliche Verweigerung wirkt ihm gegenüber"
      (refusalCommunicated f t),
    branch s "notice-period" [demandDecisionId] "Die bezeichnete Aufforderung setzt den rechtlich bestimmten Mitteilungszeitraum in Gang"
      (applicableNoticePeriod f t),
    branch s "refusal-by-silence" [fictionalRefusalId, demandDecisionId] "Nach Ablauf der gesetzlichen Frist gilt die Genehmigung als verweigert"
      (refusalBySilenceAfterDemand f t),
    branch s "withdrawal-for-false-assertion" [withdrawalRightId] "Der andere Teil kann wegen wahrheitswidriger Genehmigungsangabe noch widerrufen"
      (mayWithdrawForFalseAssertion f t),
    branch s "unilateral-invalid" [unilateralInvalidityId] "Das bezeichnete einseitige Geschäft ist wegen fehlender Genehmigung unwirksam"
      (unilateralInvalidWithoutCourt f t),
    branch s "unilateral-rejected" [rejectionId] "Unverzügliche Zurückweisung wegen fehlender Vorlage macht die Erklärung unwirksam"
      (rejectedUnilateralDespiteApproval f t),
    branch s "authority-act-approval-context" [unilateralToAuthorityId] "Beim einseitigen Geschäft an Gericht oder Behörde kommt nachträgliche Genehmigung in Betracht"
      (authorityActWaitsForApproval f t),
    branch s "authority-act-approved" [approvalFinalOrderId, unilateralToAuthorityId]
      "Der für das Geschäft gegenüber Gericht oder Behörde maßgebliche Genehmigungszeitpunkt ist erreicht" (authorityActApproved f t),
    branch s "statutory-period-suspended" [suspendStatutoryPeriodId] "Der Ablauf der maßgeblichen gesetzlichen Frist ist im Genehmigungsverfahren gehemmt"
      (statutoryPeriodSuspended f t),
    branch s "court-owes-notice" [courtCommunicationId] "Nach Rechtskraft hat das Familiengericht dem anderen Gericht oder der Behörde die Entscheidung mitzuteilen"
      (courtOwesNoticeOfFinalDecision f t),
    branch s "court-notice-sent" [courtCommunicationId] "Entscheidung wurde nach Rechtskraft an Gericht oder Behörde mitgeteilt"
      (.all [courtOwesNoticeOfFinalDecision f t,
        f.courtNoticeToOtherCourtOrAuthority.byCutoff courtCommunicationId "Gerichtliche Mitteilung liegt vor" t,
        strictlyPrecedes courtCommunicationId "Mitteilung folgt der Rechtskraft"
          f.courtDecisionLegallyFinal f.courtNoticeToOtherCourtOrAuthority]),
    branch s "adult-approval" [approvalByAdultId] "Die wirksame eigene Genehmigung nach Volljährigkeit tritt an die Stelle der gerichtlichen Genehmigung"
      (adultApprovalInPlaceOfCourt f t)]

def businessBranches (s : String) (f : BusinessNoticeFacts) (t : Tick) : List (Branch String) :=
  [branch s "notify-new-enterprise" [notifyBusinessId] "Eltern haben Beginn, Art und Umfang des neuen Erwerbsgeschäfts beim Familiengericht anzuzeigen"
      (businessReportRequired f),
    branch s "business-notice-filed" [notifyBusinessId] "Erforderliche Anzeige wurde mit allen drei Angaben beim Familiengericht eingereicht"
      (businessReportComplied f t)]

def acquisitionBranches (s : String) (f : ChildFundsFacts) (t : Tick) : List (Branch String) :=
  let opposed := fact ownAccountExceptionId "Eltern wollen für andere Rechnung erwerben" f.parentsIntendOtherAccount
  [branch s "child-acquires-title" [ownershipFromChildFundsId] "Eigentum geht im Zeitpunkt des konkret bezeichneten Erwerbs auf das Kind über"
      (ownershipPassesToChild f t),
    branch s "non-child-account-exception" [ownAccountExceptionId] "Der erklärte Erwerbszweck außerhalb der Kindesrechnung sperrt die Zuordnung zum Kind"
      (.all [acquisitionWithChildFunds f t, opposed]),
    branch s "child-acquires-security-paper" [securityFormsId, ownershipFromChildFundsId]
      "Das bezeichnete Inhaberpapier oder mit Blankoindossament versehene Orderpapier fällt in die Eigentumsregel"
      (.all [ownershipPassesToChild f t, .check "Rechtlich einschlägige Form des Papiers"
          (f.object == .bearerPaper || f.object == .blankEndorsedOrderPaper)]),
    branch s "child-acquires-other-right" [acquireOtherRightsId] "Das bezeichnete sonstige Recht geht nach der entsprechenden Erwerbsregel auf das Kind über"
      (otherRightPassesToChild f t)]

private def excludedEstate : AdministrationFacts := {
  identifiedChildAcquired := .yes, originalAcquisition := .succession, originOfDirections := .testament,
  dispositionsLegallyApply := .yes, exclusion := .both, assetLink := .original,
  otherParentHoldsCareForThisAsset := .yes, custodianAppointed := Event.known 12, custodianAssignmentIncludesAsset := .yes }

private def soleMotherAdministration : AdministrationFacts := { excludedEstate with exclusion := .one .father }

private def giftInstructions : DirectedManagementFacts := {
  administration := { excludedEstate with
    originalAcquisition := .gratuitousLifetime, originOfDirections := .givenAtTransfer, exclusion := .none },
  subjectToParentalManagement := .yes, directionContainsAdministrationInstruction := .yes,
  instructionWouldSubstantiallyEndangerAssets := .no, donorAlive := .yes, donorConsentToDeviation := noEvent,
  donorPermanentlyUnableToDeclare := .no, donorWhereaboutsPermanentlyUnknown := .no,
  courtSetAsideInstruction := noEvent, courtReplacedDonorConsent := noEvent }

private def donorConsented : DirectedManagementFacts := { giftInstructions with donorConsentToDeviation := Event.known 14 }

private def courtReplaced : DirectedManagementFacts := {
  giftInstructions with
  instructionWouldSubstantiallyEndangerAssets := .yes, donorPermanentlyUnableToDeclare := .yes,
  courtReplacedDonorConsent := Event.known 15 }

private def testamentRisk : DirectedManagementFacts := {
  giftInstructions with
  administration := { excludedEstate with exclusion := .none }, instructionWouldSubstantiallyEndangerAssets := .yes,
  donorAlive := .no, courtSetAsideInstruction := Event.known 15 }

private def estateInventory : InventoryFacts := {
  legalParentManagementForAcquisition := .yes, source := .estate, valueForWholeAcquisition := .known 1500001,
  validContraryDirectionAppliesToAsset := .no, containsHouseholdGoods := .yes, householdValueTogetherStated := .yes,
  requiredOtherAssetsListed := .yes, declarationOfAccuracyAndCompleteness := .yes,
  properlyFiledWithCourt := Event.known 14, filingRequirementPastDue := .yes,
  requiredCourtOrderEffective := noEvent }

private def omittedInventory : InventoryFacts := {
  estateInventory with
  properlyFiledWithCourt := noEvent, requiredCourtOrderEffective := Event.known 20,
  actualRecorder := some .notary, recorderIsLegallyCompetent := .yes }

private def exactThreshold : InventoryFacts := { omittedInventory with valueForWholeAcquisition := .known 1500000, requiredCourtOrderEffective := noEvent }

private def exemptByDirection : InventoryFacts := { estateInventory with validContraryDirectionAppliesToAsset := .yes }

private def barredGift : GiftFacts := {
  actsAsParentRepresentative := .yes, kind := .representativeGift, meetsMoralDuty := .no, meetsConsiderationOfDecency := .no }

private def invest : MoneyFacts := {
  portionIsChildMoneyUnderParentalManagement := .yes, mustBeHeldForExpenses := .no, compliesWithEconomicAdministration := .yes }

private def noRecurring : RecurringContractFacts := {
  kind := .other, bindsChildToRecurringPayments := .no, continuesMoreThanYearAfterMajority := .no,
  littleEconomicImportanceToChild := .no, childCanTerminateAfterMajority := .no,
  terminableByEndOfNineteenthYear := .no, noDisadvantageOnTermination := .no }

private def recurringBase : RecurringContractFacts := {
  noRecurring with
  kind := .rentLeaseOrOtherPeriodic, bindsChildToRecurringPayments := .yes, continuesMoreThanYearAfterMajority := .yes }

private def emptyReferredGrounds : ApprovalFacts := {
  parentRepresentsChildInAct := .yes, land1850Ground := .no, landAct := .other, estate1851Number1Ground := .no,
  estate1851Number3Ground := .no, estate1851OtherGround := .no, inheritanceAct := .other,
  childCalledOnlyAfterRepresentingParentDisclaimer := .no, parentAlsoCalledAlongsideChild := .no,
  company1852Ground := .no, recurring := noRecurring, operatingLease1853Number2Ground := .no,
  other1854Number1Ground := .no, credit1854Number2Ground := .no, negotiablePaper1854Number3Ground := .no,
  assumption1854Number4Ground := .no, guarantee1854Number5Ground := .no, other1854Number6To8Ground := .no,
  exemption := { kind := .other, exemptionEffective := noEvent } }

private def landApproval : ApprovalFacts := { emptyReferredGrounds with land1850Ground := .yes }

private def landCharge : ApprovalFacts := { landApproval with landAct := .commitmentToDisposeOfCharge }

private def inheritedAfterParent : ApprovalFacts := {
  emptyReferredGrounds with
  estate1851Number1Ground := .yes, inheritanceAct := .disclaimerOfInheritanceOrLegacy,
  childCalledOnlyAfterRepresentingParentDisclaimer := .yes }

private def calledBesideChild : ApprovalFacts := { inheritedAfterParent with parentAlsoCalledAlongsideChild := .yes }

private def estatePartition : ApprovalFacts := {
  emptyReferredGrounds with estate1851Number1Ground := .yes, inheritanceAct := .estatePartitionContract }

private def communityExit : ApprovalFacts := {
  emptyReferredGrounds with estate1851Number3Ground := .yes, inheritanceAct := .withdrawalAgreementFromEstateCommunity }

private def ongoingContract : ApprovalFacts := { emptyReferredGrounds with recurring := recurringBase }

private def terminationWithoutDisadvantage : ApprovalFacts := {
  ongoingContract with recurring := { recurringBase with
    childCanTerminateAfterMajority := .yes, terminableByEndOfNineteenthYear := .yes, noDisadvantageOnTermination := .yes } }

private def creditRelief : ApprovalFacts := {
  emptyReferredGrounds with
  credit1854Number2Ground := .yes,
  exemption := {
    kind := .section1854Two, parentsApplied := .yes, managingAssetsIncludesBusiness := .yes,
    otherSpecialAssetManagementReasons := .no, exemptionEffective := Event.known 14, coversActUnderReview := .yes } }

private def timedContract : ApprovalHistory := {
  requirements := landApproval, kind := .contract, actAt := Event.known 10, priorCourtApprovalToParents := noEvent,
  reachedMajority := Event.known 30, subsequentDecision := .approval, courtDecisionToParents := Event.known 15,
  courtDecisionLegallyFinal := Event.known 15, subsequentNoticeByParents := Event.known 18,
  noticeCorrectlyCommunicatesDecision := .yes, requestForNoticeReceivedByParent := noEvent,
  verifiedEndOfSecondMonth := noEvent, adultPersonallyApprovedEffectively := noEvent,
  priorApprovalFalselyAsserted := .yes, counterpartyKnewAtContractFormation := .no, priorApprovalPresented := .no,
  immediateRejectionForNonPresentation := noEvent, hasApplicableStatutoryPeriod := .no, proceedingForApprovalOngoing := .no,
  courtNoticeToOtherCourtOrAuthority := noEvent }

private def demandWithLateNotice : ApprovalHistory := {
  timedContract with
  requestForNoticeReceivedByParent := Event.known 12, verifiedEndOfSecondMonth := Event.known 20,
  subsequentNoticeByParents := Event.known 21 }

private def noticeOnLastDay : ApprovalHistory := { demandWithLateNotice with subsequentNoticeByParents := Event.known 20 }

private def requestAfterNotice : ApprovalHistory := {
  timedContract with requestForNoticeReceivedByParent := Event.known 19, verifiedEndOfSecondMonth := {} }

private def refusalInstead : ApprovalHistory := { timedContract with subsequentDecision := .refusal }

private def approvalByFormerChild : ApprovalHistory := {
  timedContract with
  reachedMajority := Event.known 16, subsequentDecision := .other, courtDecisionToParents := noEvent,
  courtDecisionLegallyFinal := noEvent, subsequentNoticeByParents := noEvent,
  adultPersonallyApprovedEffectively := Event.known 17 }

private def adultApprovesDuringDemand : ApprovalHistory := {
  approvalByFormerChild with
  reachedMajority := Event.known 25, adultPersonallyApprovedEffectively := Event.known 27,
  requestForNoticeReceivedByParent := Event.known 12, verifiedEndOfSecondMonth := Event.known 30 }

private def adultApprovesAfterDemand : ApprovalHistory := {
  adultApprovesDuringDemand with adultPersonallyApprovedEffectively := Event.known 31 }

private def beforeActApproved : ApprovalHistory := {
  timedContract with priorCourtApprovalToParents := Event.known 8, priorApprovalFalselyAsserted := .no }

private def privateUnilateral : ApprovalHistory := { timedContract with kind := .unilateralToPrivatePerson }

private def refusedUnilateral : ApprovalHistory := {
  privateUnilateral with priorCourtApprovalToParents := Event.known 8, immediateRejectionForNonPresentation := Event.known 11 }

private def authorityUnilateral : ApprovalHistory := {
  privateUnilateral with
  requirements := calledBesideChild, kind := .unilateralToCourtOrAuthority, courtDecisionLegallyFinal := Event.known 18,
  hasApplicableStatutoryPeriod := .yes, proceedingForApprovalOngoing := .yes,
  courtNoticeToOtherCourtOrAuthority := Event.known 19 }

private def privateChildApproval : ApprovalHistory := {
  approvalByFormerChild with
  requirements := {
    emptyReferredGrounds with
    estate1851Number1Ground := .yes
    inheritanceAct := .disclaimerOfInheritanceOrLegacy },
  kind := .unilateralToPrivatePerson }

private def courtChildApproval : ApprovalHistory :=
  { privateChildApproval with kind := .unilateralToCourtOrAuthority }

private def earlyCourtFinality : ApprovalHistory :=
  { authorityUnilateral with courtDecisionLegallyFinal := Event.known 9 }

private def reportedBusiness : BusinessNoticeFacts := {
  parentsOperateNewBusinessForChild := .yes, filedWithFamilyCourt := Event.known 14,
  includesBeginning := .yes, includesKind := .yes, includesExtent := .yes }

private def childMovable : ChildFundsFacts := {
  parentsCausedAcquisition := .yes, usedChildsFunds := .yes, acquisitionLegallyObtained := Event.known 12,
  object := .movable, parentsIntendOtherAccount := .no, assignmentSuffices := .no }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem administrationCases :
    (parentsCannotAdministerAsset excludedEstate).established = true ∧
    (parentsCannotAdministerSurrogate { excludedEstate with assetLink := .rightBelongingToAsset }).established = true ∧
    (parentsCannotAdministerSurrogate { excludedEstate with assetLink := .compensationForLossOrDamageOrTaking }).established = true ∧
    (parentsCannotAdministerSurrogate { excludedEstate with assetLink := .relatedTransaction }).established = true ∧
    (parentsCannotAdministerAsset { excludedEstate with assetLink := .outside }).established false = true ∧
    (otherParentAdministers soleMotherAdministration .mother).established = true ∧
    (otherParentRepresents soleMotherAdministration .father).established false = true ∧
    (designatedCustodianAdministers excludedEstate 11).established false = true ∧
    (designatedCustodianAdministers excludedEstate 12).established = true := by decide

theorem donorDirectionCases :
    (dutyToFollowInstructions giftInstructions 15).established = true ∧
    (donorPermitsDeviation donorConsented 15).established = true ∧
    (dutyToFollowInstructions donorConsented 15).established false = true ∧
    (courtMaySetAsideInstruction courtReplaced).established false = true ∧
    (courtMayReplaceDonorConsent courtReplaced).established = true ∧
    (courtMayReplaceDonorConsent { courtReplaced with instructionWouldSubstantiallyEndangerAssets := .no }).established false = true ∧
    (validCourtInstructionDeviation courtReplaced 14).established false = true ∧
    (validCourtInstructionDeviation courtReplaced 15).established = true ∧
    (courtMaySetAsideInstruction testamentRisk).established = true := by decide

theorem inventoryThresholdAndFormCases :
    (inventoryRequired exactThreshold).established false = true ∧ (inventoryRequired estateInventory).established = true ∧
    (inventoryRequired exemptByDirection).established false = true ∧
    unresolved (inventoryRequired { estateInventory with valueForWholeAcquisition := .unknown }) = true ∧
    (inventoryComplied estateInventory 20).established = true ∧
    (missingOrInadequateInventory { estateInventory with declarationOfAccuracyAndCompleteness := .no } 20).established = true ∧
    (missingOrInadequateInventory omittedInventory 20).established = true ∧
    (missingOrInadequateInventory exactThreshold 20).established false = true ∧
    (assignedInventoryRecorder omittedInventory 20).established = true := by decide

theorem permissionAndInvestmentCases :
    (statutorilyBarredGift barredGift).established = true ∧
    (giftNotBarredBy1641 { barredGift with meetsMoralDuty := .yes }).established = true ∧
    (giftNotBarredBy1641 { barredGift with meetsConsiderationOfDecency := .yes }).established = true ∧
    (statutorilyBarredGift { barredGift with kind := .ordinaryHandingOver }).established false = true ∧
    (statutorilyBarredGift { barredGift with kind := .giftReceived }).established false = true ∧
    (mustInvestMoney invest).established = true ∧
    (heldForExpenses { invest with mustBeHeldForExpenses := .yes }).established = true ∧
    unresolved (mustInvestMoney { invest with mustBeHeldForExpenses := .unknown }) = true := by decide

theorem approvalReferralCases :
    (approvalRequired landApproval 18).established = true ∧ (approvalRequired landCharge 18).established false = true ∧
    (approvalRequired { landCharge with company1852Ground := .yes } 18).established = true ∧
    (approvalRequired inheritedAfterParent 18).established false = true ∧ (approvalRequired calledBesideChild 18).established = true ∧
    (approvalRequired estatePartition 18).established false = true ∧ (approvalRequired communityExit 18).established false = true ∧
    (approvalRequired { emptyReferredGrounds with operatingLease1853Number2Ground := .yes } 18).established false = true ∧
    (approvalRequired { emptyReferredGrounds with other1854Number6To8Ground := .yes } 18).established false = true ∧
    (approvalRequired creditRelief 13).established = true ∧ (approvalRequired creditRelief 14).established false = true ∧
    (approvalRequired { creditRelief with guarantee1854Number5Ground := .yes } 14).established = true := by decide

theorem recurrenceAndWelfareCases :
    (approvalRequired ongoingContract 18).established = true ∧
    (approvalForParentRecurringContract { recurringBase with continuesMoreThanYearAfterMajority := .no }).established false = true ∧
    (approvalForParentRecurringContract { recurringBase with kind := .training }).established false = true ∧
    (approvalForParentRecurringContract { recurringBase with kind := .employment }).established false = true ∧
    (approvalForParentRecurringContract { recurringBase with littleEconomicImportanceToChild := .yes }).established false = true ∧
    (approvalRequired terminationWithoutDisadvantage 18).established false = true ∧
    (determineCourtApprovalDuty landApproval .no 18).established = true ∧
    unresolved (determineCourtApprovalDuty landApproval .unknown 18) = true ∧
    (determineCourtApprovalDuty landApproval .yes 18).established false = true := by decide

theorem contractApprovalChronologyCases :
    (priorApprovalEffective beforeActApproved).established = true ∧
    (contractPendingApproval timedContract 17).established = true ∧
    (contractApprovedAfterward timedContract 17).established false = true ∧
    (contractApprovedAfterward timedContract 18).established = true ∧
    (refusalCommunicated refusalInstead 18).established = true ∧
    (applicableNoticePeriod demandWithLateNotice 18).established = true ∧
    (refusalBySilenceAfterDemand demandWithLateNotice 20).established false = true ∧
    (refusalBySilenceAfterDemand demandWithLateNotice 21).established = true ∧
    (refusalBySilenceAfterDemand { demandWithLateNotice with requestForNoticeReceivedByParent := Event.known 9 }
      21).established false = true ∧
    (contractApprovedAfterward demandWithLateNotice 22).established false = true ∧
    (contractApprovedAfterward noticeOnLastDay 20).established = true ∧
    (contractApprovedAfterward requestAfterNotice 20).established = true ∧
    (adultApprovalInPlaceOfCourt approvalByFormerChild 16).established false = true ∧
    (adultApprovalInPlaceOfCourt approvalByFormerChild 17).established = true ∧
    (contractApprovedAfterward approvalByFormerChild 18).established = true ∧
    (contractApprovedAfterward adultApprovesDuringDemand 29).established = true ∧
    (refusalBySilenceAfterDemand adultApprovesDuringDemand 31).established false = true ∧
    (contractApprovedAfterward adultApprovesDuringDemand 31).established = true ∧
    (refusalBySilenceAfterDemand adultApprovesAfterDemand 31).established = true ∧
    (adultApprovalInPlaceOfCourt adultApprovesAfterDemand 31).established false = true ∧
    (contractApprovedAfterward adultApprovesAfterDemand 31).established false = true := by decide

theorem withdrawalAndUnilateralCases :
    (mayWithdrawForFalseAssertion timedContract 17).established = true ∧
    (mayWithdrawForFalseAssertion timedContract 18).established false = true ∧
    (mayWithdrawForFalseAssertion { timedContract with counterpartyKnewAtContractFormation := .yes } 17).established false = true ∧
    (unilateralInvalidWithoutCourt privateUnilateral 14).established = true ∧
    (rejectedUnilateralDespiteApproval refusedUnilateral 18).established = true ∧
    (rejectedUnilateralDespiteApproval { refusedUnilateral with immediateRejectionForNonPresentation := noEvent } 18).established false = true ∧
    (rejectedUnilateralDespiteApproval { refusedUnilateral with immediateRejectionForNonPresentation := Event.known 9 }
      18).established false = true ∧
    (unilateralInvalidWithoutCourt authorityUnilateral 14).established false = true ∧
    (authorityActWaitsForApproval authorityUnilateral 17).established = true ∧
    (authorityActApproved authorityUnilateral 17).established false = true ∧
    (authorityActApproved authorityUnilateral 18).established = true ∧
    (statutoryPeriodSuspended authorityUnilateral 17).established = true ∧
    (statutoryPeriodSuspended authorityUnilateral 18).established false = true ∧
    (courtOwesNoticeOfFinalDecision authorityUnilateral 18).established = true := by decide

theorem ownApprovalAndAuthorityFinalityRequireTheExactProceduralPath :
    (priorApprovalEffective beforeActApproved).established = true ∧
    (adultApprovalInPlaceOfCourt { approvalByFormerChild with priorCourtApprovalToParents := Event.known 8 }
      18).established false = true ∧
    (adultApprovalInPlaceOfCourt { approvalByFormerChild with actAt := Event.known 17 }
      18).established false = true ∧
    (unilateralInvalidWithoutCourt privateChildApproval 18).established = true ∧
    (adultApprovalInPlaceOfCourt privateChildApproval 18).established false = true ∧
    (adultApprovalInPlaceOfCourt { privateChildApproval with kind := .unilateralWithoutPrivateAddressee }
      18).established false = true ∧
    unresolved (authorityActApproved courtChildApproval 18) = true ∧
    (authorityActApproved { courtChildApproval with adultApprovalEffectiveInAuthorityProceeding := .yes }
      18).established = true ∧
    (authorityActApproved { courtChildApproval with adultApprovalEffectiveInAuthorityProceeding := .no }
      18).established false = true ∧
    (authorityActApproved earlyCourtFinality 19).established false = true ∧
    (authorityActApproved { authorityUnilateral with courtDecisionLegallyFinal := Event.known 14 }
      19).established false = true ∧
    (authorityActApproved { authorityUnilateral with reachedMajority := Event.known 16 }
      19).established false = true ∧
    unresolved (authorityActApproved { authorityUnilateral with reachedMajority := Event.known 18 } 19) = true := by decide

theorem businessAndChildFundsCases :
    (businessReportComplied reportedBusiness 18).established = true ∧
    (businessReportComplied { reportedBusiness with includesExtent := .no } 18).established false = true ∧
    (ownershipPassesToChild childMovable 11).established false = true ∧
    (ownershipPassesToChild childMovable 12).established = true ∧
    (ownershipPassesToChild { childMovable with object := .bearerPaper } 12).established = true ∧
    (ownershipPassesToChild { childMovable with object := .blankEndorsedOrderPaper } 12).established = true ∧
    (ownershipPassesToChild { childMovable with parentsIntendOtherAccount := .yes } 12).established false = true ∧
    unresolved (ownershipPassesToChild { childMovable with parentsIntendOtherAccount := .unknown } 12) = true ∧
    (otherRightPassesToChild { childMovable with object := .rightOnSuchObject } 12).established = true ∧
    (otherRightPassesToChild { childMovable with object := .otherAssignableRight, assignmentSuffices := .yes } 12).established = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (t : Tick := 20) : PackageCase :=
  { id, description, findings, asOf := some t }

private def adminCase (id text : String) (f : AdministrationFacts) : PackageCase :=
  demo id text (administrationBranches "Vermögensgegenstand A des Kindes K" f .mother 20)

private def directionCase (id text : String) (f : DirectedManagementFacts) : PackageCase :=
  demo id text (directionBranches "Verwaltungsanordnung zur Vermögensposition A" f 20)

private def inventoryCase (id text : String) (f : InventoryFacts) : PackageCase :=
  demo id text (inventoryBranches "Verzeichnis für den Erwerb des Kindes K" f 20)

private def giftCase (id text : String) (f : GiftFacts) : PackageCase :=
  demo id text (giftBranches "Gegenstand A als Vermögen des Kindes K" f)

private def approvalCase (id text : String) (f : ApprovalFacts) (welfareContrary : Evidence := .unknown) (t : Tick := 20) : PackageCase :=
  demo id text (approvalBranches "Genehmigung des konkret bezeichneten Geschäfts" f welfareContrary t) t

private def historyCase (id text : String) (f : ApprovalHistory) (t : Tick) : PackageCase :=
  demo id text (historyBranches "Rechtsgeschäft R für das Kind K" f t) t

private def acquisitionCase (id text : String) (f : ChildFundsFacts) : PackageCase :=
  demo id text (acquisitionBranches "Rechtserwerb mit Mitteln des Kindes K" f 20)

def package : Package := {
  id := "care-administration", title := "Verwaltung und Geschäftsbefugnisse im Kindesvermögen nach §§ 1638–1646 BGB", cases := [
    adminCase "VERM-EXCLUSION" "Testament schließt beide Eltern für das erworbene Nachlassvermögen von der Verwaltung aus. Ein Pfleger ist für genau diesen Gegenstand bestellt." excludedEstate,
    adminCase "VERM-SURROGATE-RIGHT" "Das Kind erwirbt Ersatz oder Folgevermögen aus einem Recht des ausgeschlossenen Vermögens."
      { excludedEstate with assetLink := .rightBelongingToAsset },
    adminCase "VERM-SURROGATE-LOSS" "Ein Ersatzanspruch wegen Verlustes oder Beschädigung steht in festgestelltem Zusammenhang mit dem ausgeschlossenen Vermögen."
      { excludedEstate with assetLink := .compensationForLossOrDamageOrTaking },
    adminCase "VERM-SURROGATE-TRANSACTION" "Ein auf den ausgeschlossenen Vermögensbestand bezogenes Rechtsgeschäft führt zum Folgeerwerb."
      { excludedEstate with assetLink := .relatedTransaction },
    adminCase "VERM-SURROGATE-OTHER" "Gegenstand steht in keinem der von der Anordnung erfassten Zusammenhänge."
      { excludedEstate with assetLink := .outside },
    adminCase "VERM-SOLE-PARENT" "Ausschluss betrifft nur den Vater. Die Mutter verwaltet und vertritt insoweit." soleMotherAdministration,
    directionCase "VERM-DIRECTION-BINDING" "Bei der Zuwendung wurde eine wirksame Verwaltungsanordnung getroffen. Der lebende Zuwendende hat keiner Abweichung zugestimmt." giftInstructions,
    directionCase "VERM-DIRECTION-DONOR-YES" "Der lebende Zuwendende hat einer Abweichung wirksam zugestimmt." donorConsented,
    directionCase "VERM-DIRECTION-COURT-SUBSTITUTES" "Der Zuwendende kann dauerhaft nicht erklären. Befolgung gefährdet das Kindesvermögen erheblich. Gericht hat die Zustimmung ersetzt." courtReplaced,
    directionCase "VERM-DIRECTION-DANGER-DOES-NOT-SUFFICE" "Der erreichbare Zuwendende lebt und hat nicht zugestimmt. Eine erhebliche Vermögensgefährdung ist festgestellt."
      { giftInstructions with instructionWouldSubstantiallyEndangerAssets := .yes },
    directionCase "VERM-DIRECTION-TESTAMENT-DANGER" "Befolgung einer testamentarischen Verwaltungsanordnung gefährdet das Vermögen erheblich. Sie wurde gerichtlich aufgehoben." testamentRisk,
    inventoryCase "VERM-INVENTORY-ESTATE" "Erwerb oberhalb der gesetzlichen Wertgrenze. Vollständiges richtig versichertes Verzeichnis mit Haushaltsgesamtwert wurde eingereicht." estateInventory,
    inventoryCase "VERM-INVENTORY-THRESHOLD" "Erwerb beträgt genau 15.000 Euro. Das grundsätzliche Verzeichnis wurde nicht eingereicht, weil die Wertausnahme erfasst ist." exactThreshold,
    inventoryCase "VERM-INVENTORY-DIRECTION" "Für diesen Teil oberhalb der Wertgrenze greift eine wirksame abweichende Anordnung." exemptByDirection,
    inventoryCase "VERM-INVENTORY-OTHER-DEATH" "Erwerb sonst anlässlich des Sterbefalls erfüllt die Anfrage nach Verzeichnis." { estateInventory with source := .otherDeathRelated },
    inventoryCase "VERM-INVENTORY-MAINTENANCE" "Abfindung wurde anstelle von Unterhalt gewährt." { estateInventory with source := .maintenanceSubstitution },
    inventoryCase "VERM-INVENTORY-GRATUITOUS" "Der Erwerb geht auf eine unentgeltliche Zuwendung zurück." { estateInventory with source := .gratuitousTransfer },
    inventoryCase "VERM-INVENTORY-MISSING" "Eine überfällige Einreichung fehlt. Ein zuständiger Notar ist für die Aufnahme bestimmt." omittedInventory,
    inventoryCase "VERM-INVENTORY-INSUFFICIENT" "Das eingereichte Verzeichnis enthält die erforderliche Versicherung nicht."
      { estateInventory with declarationOfAccuracyAndCompleteness := .no },
    inventoryCase "VERM-INVENTORY-VALUE-OPEN" "Der rechtlich maßgebliche Wert des Erwerbs ist noch unbekannt."
      { estateInventory with valueForWholeAcquisition := .unknown },
    giftCase "VERM-GIFT-BAR" "Eltern wollen in gesetzlicher Vertretung des Kindes eine Schenkung ohne Ausnahme vornehmen." barredGift,
    giftCase "VERM-GIFT-MORAL" "Die konkrete Schenkung entspricht einer sittlichen Pflicht." { barredGift with meetsMoralDuty := .yes },
    giftCase "VERM-GIFT-DECENCY" "Die konkrete Schenkung entspricht der gesetzlich erfassten Rücksicht auf den Anstand." { barredGift with meetsConsiderationOfDecency := .yes },
    giftCase "VERM-ORDINARY-HANDING-OVER" "Eine gewöhnliche Überlassung ist rechtlich als andere Handlung ohne Schenkungscharakter festgestellt."
      { barredGift with kind := .ordinaryHandingOver },
    demo "VERM-MONEY-INVESTMENT" "Der betrachtete Geldanteil unterliegt elterlicher Verwaltung und ist für absehbare Ausgaben nicht bereitzuhalten."
      (moneyBranches "Geldanteil des Kindes K" invest),
    demo "VERM-MONEY-EXPENSES" "Der konkret betrachtete Geldanteil muss zur Bestreitung rechtlich zugeordneter Ausgaben bereitgehalten werden."
      (moneyBranches "Geldanteil des Kindes K" { invest with mustBeHeldForExpenses := .yes }),
    approvalCase "VERM-APPROVAL-REAL-ESTATE" "Die auf ein Grundstück bezogene Verfügung fällt unter § 1850. Gegenteiliges Kindeswohl ist nach wirtschaftlicher Bewertung ausgeschlossen." landApproval .no,
    approvalCase "VERM-APPROVAL-CHARGE-COMMITMENT" "Verpflichtung gerade zur Verfügung über ein Grundpfandrecht ist als solche festgestellt." landCharge,
    approvalCase "VERM-APPROVAL-CHARGE-DISPOSAL" "Verfügung über ein Grundpfandrecht ist als solche festgestellt." { landCharge with landAct := .disposalOfCharge },
    approvalCase "VERM-APPROVAL-CHARGE-OTHER-GROUND" "Die Grundpfandrechtsausnahme wird von einem eigenständigen gesellschaftsrechtlichen Genehmigungstatbestand begleitet."
      { landCharge with company1852Ground := .yes },
    approvalCase "VERM-APPROVAL-SUCCESSIVE" "Kind wurde erst durch Ausschlagung des vertretenden Elternteils berufen. Dieser war nicht neben dem Kind berufen." inheritedAfterParent,
    approvalCase "VERM-APPROVAL-CALLED-ALONGSIDE" "Kind wird hinsichtlich des bezeichneten Erwerbs durch Ausschlagung betroffen. Der vertretende Elternteil war neben dem Kind berufen." calledBesideChild,
    approvalCase "VERM-APPROVAL-PARTITION" "Geprüft wird der konkret bestimmte Erbauseinandersetzungsvertrag." estatePartition,
    approvalCase "VERM-APPROVAL-COMMUNITY-EXIT" "Das Kind scheidet nach der konkret bezeichneten Vereinbarung aus einer Erbengemeinschaft aus." communityExit,
    approvalCase "VERM-APPROVAL-LONG-CONTRACT" "Der Mietvertrag mit wiederkehrenden Leistungen dauert nach Volljährigkeit länger als ein Jahr fort. Alle drei Ausnahmen sind ausdrücklich ausgeschlossen." ongoingContract,
    approvalCase "VERM-APPROVAL-ONE-YEAR" "Ein als eingrenzbare Dauerschuldverpflichtung festgestellter Vertrag dauert exakt bis ein Jahr nach Volljährigkeit."
      { ongoingContract with recurring := { recurringBase with continuesMoreThanYearAfterMajority := .no } },
    approvalCase "VERM-APPROVAL-TRAINING" "Der länger fortdauernde Vertrag ist ein Ausbildungsvertrag."
      { ongoingContract with recurring := { recurringBase with kind := .training } },
    approvalCase "VERM-APPROVAL-SMALL" "Der länger fortdauernde Vertrag ist von geringer wirtschaftlicher Bedeutung."
      { ongoingContract with recurring := { recurringBase with littleEconomicImportanceToChild := .yes } },
    approvalCase "VERM-APPROVAL-TERMINABLE" "Das Kind kann nach Volljährigkeit bis zum maßgeblichen Alter ohne eigene Nachteile kündigen." terminationWithoutDisadvantage,
    approvalCase "VERM-APPROVAL-TERMINATION-DISADVANTAGE" "Rechtzeitige Kündigung nach Volljährigkeit wäre nur mit einem eigenen Nachteil möglich."
      { terminationWithoutDisadvantage with recurring := { terminationWithoutDisadvantage.recurring with noDisadvantageOnTermination := .no } },
    approvalCase "VERM-APPROVAL-LEASE-EXCLUDED" "Außer dem ausgeschlossenen § 1853 Satz 1 Nummer 2 ist kein Genehmigungsgrund belegt."
      { emptyReferredGrounds with operatingLease1853Number2Ground := .yes },
    approvalCase "VERM-APPROVAL-OTHER-EXCLUDED" "Der geprüfte Vergleich fällt unter eine der ausgeschlossenen § 1854 Nummern 6 bis 8."
      { emptyReferredGrounds with other1854Number6To8Ground := .yes },
    approvalCase "VERM-APPROVAL-WELFARE-OPEN" "Das Genehmigungserfordernis ist festgestellt. Kindeswohl unter wirtschaftlichen Gesichtspunkten ist noch nicht beurteilt." landApproval,
    approvalCase "VERM-APPROVAL-CREDIT-RELIEF" "Wirksame gerichtliche Befreiung aus einem gesetzlich genannten Grund betrifft genau den Kredit." creditRelief,
    approvalCase "VERM-APPROVAL-OTHER-UNEXEMPT" "Für Kredit besteht eine gerichtliche Befreiung. Eine unabhängige Bürgschaft ist vom geprüften Genehmigungsausschnitt nicht befreit."
      { creditRelief with guarantee1854Number5Ground := .yes },
    historyCase "VERM-HISTORY-PRIOR" "Gerichtliche Genehmigung gelangt wirksam vor dem Geschäft an die Eltern." beforeActApproved 18,
    historyCase "VERM-HISTORY-PENDING" "Gericht hat später genehmigt. Die Eltern haben die Genehmigung bis zum ausgewerteten Zeitpunkt dem anderen Teil noch nicht mitgeteilt." timedContract 17,
    historyCase "VERM-HISTORY-COMMUNICATED" "Spätere gerichtliche Genehmigung wurde dem anderen Teil von den Eltern wirksam mitgeteilt." timedContract 18,
    historyCase "VERM-HISTORY-REFUSED" "Die Eltern teilen die gerichtliche Verweigerung wirksam mit." refusalInstead 18,
    historyCase "VERM-HISTORY-LATE-NOTICE" "Rechtlich ermittelter letzter Zeitpunkt für die Mitteilung nach Aufforderung ist abgelaufen. Die Genehmigung ging erst danach zu." demandWithLateNotice 22,
    historyCase "VERM-HISTORY-LAST-DAY" "Mitteilung der Genehmigung erreicht den anderen Teil am letzten rechtlich bestimmten Zeitpunkt." noticeOnLastDay 20,
    historyCase "VERM-HISTORY-REQUEST-AFTER-NOTICE" "Die Genehmigung war bereits wirksam mitgeteilt, bevor der andere Teil erneut nachfragte. Eine Berechnung des dazu behaupteten Fristendes bleibt offen." requestAfterNotice 20,
    historyCase "VERM-HISTORY-ADULT" "Die volljährig gewordene frühere Minderjährige erklärt anschließend die eigene wirksame Genehmigung." approvalByFormerChild 18,
    historyCase "VERM-HISTORY-ADULT-BEFORE-DEADLINE" "Nach Volljährigkeit erteilt die betroffene Person noch innerhalb der laufenden Mitteilungsfrist selbst eine wirksame Genehmigung." adultApprovesDuringDemand 31,
    historyCase "VERM-HISTORY-ADULT-AFTER-DEADLINE" "Die eigene Genehmigung wird erst abgegeben, nachdem die wirksame Mitteilungsfrist ohne Mitteilung ablief." adultApprovesAfterDemand 31,
    historyCase "VERM-HISTORY-ADULT-ACT-AFTER-MAJORITY" "Die Person ist schon t16 volljährig. In der Akte ist gleichwohl eine elterliche Erklärung zum Geschäft t17 und eine eigene Erklärung derselben Person verzeichnet."
      { approvalByFormerChild with actAt := Event.known 17 } 18,
    historyCase "VERM-HISTORY-WITHDRAWAL" "Genehmigung wurde wahrheitswidrig behauptet. Der andere Teil kannte ihr Fehlen bei Abschluss nicht. Die Mitteilung liegt noch nicht vor." timedContract 17,
    historyCase "VERM-HISTORY-KNOWLEDGE" "Bei wahrheitswidriger Behauptung kannte der andere Teil das Fehlen der Genehmigung bei Abschluss."
      { timedContract with counterpartyKnewAtContractFormation := .yes } 17,
    historyCase "VERM-HISTORY-UNILATERAL" "Genehmigungspflichtige einseitige Erklärung an einen privaten Empfänger ist ohne vorherige Genehmigung abgegeben." privateUnilateral 18,
    historyCase "VERM-HISTORY-PRIVATE-ADULT-APPROVAL" "Die Eltern erklären die Ausschlagung des Vermächtnisses gegenüber dem Beschwerten ohne vorherige Genehmigung. In der Akte ist eine eigene Erklärung der volljährig Gewordenen als wirksame Genehmigung bezeichnet." privateChildApproval 18,
    historyCase "VERM-HISTORY-UNILATERAL-REJECTED" "Genehmigung liegt vorher vor, wurde aber nicht vorgelegt. Empfänger weist die Erklärung aus diesem Grund unverzüglich zurück." refusedUnilateral 18,
    historyCase "VERM-HISTORY-UNILATERAL-NOT-REJECTED" "Genehmigung liegt vorher vor und wurde nicht vorgelegt. Eine Zurückweisung ist ausdrücklich ausgeblieben."
      { refusedUnilateral with immediateRejectionForNonPresentation := noEvent } 18,
    historyCase "VERM-HISTORY-AUTHORITY-PENDING" "Genehmigungspflichtige einseitige Erklärung ist gegenüber Gericht oder Behörde abgegeben. Das Verfahren dauert an, Rechtskraft ist noch nicht eingetreten." authorityUnilateral 17,
    historyCase "VERM-HISTORY-AUTHORITY-FINAL" "Genehmigungsbeschluss ist rechtskräftig. Das Familiengericht teilt die wirksame Entscheidung anschließend mit."
      { authorityUnilateral with proceedingForApprovalOngoing := .no } 19,
    historyCase "VERM-HISTORY-AUTHORITY-FINALITY-BEFORE-ACT" "Einseitige Erklärung und Beschluss sind mit t10 und t15 belegt. Die dazu vermerkte Rechtskraft bei t9 liegt bereits vor dem erklärten Geschäft."
      earlyCourtFinality 19,
    historyCase "VERM-HISTORY-AUTHORITY-ADULT-PROCEDURE-OPEN" "Die Erklärung gegenüber der Behörde fällt unter das Genehmigungserfordernis. Die Verfahrenszuordnung der eigenen Erklärung nach Volljährigkeit bleibt offen." courtChildApproval 18,
    historyCase "VERM-HISTORY-AUTHORITY-ADULT-APPROVED" "Zu der Erklärung gegenüber dem Gericht ist die eigene Genehmigung nach Volljährigkeit im konkreten Verfahren rechtlich bestätigt."
      { courtChildApproval with adultApprovalEffectiveInAuthorityProceeding := .yes } 18,
    demo "VERM-BUSINESS-REPORTED" "Eltern zeigen ein neues Erwerbsgeschäft im Namen des Kindes mit Beginn, Art und Umfang an."
      (businessBranches "Erwerbsgeschäft für das Kind K" reportedBusiness 20),
    demo "VERM-BUSINESS-INCOMPLETE" "Die Anzeige für das neue Erwerbsgeschäft enthält keinen Umfang."
      (businessBranches "Erwerbsgeschäft für das Kind K" { reportedBusiness with includesExtent := .no } 20),
    acquisitionCase "VERM-ACQUISITION-MOVABLE" "Eltern erwerben eine bewegliche Sache mit Mitteln und für Rechnung des Kindes." childMovable,
    acquisitionCase "VERM-ACQUISITION-BEARER" "Eltern erwerben ein Inhaberpapier für Rechnung des Kindes mit Kindesmitteln." { childMovable with object := .bearerPaper },
    acquisitionCase "VERM-ACQUISITION-ORDER" "Blankoindossament des bezeichneten Orderpapiers und Erwerb für Rechnung des Kindes sind festgestellt."
      { childMovable with object := .blankEndorsedOrderPaper },
    acquisitionCase "VERM-ACQUISITION-OWN-ACCOUNT" "Erwerb erfolgt mit Kindesmitteln. Die Eltern geben einen Erwerb außerhalb der Kindesrechnung ausdrücklich vor."
      { childMovable with parentsIntendOtherAccount := .yes },
    acquisitionCase "VERM-ACQUISITION-OPEN" "Ob die Eltern für eine andere Rechnung erwerben wollen, ist offen."
      { childMovable with parentsIntendOtherAccount := .unknown },
    acquisitionCase "VERM-ACQUISITION-MOVABLE-RIGHT" "Erwerb eines Rechts an einer der bezeichneten beweglichen Sachen mit Kindesmitteln."
      { childMovable with object := .rightOnSuchObject },
    acquisitionCase "VERM-ACQUISITION-ASSIGNABLE" "Ein anderes Recht wird erworben. Zur Übertragung des Rechts genügt nach Prüfung ein Abtretungsvertrag."
      { childMovable with object := .otherAssignableRight, assignmentSuffices := .yes }] }

end GermanLegalLean.BGB.CareAdministration
