import GermanLegalLean.Statutes.BGB.ConditionalActs
import GermanLegalLean.Statutes.BGB.ContractObligations
import GermanLegalLean.Statutes.BGB.ConsumerToleratedOverdraft
import GermanLegalLean.Statutes.BGB.KinshipAndParentage
import GermanLegalLean.Statutes.BGB.LimitationEffects
import GermanLegalLean.Statutes.BGB.Possession
import GermanLegalLean.Statutes.BGB.PurchaseObligationsAndLegalDefects
import GermanLegalLean.Statutes.BGB.PurchaseProductConformity

namespace GermanLegalLean.Verification.PackageCounterexamples

open BGB

private def supports (branches : List (Branch α)) (id : String) : Bool :=
  branches.any (fun branch => branch.id == id && branch.supported)

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any (fun branch => branch.id == id &&
    !branch.supported && !branch.guard.established false)

private def condition (interventionAt : Tick) : ConditionalActs.Facts := {
  madeAt := 2
  asOf := 10
  otherwiseMade := .yes
  agreedAtMaking := .yes
  actualOccurrenceByAssessment := .yes
  actualAt := some 8
  interferenceClosed := .yes
  interference := some ⟨.procurement, interventionAt, .yes, .yes, .yes, none⟩ }

/-- § 162 Abs. 2. Die Herbeiführung muss den tatsächlichen Eintritt verursacht haben können. -/
theorem lateInterferenceCannotTriggerNonEntryFiction :
    (condition 9).impossibleCausality = true ∧
    supports (ConditionalActs.branches (condition 9)) "condition-deemed-not-entered" = false ∧
    supports (ConditionalActs.branches (condition 3)) "condition-deemed-not-entered" = true := by
  decide

private def enforcement (related : Evidence) : LimitationEffects.RestartFacts := {
  claim := "Forderung A"
  time := 7
  asOf := 12
  kind := .enforcementAct
  qualifiedEvent := .yes
  restartStillPossible := .yes
  cancellation := some ⟨9, related, .quashedForMissingLegalRequirements, .yes⟩
  cancellationClosed := .unknown }

/-- § 212 Abs. 2. Die Zuordnung einer Aufhebung und die Vollständigkeit des Verlaufs sind eigene Fragen. -/
theorem unrelatedCancellationLeavesRestartOpen :
    unresolved (LimitationEffects.restartRules (enforcement .no)) "limitation-restart" = true ∧
    supports (LimitationEffects.restartRules (enforcement .yes)) "limitation-restart-deemed-absent" = true := by
  decide

private def day := Std.Time.PlainDate.ofYearMonthDayClip 2029 6 21
private def item : Possession.Thing := ⟨"Inventarstück A", .movable⟩
private def powerOfControl : Possession.ControlAcquisition :=
  ⟨item, "S", ⟨day, 10⟩, .occurred ⟨day, 5⟩, .yes, .no⟩
private def servantOfBusiness : Possession.ServantFacts :=
  ⟨item, "A", "S", ⟨day, 10⟩, .occurred ⟨day, 5⟩, .business, .yes, .yes⟩

/-- §§ 854 und 855. Das Besitzdienerverhältnis verdrängt den Erwerb nur für dieselbe Sachherrschaft. -/
theorem servantRolePreventsOwnPossession :
    (Possession.servantPossessionRule servantOfBusiness).supported = true ∧
    (Possession.controlAcquisitionWithServantRule powerOfControl servantOfBusiness).supported = false ∧
    (Possession.controlAcquisitionWithServantRule powerOfControl
      { servantOfBusiness with thing := ⟨"Inventarstück B", .movable⟩ }).supported = true := by
  decide

private def consularRecord (expiry : Tick) : KinshipAndParentage.HealingFacts := {
  domesticEntry := { occurred := .no }
  consularRecognition := .known 12
  consularMotherConsent := { occurred := .no }
  noEntryAtConsularRecord := .yes
  erroneousApprovalNote := .no
  noInstructionByImmigrationAuthority := .yes
  adjustmentFromConsularRecordVerified := .yes
  firstMomentAfterConsularPeriod := some expiry }

private def foreignConsent : KinshipAndParentage.ForeignConsentFacts :=
  ⟨.yes, .no, { occurred := .no }⟩

/-- § 1598 Abs. 2. Eine als abgelaufen bezeichnete Frist muss nach der Beurkundung enden. -/
theorem consularCureRequiresLaterExpiry :
    (KinshipAndParentage.healedByDelay (consularRecord 4) foreignConsent 13).established = false ∧
    (KinshipAndParentage.healedByDelay (consularRecord 120) foreignConsent 120).established = true := by
  decide

private def formalContract : ContractObligations.FormalContract :=
  ⟨20, ⟨"Verpflichtungsvertrag Z", 7, .yes⟩⟩

private def landPurchase (entryMatches : Evidence) : ContractObligations.LandFacts := {
  toFormalContract := formalContract
  parcel := "Parzelle E"
  commitment := .acquireOwnership
  notarialFormAtConclusion := .no
  conveyance := ⟨some ⟨"Parzelle E", ⟨"Auflassung", 8, .yes⟩, .yes⟩, .yes⟩
  registration := ⟨some ⟨"Parzelle E", ⟨"Eigentumseintragung", 12, .yes⟩, entryMatches⟩, .yes⟩ }

/-- § 311b Abs. 1 Satz 2. Die Eintragung muss gerade dem betroffenen Vertrag zugehören. -/
theorem landFormCureRequiresMatchingRegistration :
    (ContractObligations.landRules (landPurchase .yes)).any (fun branch =>
      branch.outcome == .landFormCured && branch.supported && branch.eventAt == some 12) = true ∧
    supports (ContractObligations.landRules { landPurchase .yes with asOf := 11 }) "land-defect-cured" = false ∧
    supports (ContractObligations.landRules (landPurchase .no)) "land-defect-before-cure" = true ∧
    unresolved (ContractObligations.landRules (landPurchase .unknown)) "land-defect-cured" = true := by
  decide

private def agreementOfFutureHeirs (concern : ContractObligations.EstateConcern) :
    ContractObligations.EstateFacts := {
  toFormalContract := formalContract
  concern
  thirdPersonAliveAtConclusion := .yes
  amongFutureStatutoryHeirs := .yes
  concernsShareOfOneOfThem := .yes
  varyingConsequenceOfDefectiveForm := .no
  formEvidenceAtConclusion := {
    jointNotarialRecording := .no
    recordedOffer := .no
    recordedAcceptance := .no
    judicialSettlement := .no } }

/-- § 311b Abs. 4 und 5. Der Pflichtteilsvertrag kann unter die Ausnahme fallen, das Vermächtnis nicht. -/
theorem estateExceptionDistinguishesCompulsoryShareAndLegacy :
    supports (ContractObligations.estateRules (agreementOfFutureHeirs .legacy))
      "living-estate-benefit-agreement-void" = true ∧
    supports (ContractObligations.estateRules (agreementOfFutureHeirs .compulsoryShare))
      "living-estate-benefit-agreement-void" = false ∧
    supports (ContractObligations.estateRules (agreementOfFutureHeirs .compulsoryShare))
      "future-statutory-heirs-form-nullity" = true := by
  decide

private def initialObstacle (lossAt : Tick) : ContractObligations.InitialFacts := {
  asOf := 20
  contract := ⟨"Leistungsvertrag X", 7, .yes⟩
  obstacle := ⟨some ⟨5, ⟨"Wirksame Leistungsverweigerung", 10, .yes⟩,
    .disproportionateEffort, .yes, .yes⟩, .yes⟩
  debtorKnewAtFormation := .yes
  responsibleForIgnoranceAtFormation := .no
  loss := ⟨some lossAt, .yes, .yes⟩ }

/-- § 311a Abs. 2. Der geltend gemachte Schaden statt der Leistung entsteht frühestens mit Vertragsschluss. -/
theorem initialObstacleDoesNotSupportPriorLoss :
    supports (ContractObligations.initialRules (initialObstacle 2)) "initial-affected-damages" = false ∧
    supports (ContractObligations.initialRules (initialObstacle 11)) "initial-affected-damages" = true := by
  decide

private def reviewSale : PurchaseObligationsAndLegalDefects.Sale :=
  ⟨"Kauf F", "V1", "B2", "Gerät Q", ⟨"Vertragsschluss", 12, .yes⟩, 40, .yes, .no⟩

private def reviewedRight : PurchaseObligationsAndLegalDefects.RightRef := ⟨"Kauf F", "Gerät Q", "Recht I", 25⟩

private def competingRights : PurchaseObligationsAndLegalDefects.LegalDefectCase := {
  sale := reviewSale, reference := 25, referenceLegallyEstablished := .yes,
  thirdPartyRights := ⟨[⟨reviewedRight, "D3", .yes, .yes, .no⟩], .yes⟩,
  registry := ⟨[⟨reviewedRight, .yes, .no⟩], .yes⟩ }

/-- § 435. Dieselbe Ausübbarkeit und derselbe materielle Nichtbestand eines Rechts sind widersprüchliche Belege. -/
theorem contraryReportsAboutTheSameRightRemainUnresolved :
    unresolved (PurchaseObligationsAndLegalDefects.legalDefectRules competingRights)
      "legal-defect-third-party-right" = true ∧
    unresolved (PurchaseObligationsAndLegalDefects.legalDefectRules competingRights)
      "legal-defect-false-registration" = true ∧
    unresolved (PurchaseObligationsAndLegalDefects.legalDefectRules competingRights)
      "no-purchase-legal-defect" = true := by decide

private def commercialRiskExamination : PurchaseProductConformity.Examination := {
  sale := reviewSale, conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2027 12 31),
  assignedToThisContractConclusion := .yes, riskAt := some 24,
  riskTransferEstablished := .yes, pinnedWarrantiesApply := .yes, setting := .businessToBusiness }

private def transitionCriteria : PurchaseProductConformity.Facts := {
  exam := commercialRiskExamination,
  ordinary := ⟨"gewöhnlicher Gebrauch", .ordinaryUse, ⟨"Kauf F", "Gerät Q", 24⟩, .yes, .yes⟩,
  objective := [⟨"Reparierbarkeit", .repairability, ⟨"Kauf F", "Gerät Q", 24⟩, .yes, .no⟩],
  assembly := { reading := ⟨"Kauf F", "Gerät Q", 24⟩, requiredAtReference := .no },
  subjectiveReviewComplete := .yes, objectiveReviewComplete := .yes,
  deliveryReviewComplete := .yes, deviationReviewComplete := .yes }

/-- Art. 229 § 72 EGBGB. Die ausdrückliche Ergänzung zur Reparierbarkeit gilt im Unternehmerkauf erst ab 2028. -/
theorem repairabilityTransitionChangesDefectAtTheBusinessDateBoundary :
    supports transitionCriteria.rules "material-defect-from-criterion" = false ∧
    supports ({ transitionCriteria with exam := { commercialRiskExamination with
      conclusionDay := some (Std.Time.PlainDate.ofYearMonthDayClip 2028 1 1) } } : PurchaseProductConformity.Facts).rules
      "material-defect-from-criterion" = true ∧
    supports ({ transitionCriteria with exam := { commercialRiskExamination with
      setting := .consumerToConsumer } } : PurchaseProductConformity.Facts).rules
      "material-defect-from-criterion" = true := by decide

private def toleratedAccount : ConsumerToleratedOverdraft.Account := {
  loan := ConsumerOverdraft.Examples.ref.loan
  account := ConsumerOverdraft.Examples.ref.account
  feeContract := "Entgeltabrede über geduldete Überziehung"
  opened := .occurred (ConsumerOverdraft.Examples.dated 2026 12 1)
  agreement := .occurred ConsumerOverdraft.Examples.concluded
  asOf := ConsumerOverdraft.Examples.evaluated
  regime := .withoutGrantedOverdraft .yes
  providerRole := .given .yes
  holderRole := .given .yes
  isCurrentAccount := .yes
  knownFeeForAgreedToleranceOfThisOverdraft := .yes
  otherApplicationOfCurrentLaw := .yes }

private def toleratedEnd : ConsumerToleratedOverdraft.TerminationLink :=
  let termination := ConsumerOverdraft.Examples.cancellation
  ⟨toleratedAccount.loan, toleratedAccount.account, termination.id, .occurred termination.effectiveAt, .yes⟩

private def transientNotice := ConsumerOverdraft.Examples.noticeWithNonDurableMedium

private def assessedNotice (n : ConsumerOverdraft.CancellationNotice) : ConsumerOverdraft.TerminationFacts :=
  { ConsumerOverdraft.Examples.plan with notice := .recorded n }

/-- § 505 Abs. 4 und 5. Beim Verweis entfällt § 492 Abs. 5 im konkreten Anwendungsbereich.
    § 504 Abs. 2 Satz 1 verlangt weiterhin die vereinbarte Weise. -/
theorem correspondingOverdraftNoticePreservesTheAgreedWayAndDropsDurability :
    (assessedNotice transientNotice).noticeSatisfied.established false ∧
    (ConsumerToleratedOverdraft.correspondingNoticeSatisfiedRule toleratedAccount toleratedEnd
      (assessedNotice transientNotice)).supported ∧
    (ConsumerToleratedOverdraft.correspondingNoticeSatisfiedRule toleratedAccount toleratedEnd
      (assessedNotice {transientNotice with communicatedInAgreedWay := .no})).guard.established false := by
  decide

#print axioms lateInterferenceCannotTriggerNonEntryFiction
#print axioms unrelatedCancellationLeavesRestartOpen
#print axioms servantRolePreventsOwnPossession
#print axioms consularCureRequiresLaterExpiry
#print axioms landFormCureRequiresMatchingRegistration
#print axioms estateExceptionDistinguishesCompulsoryShareAndLegacy
#print axioms initialObstacleDoesNotSupportPriorLoss
#print axioms contraryReportsAboutTheSameRightRemainUnresolved
#print axioms repairabilityTransitionChangesDefectAtTheBusinessDateBoundary
#print axioms correspondingOverdraftNoticePreservesTheAgreedWayAndDropsDurability

end GermanLegalLean.Verification.PackageCounterexamples
