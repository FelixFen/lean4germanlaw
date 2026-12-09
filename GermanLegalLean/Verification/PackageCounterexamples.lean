import GermanLegalLean.Statutes.BGB.LoanRecallAndLimitation
import GermanLegalLean.Statutes.BGB.AdultCareUnilateralApproval
import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements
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


namespace GermanLegalLean.Verification.PackageCounterexamples.IndependentRecall
open GermanLegalLean GermanLegalLean.BGB
open LoanForUse (LoanRef Review TransferRef ThirdUse PermissionReview Use)
open LoanRecallAndLimitation
open AvoidanceGrounds (Moment)
open Std.Time

private def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 m d,0⟩
private def loan : LoanRef := ⟨"Vertrag C41","Aiko Becker","Jin Diaz","Nähmaschine Q11"⟩
private def r : Review := ⟨loan,day 10 3,.occurred (day 3 19),.thing,.yes,.yes,.yes⟩
private def loaned : ReturnSubject := ⟨loan,.occurred (day 3 20),.yes,.yes⟩
private def purpose : PurposeUse := ⟨loan,"Fertigstellung Kostüm K41",.occurred (day 3 24),.yes,.occurred (day 3 25),.yes⟩
private def recall : ReturnCase := ⟨r,loaned,.purpose purpose.purpose .yes .yes,some purpose⟩
private def endOfLoan : Ending := ⟨loan,.occurred (day 5 9),.yes⟩
private def key : TransferRef := ⟨loan,"Tägliche Übergabe während Aufführung", "Mona Becker"⟩
private def actual : ThirdUse := ⟨key,loan.borrower,.occurred (day 3 22),.yes,.yes⟩
private def permission : PermissionReview := ⟨key,.yes,day 3 22⟩
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

-- § 604. The original debtor and a known third possessor have distinct triggering conditions.
theorem return_against_borrower_and_possessor_use_distinct_facts :
  recall.afterPurposeUse.established = true ∧
  (recall.mayRecallFromThird endOfLoan actual .yes).established = true ∧
  openBy (recall.mayRecallFromThird {endOfLoan with ended := .unknown} actual .yes) ∧
  (recall.mayRecallFromThird {endOfLoan with endedLegallyForThisLoan := .no} actual .yes).established false = true ∧
  (recall.mayRecallFromThird endOfLoan actual .no).established false = true ∧
  (recall.returnLimitationStart endOfLoan .yes).established = true := by decide

private def termination : TerminationReview := ⟨r,.yes⟩
private def need : LenderNeed := ⟨loan,.yes,"Überraschender Verlust des Ersatzwerkzeugs",.occurred (day 4 5),.yes,.yes⟩
private def danger : Danger := ⟨loan,loan.borrower,.occurred (day 4 6),.yes,.yes,.yes,.yes⟩
private def death : BorrowerDeath := ⟨loan,loan.borrower,.occurred (day 4 7)⟩

-- § 605. Need, wrong use, and death operate separately. Permitted third-party use is compatible with later recall.
theorem termination_requires_its_own_cause_or_unpermitted_use :
  (need.permitsTermination termination).established = true ∧
  (({need with legallyUnforeseen := .no} : LenderNeed).permitsTermination termination).established false = true ∧
  (unauthorizedTransfer actual permission termination).established false = true ∧
  (unauthorizedTransfer actual {permission with authorizesThisTransferAtItsTime := .no} termination).established = true ∧
  (danger.permitsTermination termination).established = true ∧
  (({danger with dangerCausedByThisNeglect := .no} : Danger).permitsTermination termination).established false = true ∧
  (death.permitsTermination termination).established = true ∧
  openBy (({death with deceased := key.thirdParty} : BorrowerDeath).permitsTermination termination) := by decide

private def recovery : Recovery := ⟨loan,"Erster tatsächlicher Rückerhalt",.occurred (day 4 1),.yes,.yes,.yes⟩
private def endClock : EndClock := ⟨endOfLoan,"Rechtliches Enddatum",(day 5 9).day,.event,.yes⟩
private def damages : LimitedClaim := ⟨loan,"Ersatzanspruch A1",loan.lender,.lenderDamages,.yes⟩
private def expenses : LimitedClaim := ⟨loan,"Ersatzanspruch A2",loan.borrower,.borrowerExpenses,.yes⟩
private def facts (c : LimitedClaim) (anchor : String) : LimitationReview :=
  ⟨loan,c.id,anchor,.noWorkingDayShift .yes,.ordinary .yes⟩
private def lcDamage : LimitationCase := ⟨r,damages,facts damages recovery.id,some recovery,some endClock,none⟩
private def lcCosts : LimitationCase := ⟨r,expenses,facts expenses endClock.id,some recovery,some endClock,none⟩
private def returnedAlreadyBarred : ReturnClaimLimitation := ⟨loan,damages.id,"Rückgabeanspruch X17",r.asOf,.yes⟩
private def accelerated : LimitationCase := {lcDamage with recovery := none,concurrentReturnLimitation := some returnedAlreadyBarred}

-- §§ 606 and 548 distinguish the two time anchors and a separate return-claim bar.
theorem physical_recovery_and_legal_end_have_different_limitation_clocks :
  lcDamage.bySixMonths.established = true ∧ lcCosts.bySixMonths.established false = true ∧
  openBy ({lcDamage with recovery := none} : LimitationCase).bySixMonths ∧
  openBy ({lcCosts with ending := none} : LimitationCase).bySixMonths ∧
  openBy accelerated.bySixMonths ∧ accelerated.byReturnClaim.established = true ∧ accelerated.barred.established = true ∧
  ({lcCosts with concurrentReturnLimitation := some {returnedAlreadyBarred with relatedDamageClaim := expenses.id}} : LimitationCase).byReturnClaim.established false = true := by decide

private def impossiblyEarly : ReturnCase := {recall with use := some {purpose with completed := .occurred (day 3 2)}}
private def equallyEarly : ReturnCase := {recall with use := some {purpose with
  completed := .absent, adequateOpportunityReached := .occurred (day 3 2)}}
theorem purpose_events_need_delivery_before_their_occurrence :
  impossiblyEarly.afterPurposeUse.established false = true ∧
  equallyEarly.recallBeforeCompletedUse.established false = true ∧
  openBy ({recall with use := some {purpose with completed := loaned.transferred}} : ReturnCase).afterPurposeUse ∧
  ({recall with use := some {purpose with completed := .absent}} : ReturnCase).recallBeforeCompletedUse.established = true ∧
  ({recall with object := {loaned with transferred := .occurred (day 3 2)}} : ReturnCase).afterPurposeUse.established false = true := by decide

#print axioms return_against_borrower_and_possessor_use_distinct_facts
#print axioms termination_requires_its_own_cause_or_unpermitted_use
#print axioms physical_recovery_and_legal_end_have_different_limitation_clocks
#print axioms purpose_events_need_delivery_before_their_occurrence
end GermanLegalLean.Verification.PackageCounterexamples.IndependentRecall


namespace GermanLegalLean.Verification.PackageCounterexamples.IndependentAdultCareTransactions
open GermanLegalLean GermanLegalLean.BGB
open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open AdultCareAssetNotices (ActionOccurrence)
open AdultCareOtherTransactions AdultCareApprovalProcedure AdultCareUnilateralApproval
open KinshipAndParentage (Event)
open Obligations (Datum)

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

private def lord := "Betreuungsgericht Unterau"
private def keeper := "Leyla F"
private def managed := "Theo M"
private def seller := "Warenhaus O"
private def publicOffice := "Nachlassgericht Süd"
private def context : CaseRef := ⟨"BT 17-28", managed, 57⟩
private def area : Area := .ordinary "Vermögens- und Erbangelegenheiten"
private def happens (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨context.docket, managed, id, actor, recipient, subject, Event.known t, .yes⟩
private def matter (subject : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context, court := lord, holder := keeper, reference := "B17",
    issued := happens "BA17" lord "Akte" "B17" 18, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (happens "BN17" lord keeper "B17" 22) }
  let office : AdultCareAppointment.Scope.Facts := {
    order, assignments := [⟨area,.yes,.no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{context with asOf := 18},lord,order.reference,order.issued.eventId,some 38,.yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office,area,subject,"",.yes⟩
private def isOpen (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (isOpen g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

private def settlementCase : OtherDealReview :=
  ⟨matter "Vergleich V21",⟨"Vergleich V21",.planned .yes,.yes⟩,[],[],.yes,.yes⟩
private def draft (cents : Nat) (kind : DisputeResolutionKind := .settlement) (exact : Evidence := .yes) : DisputeResolution :=
  ⟨kind,"Schadensforderung D15",exact,.yes,.found cents,.noneEstablished .yes⟩
private def qualifies (s : DisputeResolution) : Guard :=
  {settlementCase with aspects := [.settleOrArbitrate s]}.approvalRequired
private def independentProposal : CourtProposal :=
  ⟨OtherDealRef.of settlementCase.matter settlementCase.transaction,"Gerichtsvorschlag H04",.written,.yes,.yes⟩

theorem disputeSubjectAndFormDetermineSeparateExceptions :
    (qualifies (draft 600000)).established false = true ∧
    (qualifies (draft 600000 .arbitrationAgreement)).established false = true ∧
    (qualifies (draft 600001)).established = true ∧
    isOpen (qualifies (draft 600001 .settlement .unknown)) ∧
    (qualifies {draft 750200 with proposal := .found independentProposal}).established false = true ∧
    (qualifies {draft 750200 .arbitrationAgreement with proposal := .found independentProposal}).established = true ∧
    isOpen (qualifies {draft 750200 with proposal := .found {independentProposal with
      reference := {independentProposal.reference with transaction := "Vergleich X92"}}}) := by decide

private def operation (id : String) (form : TransactionForm) (receiver : String) (reviewed : Tick := 140) : ProcedureDeal :=
  let m := matter id
  let action : ActionOccurrence := ⟨happens ("Handlung " ++ id) keeper receiver m.question 57,id⟩
  ⟨m,⟨id,.performed action,.yes⟩,action.event.eventId,receiver,form,reviewed⟩
private def keeperRole (d : ProcedureDeal) (t : Tick) : CaretakerAtEvent := ⟨d.reference,keeper,some t,.yes⟩
private def order (d : ProcedureDeal) (orientation : DecisionDirection)
    (issued declared effective : Tick) (recipient : String := keeper) : CourtDecision := {
  reference := d.reference, order := "Genehmigungsbeschluss BT-82", direction := orientation,
  issued := happens "ER82" lord "Akte" "Genehmigungsbeschluss BT-82" issued,
  declared := happens "BE82" lord recipient "Genehmigungsbeschluss BT-82" declared,
  becameFinal := happens "RK82" lord "Akte" "Genehmigungsbeschluss BT-82" effective,
  effectiveRefusal := happens "WV82" lord "Akte" "Genehmigungsbeschluss BT-82" effective,
  addressee := keeperRole d declared, directionCertified := .yes }
private def contract (atReview : Tick := 140) := operation "Kauf Druckersatz K61" .contract seller atReview
private def paper (o : CourtDecision) (t : Tick) (recipient : String := seller) : DecisionDelivery :=
  ⟨(contract 140).reference,o.order,o.direction,happens "ME82" keeper recipient (contract 140).transaction.id t,
    keeperRole (contract 140) t⟩
private def beforeCommunication : ContractHistory :=
  ⟨⟨contract 140,.assessed (contract 140).reference .assetDisposition .yes,.absentAfterReview,.unknown⟩,
    .absentAfterReview,.absentAfterReview,.absentAfterReview,.absentAfterReview,.absentAfterReview,.no,.yes⟩
private def withDecision (o : CourtDecision) (sent : CaseFile DecisionDelivery) : ContractHistory :=
  {beforeCommunication with court := .documented o .yes, delivery := sent}
private def grant := order (contract 140) .approves 72 75 84
private def denial := order (contract 140) .refuses 72 75 84

 theorem courtAddresseeAndSubsequentDeliveryDetermineContractConsequences :
    (withDecision grant .absentAfterReview).stillAwaitsApproval.established = true ∧
    (withDecision grant (.documented (paper grant 88) .yes)).laterApproval.established = true ∧
    (withDecision grant (.documented (paper grant 83) .yes)).laterApproval.established false = true ∧
    (withDecision grant (.documented (paper grant 88 "Fremde Empfängerin") .yes)).laterApproval.established false = true ∧
    isOpen (withDecision (order (contract 140) .approves 72 75 84 seller)
      (.documented (paper grant 88) .yes)).laterApproval ∧
    (withDecision denial .absentAfterReview).refusedByNotice.established false = true ∧
    (withDecision denial (.documented (paper denial 83) .yes)).refusedByNotice.established false = true ∧
    (withDecision denial (.documented (paper denial 88) .yes)).refusedByNotice.established = true := by decide

private def request : ApprovalDemand :=
  ⟨(contract 140).reference,happens "AN83" seller keeper (contract 140).transaction.id 61,keeperRole (contract 140) 61,.yes,some 100,.yes⟩
private def withDemand (f : ContractHistory) : ContractHistory := {f with demand := .documented request .yes}

theorem stipulatedCutoffDistinguishesDeliveryTimeAndOpenInquiry :
    (withDemand (withDecision grant (.documented (paper grant 99) .yes))).laterApproval.established = true ∧
    (withDemand (withDecision grant (.documented (paper grant 100) .yes))).refusalBySilence.established = true ∧
    (withDemand beforeCommunication).refusalBySilence.established = true ∧
    isOpen (withDemand {beforeCommunication with delivery := .unknown}).refusalBySilence := by decide

private def terminated : EndOfGuardianship :=
  ⟨(contract 140).reference,happens "EN84" lord "Akte" (contract 140).transaction.id 94,lord,.yes⟩
private def ownApproval (t : Tick) : PersonalApproval :=
  ⟨(contract 140).reference,happens "EG84" managed seller (contract 140).transaction.id t,.yes⟩
private def withTermination (own : CaseFile PersonalApproval) : ContractHistory :=
  {beforeCommunication with ended := .documented terminated .yes,personal := own}

theorem endAndPersonalApprovalAreDistinctEvents :
    (withTermination .absentAfterReview).residentMayApprove.established = true ∧
    (withTermination .absentAfterReview).laterApproval.established false = true ∧
    (withTermination (.documented (ownApproval 96) .yes)).laterApproval.established = true ∧
    (withTermination (.documented (ownApproval 91) .yes)).laterApproval.established false = true ∧
    isOpen (withTermination (.documented {ownApproval 96 with
      reference := {(contract 140).reference with transaction := "Mietvertrag M4"}} .yes)).laterApproval := by decide

private def publicAct (reviewed : Tick := 140) := operation "Erbausschlagung E8" .beforeCourt publicOffice reviewed
private def authorityCase (o : CourtDecision) (latest : Tick) (notified : CaseFile CourtNoticeToAuthority) : UnilateralHistory :=
  ⟨⟨publicAct latest,.assessed (publicAct latest).reference .inheritance .yes,.documented o .yes,.unknown⟩,
    .absentAfterReview,.absentAfterReview,.absentAfterReview,.absentAfterReview,notified⟩
private def publicGrant := order (publicAct 140) .approves 67 72 91
private def publicDenial := order (publicAct 140) .refuses 67 72 91
private def publicNotice (o : CourtDecision) (t : Tick) (recipient : String := publicOffice) : CourtNoticeToAuthority :=
  ⟨(publicAct 140).reference,o.order,o.direction,happens "ST9" lord recipient o.order t⟩

theorem publicUnilateralActTakesEffectAtFinalityIndependentlyOfNotice :
    (authorityCase publicGrant 89 .absentAfterReview).authorityRoute.established = true ∧
    (authorityCase publicGrant 89 .absentAfterReview).effectOnFinalGrant.established false = true ∧
    (authorityCase publicGrant 91 .absentAfterReview).effectOnFinalGrant.established = true ∧
    (authorityCase publicGrant 91 .absentAfterReview).noticeOwed.established = true ∧
    (authorityCase publicGrant 91 .absentAfterReview).noticeDelivered.established false = true ∧
    (authorityCase publicGrant 140 (.documented (publicNotice publicGrant 90) .yes)).noticeDelivered.established false = true ∧
    (authorityCase publicGrant 140 (.documented (publicNotice publicGrant 99 "Fremdes Registergericht") .yes)).noticeDelivered.established false = true ∧
    (authorityCase publicDenial 140 (.documented (publicNotice publicDenial 99) .yes)).noticeDelivered.established = true ∧
    (authorityCase publicDenial 140 (.documented (publicNotice publicDenial 99) .yes)).effectOnFinalGrant.established false = true := by decide

private def unassessedDirection := {order (contract 140) .refuses 40 42 49 with directionCertified := .unknown}

theorem unassessedDirectionLeavesPriorApprovalOpenUnlessFutureIssuanceIsKnown :
    isOpen (unassessedDirection.statement (contract 140)) ∧
    isOpen (withDecision unassessedDirection .absentAfterReview).toProcedureHistory.priorApproval ∧
    isOpen (withDecision unassessedDirection .absentAfterReview).needsLaterApproval ∧
    (withDecision {denial with directionCertified := .unknown} .absentAfterReview).needsLaterApproval.established = true ∧
    isOpen (withDecision {denial with directionCertified := .unknown} (.documented (paper denial 88) .yes)).refusedByNotice := by decide

theorem uncertifiedDecisionDirectionRemainsOpenAtPublicFinalityAndNotice :
    isOpen (authorityCase {publicDenial with directionCertified := .unknown} 140
      (.documented (publicNotice publicDenial 99) .yes)).noticeOwed ∧
    isOpen (authorityCase {publicGrant with directionCertified := .disputed} 140
      (.documented (publicNotice publicGrant 99) .yes)).effectOnFinalGrant := by decide

#print axioms disputeSubjectAndFormDetermineSeparateExceptions
#print axioms courtAddresseeAndSubsequentDeliveryDetermineContractConsequences
#print axioms stipulatedCutoffDistinguishesDeliveryTimeAndOpenInquiry
#print axioms endAndPersonalApprovalAreDistinctEvents
#print axioms publicUnilateralActTakesEffectAtFinalityIndependentlyOfNotice
#print axioms unassessedDirectionLeavesPriorApprovalOpenUnlessFutureIssuanceIsKnown
#print axioms uncertifiedDecisionDirectionRemainsOpenAtPublicFinalityAndNotice

end GermanLegalLean.Verification.PackageCounterexamples.IndependentAdultCareTransactions


open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.BGB.ResidentialRentAgreements
open GermanLegalLean.BGB.LeaseObligationsAndRentReduction (LeaseContext LeaseRef LeaseKind)
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open Std.Time

namespace GermanLegalLean.Verification.PackageCounterexamples.IndependentRentAgreements

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d, 0⟩

private def tick (m : Moment) : Tick := m.tick?.getD 0
private def asOf := day 2027 6 1
private def key : LeaseRef := ⟨"Vertrag T13", "Räume E10", "Vera", "Träger T"⟩
private def context (formed : Moment) (kind : LeaseKind) : LeaseContext :=
  ⟨key, ⟨"Abschluss T13", tick formed, .yes⟩,
   ⟨tick formed, none, tick asOf, .yes⟩, tick asOf, kind, .yes, .yes, .yes⟩
private def review (lease : LeaseContext) (special : InstitutionalExtension) : Scope :=
  ⟨⟨lease, tick asOf, ⟨none,.yes⟩, ⟨none,.yes⟩, ⟨none,.yes⟩, ⟨none,.yes⟩⟩, asOf, special⟩
private def oldContract := day 2018 12 31
private def newContract := day 2019 1 1
private def extension (arose : Obligations.Datum Deadlines.Date) : InstitutionalExtension :=
  .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.yes,arose⟩
private def ordinary := review (context newContract .residential) .expresslyExcluded
private def newRooms := review (context newContract .nonResidentialRooms) (extension (.found newContract.day))
private def oldRooms := review (context oldContract .nonResidentialRooms) (extension (.found oldContract.day))
private def agreement : RentAgreement := ⟨key, "Abrede 84", key.landlord, key.tenant, "Nettokaltmiete", .occurred (day 2027 4 1), .yes⟩
private def increase : AgreedIncrease := ⟨agreement, .found 84000, .found 86000, .yes⟩
private def demand : UnilateralDemand := ⟨key, "Schreiben U7", key.landlord, key.tenant,
  .occurred (day 2027 4 6), .yes, .comparativeRent558, .yes, .no, .no⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem lawful_agreement_and_statutory_demand_require_bound_parties_and_separate_exclusions :
  (increase.permitted ordinary).established = true ∧
  ({increase with agreement := {agreement with tenant := "Anderer Mieter"}}.permitted ordinary).established false = true ∧
  ({increase with agreement := {agreement with concluded := .occurred (day 2018 11 1)}}.permitted ordinary).established false = true ∧
  (demand.permitted ordinary).established = true ∧
  (openBy ({demand with requirementsOfThisRouteMet := .unknown}.permitted ordinary)) = true ∧
  ({demand with excludedByAgreement := .unknown, excludedByCircumstances := .yes}.permitted ordinary).established false = true := by decide

theorem new_institutional_head_lease_with_housing_purpose :
  (increase.permitted newRooms).established = true ∧
  (increase.permitted {newRooms with institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.no,.found newContract.day⟩}).established false = true ∧
  (openBy (increase.permitted {newRooms with institutional := .documented ⟨key,key.tenant,.recognisedWelfareProvider .yes,.unknown,.found newContract.day⟩})) = true := by decide

-- Art. 229 § 49 Abs. 3 EGBGB refers to origin of the lease. A document can be earlier.
theorem the_institutional_threshold_uses_the_legal_origin_and_uses_only_its_statutory_links :
  (increase.permitted oldRooms).established false = true ∧
  (increase.permitted {oldRooms with institutional := extension (.found newContract.day)}).established = true ∧
  openBy (increase.permitted {oldRooms with institutional := extension .unknown}) = true ∧
  ({demand with statutoryRoute := .operatingCosts560}.permitted newRooms).established false = true ∧
  ({demand with statutoryRoute := .operatingCosts560}.permitted ordinary).established = true := by decide

#print axioms lawful_agreement_and_statutory_demand_require_bound_parties_and_separate_exclusions
#print axioms new_institutional_head_lease_with_housing_purpose
#print axioms the_institutional_threshold_uses_the_legal_origin_and_uses_only_its_statutory_links

end GermanLegalLean.Verification.PackageCounterexamples.IndependentRentAgreements
