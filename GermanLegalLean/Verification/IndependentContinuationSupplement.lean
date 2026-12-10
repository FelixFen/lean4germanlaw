import GermanLegalLean.Statutes.BGB.ContinuedCommunitySupplement

namespace GermanLegalLean.Verification.IndependentContinuationSupplement

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
open ContinuedCommunitySuccession

private def compatible : ContinuationReview :=
  {localReview with roster.candidates := [common,onlyDecedent,otherCommon]}
private def inForce : ActiveContinuation := {continuing with proceeding.continuation := compatible}
private def departing : ContinuedInterest := ⟨inForce.continuedPool,common.person,"Anteil der Linie Karim",.atFirstDeath,.yes⟩
private def further : ContinuedInterest := ⟨inForce.continuedPool,otherCommon.person,"Anteil der Linie Ursula",.atFirstDeath,.yes⟩
private def activeRoster : InterestRoster := ⟨[further],.yes⟩
private def exit : DescendantExit := ⟨inForce,departing,.known 409,.yes,.no,activeRoster⟩
private def potential : SubstituteDescendant := ⟨remote.person,departing.person,.yes,.yes,.yes⟩
open ContinuedCommunityEnding

private def closedReview : ActiveContinuation := {
  inForce with
  proceeding.continuation.death.assessedAt := 700
  continuedPoolStillExistsAtAssessment := .no
}
private def context : EndContext := ⟨closedReview,spouses.second,.known 490,.yes,.unknown⟩
open ContinuedCommunityJudicial

private def applicationRights : PetitionReview :=
  ⟨closedReview,departing,spouses.second,450,.yes,none,none,none,none⟩
private def risk : ManagementRiskForClaimant :=
  ⟨inForce.continuedPool,spouses.second,departing.person,450,.no,.yes,.yes,.yes⟩
private def maintained : MaintenanceRiskForClaimant :=
  ⟨spouses.second,departing.person,"Konkrete Unterhaltspflicht M3",450,.yes,.yes,.yes⟩
private def carer : CareForSurvivor :=
  ⟨inForce.continuedPool,spouses.second,"Verena Waltz","Bestellung P17",450,.yes,.yes⟩
private def parental : ParentRightsReview :=
  ⟨spouses.second,departing.person,450,.actualForfeiture "Zugeordneter Beschluss J21" .yes⟩
private def procedure : ActualPetition :=
  ⟨"Wirksamer Antrag E54",departing.person,spouses.second,"Familiengericht Q2","6 F 19/26",.known 450,.yes,.yes,.unknown⟩
private def finalDecision : CourtTerminationDecision :=
  ⟨procedure.court,procedure.docket,"Beschluss B9",procedure.applicant,procedure.application,.known 485,.known 490,.yes,.yes,.unknown,.unknown⟩
private def finalReview : JudicialTerminationReview := ⟨context,applicationRights,procedure,finalDecision⟩

open ContinuedCommunitySettlement
open AssignmentDebtorProtection
open ClaimReleaseAndAssignment (PartRef ClaimFrame)

private def division : CompletedDivision := ⟨.known 630,.yes,.unknown⟩
private def phase : SettlementPhase := ⟨.courtOrder finalReview,.completed division⟩
private def measureTime : PhasePoint := ⟨590,.unknown,.unknown⟩
private def survivorRole : SettlementActor := .survivor spouses.second .yes
private def descendantRole : SettlementActor := .descendant departing .yes
open ContinuedCommunityDistribution
open CommunityLiquidationBalances (DebtKey)

private def activeDistribution : Distribution := ⟨phase,measureTime⟩
open ContinuedCommunitySupplement
open AvoidanceGrounds (Moment)
open Std.Internal (Rat mkRat)
open Std.Time

private def assessedDay : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 5 30,0⟩
private def beginning : LegalDate := ⟨.known 490,assessedDay,.yes⟩
private def endShare : PoolShareAtEnd := ⟨departing.person,inForce.continuedPool,490,mkRat 1 4,⟨20000,.yes⟩,.yes⟩
private def situation : SupplementContext := ⟨phase,measureTime,beginning,departing,endShare⟩

private def actualRecipient := "Wendela Ackert"
private def gift : SupplementGift := {
  id := "Überweisung der Mittel S28"
  pool := inForce.continuedPool
  donor := spouses.second
  recipient := .otherPerson actualRecipient
  performance := ⟨.known 450,⟨PlainDate.ofYearMonthDayClip 2026 5 1,0⟩,.yes⟩
  legallyACompletedGiftAttributedToThisPool := .yes
  attributionFraction := 1
  attributableFractionLegallyConfirmed := .yes
  fulfilledMoralDuty := .no
  observedRequiredDecency := .no
  clock := .ordinary .yes
  valuation := .consumable ⟨160000,.yes⟩
}
private def ledger : SupplementLedger := ⟨situation,[gift],.yes,⟨20000,.yes⟩,.yes⟩
private def partialPayer : ProtectedPayer := {
  liabilityRecord := "Ergänzungsverhältnis W42"
  person := spouses.second
  pool := inForce.continuedPool
  beneficiary := departing.person
  asOf := measureTime.atTime
  legallySubjectToContributionBeforeOwnDefence := .yes
  ownCompulsoryProtectionIsLegallyApplicable := .yes
  correspondingOwnMinimumIncludingSupplement := ⟨9000,.yes⟩
  resourcesForThisObligation := ⟨15000,.yes⟩
  bindingToThisMassAndClaim := .yes
}
private def fullPayer := {partialPayer with resourcesForThisObligation := ⟨30000,.yes⟩}
private def donee : DoneeRecoveryFacts := {
  exactGift := gift.id
  recipient := actualRecipient
  access := .noPayerObligationInThatAmount partialPayer.liabilityRecord partialPayer.person ⟨4000,.yes⟩ .yes
  residualAvailableAfterLegallyLiableLaterRecipients := ⟨3000,.yes⟩
  enrichmentAvailableInThisCase := ⟨2300,.yes⟩
  lawfullyEvaluatedForPreciselyThisGiftAndRecipient := .yes
  priorityOfAllLaterRecipientsIsLegallyResolved := .yes
}
private def liableButUnpaid := ledger.secondaryRules partialPayer donee
private def settlementPayment : PaymentInPlaceOfReturn := ⟨gift.id,actualRecipient,departing.person,.known 550,⟨3000,.yes⟩,.unknown,.yes⟩
private def paidByDonee : DoneeRecoveryFacts := {donee with payment := some settlementPayment}
private def hasSupportedRule (rules : List (Branch String)) (key : String) : Bool :=
  rules.any (fun r => r.id == key && r.guard.established)
private def hasRefutedRule (rules : List (Branch String)) (key : String) : Bool :=
  rules.any (fun r => r.id == key && r.guard.established false)
private def laterDissolvedMarriage : GiftMarriage := ⟨"Ehe S8",gift.donor,actualRecipient,.yes⟩
private def oldGift :=
  {gift with performance := ⟨.known 450,⟨PlainDate.ofYearMonthDayClip 2022 5 1,0⟩,.yes⟩}
private def wrongCalendar : LegalDate := ⟨.known 520,⟨PlainDate.ofYearMonthDayClip 2024 5 1,0⟩,.yes⟩
private def precedingMarriageEnd : LegalDate := ⟨.known 440,⟨PlainDate.ofYearMonthDayClip 2021 6 20,0⟩,.yes⟩
private def correctDissolution : LegalDate := ⟨.known 520,⟨PlainDate.ofYearMonthDayClip 2026 6 20,0⟩,.yes⟩

theorem ending_of_the_continued_pool_determines_the_quota_and_amount_independently_of_original_death :
    situation.compulsoryValue.established ∧ situation.halfValue = 10000 ∧
    (ledger.calculate.map (·.supplementStillDemandable)) = some 10000 ∧
    ({situation with ending.act := .known 369}.opening).established false ∧
    ({situation with share.atEnd := 369}.quota).established false ∧
    openIssue ({situation with share.valueWithoutAdditions.provedExact := .unknown}.compulsoryValue) :=
  by decide

theorem the_donors_exact_marriage_and_both_proved_times_determine_the_valuation_start :
    (oldGift.weight situation) = some (mkRat 6 10) ∧
    ({oldGift with clock := .marriageDissolved laterDissolvedMarriage correctDissolution .yes}.weight situation) = some 1 ∧
    hasDispute ({oldGift with clock := .marriageDissolved laterDissolvedMarriage wrongCalendar .yes}.clockChecked situation) ∧
    hasDispute ({oldGift with clock := .marriageDissolved laterDissolvedMarriage precedingMarriageEnd .yes}.clockChecked situation) ∧
    openIssue ({oldGift with clock := .marriageDissolved {laterDissolvedMarriage with recipient := "Fremde Eheperson"} correctDissolution .yes}.clockChecked situation) :=
  by decide

theorem the_same_shortfall_cannot_be_assigned_to_both_the_payer_and_donee :
    ledger.recoverableFromPayer partialPayer = some 6000 ∧
    ledger.recoverableFromPayer fullPayer = some 10000 ∧
    ledger.doneeRecoverable partialPayer donee = some 2300 ∧
    ledger.doneeRecoverable fullPayer donee = none ∧
    hasDispute (donee.access.secondaryPriority ledger fullPayer) ∧
    openIssue ((DoneeRecoveryAccess.noPayerObligationInThatAmount "Fremde Primärakte" partialPayer.person ⟨4000,.yes⟩ .yes).secondaryPriority ledger partialPayer) :=
  by decide

theorem paying_to_avert_the_positive_claim_is_a_power_before_actual_settlement :
    hasSupportedRule liableButUnpaid "urspruengliche-herausgabe-fuer-rechtlich-ungedeckten-anteil" ∧
    hasSupportedRule liableButUnpaid "beschenkter-darf-herausgabe-durch-zahlung-abwenden" ∧
    openIssue (ledger.paymentAvertedReturn partialPayer donee) ∧
    (ledger.paymentAvertedReturn partialPayer paidByDonee).established ∧
    (ledger.paymentAvertedReturn partialPayer {paidByDonee with payment := some {settlementPayment with amount := ⟨2300,.yes⟩}}).established false ∧
    (ledger.paymentAvertedReturn partialPayer {paidByDonee with payment := some {settlementPayment with receiver := "Andere Person"}}).established false ∧
    (ledger.paymentAvertedReturn partialPayer {paidByDonee with payment := some {settlementPayment with paymentAct := .known 480}}).established false :=
  by decide

theorem a_fully_effective_payment_removes_only_the_current_return_obligation :
    let findings := ledger.secondaryRules partialPayer paidByDonee
    findings.any (fun r => r.id == "beschenkter-kann-durch-zahlung-herausgabe-abwenden" && r.eventAt == some 550 && r.guard.established) ∧
    hasSupportedRule findings "urspruengliche-herausgabe-fuer-rechtlich-ungedeckten-anteil" ∧
    hasRefutedRule findings "herausgabe-nach-spaeterer-zahlungspruefung-noch-geschuldet" ∧
    openIssue (ledger.currentReturnObligation partialPayer donee) ∧
    (ledger.currentReturnObligation partialPayer {donee with independentlyStillOwesThisReturnAtReview := .yes}).established :=
  by decide

#print axioms ending_of_the_continued_pool_determines_the_quota_and_amount_independently_of_original_death
#print axioms the_donors_exact_marriage_and_both_proved_times_determine_the_valuation_start
#print axioms the_same_shortfall_cannot_be_assigned_to_both_the_payer_and_donee
#print axioms paying_to_avert_the_positive_claim_is_a_power_before_actual_settlement
#print axioms a_fully_effective_payment_removes_only_the_current_return_obligation

end GermanLegalLean.Verification.IndependentContinuationSupplement
