import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares

namespace GermanLegalLean.Verification.IndependentContinuationShares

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

private def thirdDescendant : Descendant := ⟨"Hannah Krause",.yes,.yes,.yes⟩
private def compatible : ContinuationReview :=
  {localReview with roster.candidates := [common,onlyDecedent,otherCommon,thirdDescendant]}
private def inForce : ActiveContinuation := {continuing with proceeding.continuation := compatible}
private def departing : ContinuedInterest := ⟨inForce.continuedPool,common.person,"Anteil der Linie Karim",.atFirstDeath,.yes⟩
private def further : ContinuedInterest := ⟨inForce.continuedPool,otherCommon.person,"Anteil der Linie Ursula",.atFirstDeath,.yes⟩
private def third : ContinuedInterest := ⟨inForce.continuedPool,thirdDescendant.person,"Anteil der Linie Hannah",.atFirstDeath,.yes⟩
private def activeRoster : InterestRoster := ⟨[further,third],.yes⟩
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
private def phase : SettlementPhase := ⟨.establishedElsewhere context "Aktenkundiges Ende dieser Masse" .yes,.completed division⟩
private def measureTime : PhasePoint := ⟨590,.unknown,.unknown⟩
private def survivorRole : SettlementActor := .survivor spouses.second .yes
private def descendantRole : SettlementActor := .descendant departing .yes
open ContinuedCommunityDistribution
open CommunityLiquidationBalances (DebtKey)

private def activeDistribution : Distribution := ⟨phase,measureTime⟩
open ContinuedCommunityOffsets

private def earlierDebt : DebtKey := ⟨"Schuldposition K24",spouses.first,"Lascha Becker"⟩
private def alternateDebt : DebtKey := {earlierDebt with creditor := "Vera Wald"}
private def liability : FormerChargedAmount := ⟨.individualDebt earlierDebt .yes,spouses.first,contract.id,
  .known 180,.unknown,⟨8000,.yes⟩,.yes⟩
private def recovery : EstateCoverage := ⟨lost.estateId,spouses.second,"Rechtlich geeignete Erbin K17",.debt earlierDebt,
  590,.yes,⟨2300,.yes⟩,.yes⟩
private def offset : DeceasedOffset := ⟨activeDistribution,liability,recovery⟩
private def survivorFund : Surplus := ⟨⟨activeDistribution,[],.yes,⟨13200,.yes⟩⟩,
  ⟨13200,.yes⟩,.noneOwed .yes,.noneOwed .yes⟩
private def declaration : WaiverDeclaration :=
  ⟨departing.person,departing.share,lost.estateId,"Nachlassgericht M52","Öffentlich beglaubigter Verzicht C15",.known 409,.yes,.yes,.yes⟩
private def waived : WaiverReview := ⟨exit,.declaration declaration,.own .yes,none⟩
private def payment : WaiverPayment := ⟨⟨1800,.yes⟩,"Ausgekehrte Abfindung H14",.known 418,departing.person,
  activeDistribution.subject,.yes,.yes,.unknown⟩
private def compensation : WaiverCompensation := ⟨activeDistribution,waived,payment⟩
private def estateCalculation : RestatedSurplus := ⟨compensation,survivorFund,.noDeparture .yes,.yes⟩
private def instrument := "Notarielle Urkunde N42 regelt nur die Anrechnung auf die Hälfte"
private def agreementForOnePart : CompensationAgreement := ⟨instrument,activeDistribution.subject,payment.payment,.known 430,
  activeRoster,[⟨further.person,instrument,427,"Eigenständige notarielle Erklärung B41",.yes⟩],.yes,.yes,.yes,⟨[.debitDescendants],.yes⟩,.unknown,.unknown⟩
private def laterChild : ContinuedInterest := ⟨inForce.continuedPool,"Liana Faber",further.share,
  .earlierReplacement further.share (.known 462) .yes,.yes⟩
private def supported (bs : List (Branch String)) (id : String) : Bool := bs.any (fun b => b.id == id && b.supported)

open ContinuedCommunityShares
open Std.Internal (Rat mkRat)

private def actualEndRecord : IntestateSuccession.Facts := {
  hypothetically with
  context := ⟨"Gesetzliche Erbfolge zur tatsächlichen Beendigung der Fortsetzung", "Hypothetischer später Nachlass",
    spouses.first,lost.estateId ++ " Variante",490,700,.yes,.yes,.yes⟩
  family := {
    hypothetically.family with
    people := [namedLiving spouses.second,namedLiving further.person,namedLiving third.person]
    descendants := ⟨[.line further.person .yes .yes [],.line third.person .yes .yes []],.yes⟩
  }
}
private def atEnd : HypotheticalInheritance := ⟨lost.estateId,actualEndRecord,.yes⟩
private def positions : RelativeAllocation := ⟨.fromWaiverCalculation estateCalculation .yes,activeRoster,atEnd⟩
private def allocation : WaiverBenefitAccount := ⟨compensation,positions,
  [⟨further.person,further.person,mkRat 2 3,.unknown,.yes⟩,
   ⟨third.person,third.person,mkRat 1 3,.unknown,.yes⟩],.yes,.yes⟩
private def equalsAmount (amount : Option Rat) (expected : Rat) : Bool := amount.any (· == expected)

theorem the_hypothetical_defining_death_date_is_the_later_actual_end :
    positions.eligibility.established ∧
    (positions.quota further.person).any (fun q => q.fractionOfDescendantHalf == mkRat 1 2) ∧
    (positions.quota third.person).any (fun q => q.fractionOfDescendantHalf == mkRat 1 2) ∧
    ({positions with hypothetical.facts.context.fallAt := 369}.eligibility).established false := by decide

theorem the_combined_calculation_accounts_for_unequal_waiver_benefits_exactly_once :
    estateCalculation.statutory.established ∧
    estateCalculation.reconstructedCents = 15000 ∧ estateCalculation.descendantNetHalfCents = 11400 ∧
    equalsAmount (positions.baseEntitlement further.person) (mkRat 3750 1) ∧
    equalsAmount (positions.baseEntitlement third.person) (mkRat 3750 1) ∧
    allocation.scope.established ∧
    equalsAmount (allocation.debitOf further.person) (mkRat 1200 1) ∧
    equalsAmount (allocation.debitOf third.person) (mkRat 600 1) ∧
    equalsAmount ((allocation.payoutOf further.person).map (·.cashStillAllocated)) (mkRat 2550 1) ∧
    equalsAmount ((allocation.payoutOf third.person).map (·.cashStillAllocated)) (mkRat 3150 1) ∧
    ({allocation with noFurtherInternalOffsetsAffectCombinedPayout := .unknown}.combinedPayouts).isNone := by decide

private def ordinaryPositions : RelativeAllocation :=
  {positions with half := .separatelyReconciled activeDistribution ⟨13200,.yes⟩ .yes}
private def advance : AdvanceEntry := ⟨"Ein klar abgegrenztes Vorausempfangsteil I20", "Konkrete Ausstattung B31",
  lost.estateId,further.person,further.person,.known 185,185,.endowment,.byOriginalDeceased spouses.first .unknown,
  .yes,⟨3600,.yes⟩,⟨1400,.yes⟩,.yes⟩
private def advancedLedger : AdvanceLedger := ⟨ordinaryPositions,[advance],.yes,.yes⟩
private def overpaid : AdvanceEntry := {advance with originalValue := ⟨15000,.yes⟩,previouslyEqualizedInThatFirstEstate := ⟨0,.yes⟩}
private def excessiveLedger : AdvanceLedger := {advancedLedger with entries := [overpaid]}

theorem previously_equalized_advances_and_the_overpayment_exception_redistribute_the_actual_half :
    (advance.checked ordinaryPositions).established ∧ advance.remainingCents = 2200 ∧
    equalsAmount ((advancedLedger.single further.person).map (·.payoutCents)) (mkRat 2200 1) ∧
    equalsAmount ((advancedLedger.single third.person).map (·.payoutCents)) (mkRat 4400 1) ∧
    hasDispute (({advance with previouslyEqualizedInThatFirstEstate := ⟨5000,.yes⟩}).checked ordinaryPositions) ∧
    ({advancedLedger with entries := [advance,advance]}.allocations).isNone ∧
    (excessiveLedger.single further.person).isNone ∧
    (excessiveLedger.allocations.any (fun result => result.eliminated.any (·.person == further.person))) ∧
    equalsAmount ((excessiveLedger.single third.person).map (·.payoutCents)) (mkRat 6600 1) := by decide

#print axioms the_hypothetical_defining_death_date_is_the_later_actual_end
#print axioms the_combined_calculation_accounts_for_unequal_waiver_benefits_exactly_once

#print axioms previously_equalized_advances_and_the_overpayment_exception_redistribute_the_actual_half

end GermanLegalLean.Verification.IndependentContinuationShares
