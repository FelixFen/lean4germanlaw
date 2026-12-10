import GermanLegalLean.Statutes.BGB.ContinuedCommunityOffsets

namespace GermanLegalLean.Verification.IndependentContinuationOffsets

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

theorem the_decedents_covered_portion_reduces_only_the_own_specific_settlement_charge :
    offset.applies.established ∧ offset.uncoveredCents = 5700 ∧ offset.creditHalfCents survivorFund = 11400 ∧
    ({offset with estate.exactCoverageObtainedOrObtainable := ⟨8000,.yes⟩}.applies).established false ∧
    openIssue ({offset with estate.exhaustedLegalScopeOfCoverageIsKnown := .unknown}.applies) ∧
    openIssue ({offset with estate.formerEstate := "Nicht der konkrete erste Nachlass"}.applies) ∧
    hasDispute ({offset with estate.exactCoverageObtainedOrObtainable := ⟨9000,.yes⟩}.applies) := by decide

theorem the_paid_waiver_is_booked_twice_on_purpose_into_different_accounts :
    compensation.applies.established ∧ estateCalculation.statutory.established ∧
    estateCalculation.reconstructedCents = 15000 ∧ estateCalculation.descendantNetHalfCents = 11400 ∧
    ({compensation with payment.actuallyGrantedFromPreciselyThisPool := .no}.applies).established false ∧
    ({compensation with payment.toSettleThisWaiver := .no}.applies).established false ∧
    (agreementForOnePart.bound compensation).established ∧
    (agreementForOnePart.followingMember compensation laterChild .unknown .unknown).established ∧
    ({agreementForOnePart with actuallyNotarized := .no}.bound compensation).established false ∧
    ({agreementForOnePart with closed := .known 492}.bound compensation).established false := by decide

private def replacement := DeceasedChargeKind.replacementOwedToFormerPool earlierDebt.id "Ersatz wegen Entzugs" .yes
private def replacementOffset : DeceasedOffset := {
  offset with
  former.origin := replacement
  estate.charge := replacement.key
}

theorem the_origin_key_keeps_creditors_and_the_separate_replacement_claim_distinct :
    alternateDebt.creditor ≠ earlierDebt.creditor ∧
    openIssue ({offset with former.origin := .individualDebt alternateDebt .yes}.applies) ∧
    openIssue ({offset with former.origin := replacement}.applies) ∧
    replacementOffset.applies.established := by decide

private def unvalued : RestatedSurplus := {estateCalculation with compensation.payment.amount := ⟨0,.unknown⟩}
private def onlyDebit : RestatedSurplus := {estateCalculation with plan := .notarialDeparture agreementForOnePart .yes}
private def includeAgreement : CompensationAgreement := {agreementForOnePart with permittedVariation.effects := [.includeInPool]}
private def onlyInclude : RestatedSurplus := {estateCalculation with plan := .notarialDeparture includeAgreement .yes}
private def subsequentArrangement : SeparatelyQualifiedSettlementAgreement :=
  ⟨"Sachlich zugeordnete spätere Auseinandersetzungsabrede",activeDistribution.subject,payment.payment,⟨[.debitDescendants],.yes⟩,
    "Besondere Auseinandersetzungsabrede nach § 1474 BGB",.yes⟩

theorem a_partial_agreement_overrides_only_what_it_covers_and_an_unknown_value_keeps_the_legal_ground :
    (agreementForOnePart.bound compensation).established ∧
    (onlyDebit.statutoryFor .includeInPool).established ∧
    (onlyDebit.statutoryFor .debitDescendants).established false ∧
    supported onlyDebit.rules "um-abfindung-ergaenzter-gesamtwert-beziffert" ∧
    (onlyInclude.statutoryFor .includeInPool).established false ∧
    (onlyInclude.statutoryFor .debitDescendants).established ∧
    unvalued.compensation.applies.established ∧
    supported unvalued.rules "abfindung-fuer-verzicht-in-gesamtgut-einrechnen" ∧
    supported unvalued.rules "abfindung-auf-die-haelfte-der-abkoemmlinge-anrechnen" ∧
    openIssue unvalued.amountsReady ∧
    openIssue ({estateCalculation with plan := .notarialDeparture {agreementForOnePart with closed := .known 492} .yes}.statutoryFor .debitDescendants) ∧
    ({estateCalculation with plan := .separatelyReviewedSettlement subsequentArrangement}.statutoryFor .includeInPool).established ∧
    ({estateCalculation with plan := .separatelyReviewedSettlement subsequentArrangement}.statutoryFor .debitDescendants).established false := by decide

#print axioms the_decedents_covered_portion_reduces_only_the_own_specific_settlement_charge
#print axioms the_paid_waiver_is_booked_twice_on_purpose_into_different_accounts
#print axioms the_origin_key_keeps_creditors_and_the_separate_replacement_claim_distinct
#print axioms a_partial_agreement_overrides_only_what_it_covers_and_an_unknown_value_keeps_the_legal_ground

end GermanLegalLean.Verification.IndependentContinuationOffsets
