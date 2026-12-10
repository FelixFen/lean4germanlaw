import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares
import GermanLegalLean.Statutes.BGB.ContinuedCommunityOffsetsCases

namespace GermanLegalLean.BGB.ContinuedCommunitySharesCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunityOffsets ContinuedCommunityShares
open ContinuedCommunitySettlementCases (child oldPool interest retained)
open ContinuedCommunityDistributionCases (pendingDistribution exact)
open ContinuedCommunityOffsetsCases (compensated remainingChild newChild statutory)
open Std.Internal (Rat mkRat)

private def first := oldPool.review.death
def a := "Gemeinsame Enkelin A2"
def b := "Gemeinsamer Enkel B3"
private def stem := "Früherer Stammvertreter D7"
private def nonparticipant := "Weiteres Kind ohne Anteil N8"
def interestA : ContinuedInterest :=
  ⟨oldPool.continuedPool,a,"Anteil A2",.earlierReplacement "Anteil A2" (.known 450) .yes,.yes⟩
def interestB : ContinuedInterest :=
  ⟨oldPool.continuedPool,b,"Anteil B3",.earlierReplacement "Anteil B3" (.known 450) .yes,.yes⟩
private def legalRoster : InterestRoster := ⟨[interest,interestA,interestB],.yes⟩

private def person (id : String) (state : IntestateSuccession.LifeStatus := .living) : IntestateSuccession.Person :=
  ⟨id,{atFall := state}⟩

private def leaf (id : String) : IntestateSuccession.Tree := .line id .yes .yes []

def synthetic : IntestateSuccession.Facts := {
  context := ⟨"Vergleichsfall § 1503 H7","Hypothetische gesetzliche Erbfolge erst bei Beendigung",first.whoDied,
    "Fiktiver Nachlass H7",520,560,.yes,.yes,.yes⟩
  family := {
    people := [person child,person a,person b,person stem .predeceased,person nonparticipant]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[leaf child,.line stem .yes .yes [leaf a,leaf b],leaf nonparticipant],.yes⟩}
  spouseHistoryClosed := .yes}

def comparison : HypotheticalInheritance := ⟨first.estateId,synthetic,.yes⟩
private def originalDeathUsed : HypotheticalInheritance := {comparison with facts.context.fallAt := 410}
private def familyOpen : HypotheticalInheritance := {comparison with facts.family.descendants.rootsClosed := .unknown}
private def half : DescendantHalf := .separatelyReconciled pendingDistribution (exact 12000) .yes
def apportion : RelativeAllocation := ⟨half,legalRoster,comparison⟩
private def wrongDate : RelativeAllocation := {apportion with hypothetical := originalDeathUsed}
private def missingFamily : RelativeAllocation := {apportion with hypothetical := familyOpen}
private def duplicateSameShare : RelativeAllocation := {apportion with members.confirmed := [interest,interest,interestA,interestB]}
private def extinctEvidence : RelativeAllocation := {apportion with
  members.confirmed := [interest,{interest with heldThisShareAtTime := .no},interestA,interestB]}

private def advancement : AdvanceEntry :=
  ⟨"Wirtschaftsteil V3","Vorempfang E8",first.estateId,a,a,.known 380,380,.endowment,.byOriginalDeceased first.whoDied .unknown,
    .yes,exact 1000,exact 500,.yes⟩
def withAdvance : AdvanceLedger := ⟨apportion,[advancement],.yes,.yes⟩
private def alreadyEven : AdvanceLedger := {withAdvance with entries := [{advancement with previouslyEqualizedInThatFirstEstate := exact 1000}]}
private def firstSplitUnknown : AdvanceLedger := {withAdvance with entries := [{advancement with previouslyEqualizedInThatFirstEstate := ⟨0,.unknown⟩}]}
private def fullyUncounted : AdvanceLedger := {withAdvance with entries := [{advancement with previouslyEqualizedInThatFirstEstate := exact 0}]}
private def absurdEarlierValue : AdvanceEntry := {advancement with previouslyEqualizedInThatFirstEstate := exact 1001}
private def tooBig : AdvanceEntry := {advancement with originalValue := exact 20500}
private def largeAdvance : AdvanceLedger := {withAdvance with entries := [tooBig]}
private def afterActualDeath : AdvanceEntry := {advancement with given := .known 420, valuedAt := 420}

private def compForBenefit : WaiverCompensation := {compensated with
  waiver.exit.priorPositions := ⟨[interest,remainingChild,interestB],.yes⟩}
private def beneficiaries : RelativeAllocation := {
  apportion with
  members := ⟨[remainingChild,interestB,newChild],.yes⟩
  hypothetical := {comparison with lineageAndVitalFactsReconstructedAtEnd := .unknown}}
private def properBenefitA : WaiverBenefit := ⟨remainingChild.person,remainingChild.person,mkRat 2 3,.unknown,.yes⟩
private def properBenefitB : WaiverBenefit := ⟨interestB.person,interestB.person,mkRat 1 3,.unknown,.yes⟩
def burden : WaiverBenefitAccount := ⟨compForBenefit,beneficiaries,[properBenefitA,properBenefitB],.yes,.unknown⟩
private def benefitNotProved : WaiverBenefitAccount := {burden with affected := [properBenefitA,{properBenefitB with
  person := newChild.person,fromWhoseEarlierAccretion := newChild.person}]}
private def missingConfirmationOfEarlierBenefit : WaiverBenefitAccount := {burden with affected := [properBenefitA,{properBenefitB with
  allocationMatchesActualBenefitFromThisWaiver := .unknown}]}

private def waiverScenario : IntestateSuccession.Facts := {
  synthetic with
  family := {
    people := [person remainingChild.person,person b]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[leaf remainingChild.person,leaf b],.yes⟩}}
private def specialRestated : RestatedSurplus := {statutory with compensation := compForBenefit}
private def finalShares : RelativeAllocation :=
  ⟨.fromWaiverCalculation specialRestated .yes,⟨[remainingChild,interestB],.yes⟩,⟨first.estateId,waiverScenario,.yes⟩⟩
private def soleBenefitOnOneSide : WaiverBenefit := {properBenefitA with proportionOfActualBenefits := 1}
private def individualOneDebit : WaiverBenefitAccount := ⟨compForBenefit,finalShares,[soleBenefitOnOneSide],.yes,.yes⟩
private def interactingOffsetsUnknown : WaiverBenefitAccount := {individualOneDebit with noFurtherInternalOffsetsAffectCombinedPayout := .unknown}
private def mismatchedRestatement := {specialRestated with compensation.payment.payment := "Andere Abfindung P9"}
private def otherFoundingDocument : WaiverBenefitAccount := {individualOneDebit with distribution.half := .fromWaiverCalculation mismatchedRestatement .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 60000
set_option maxHeartbeats 240000000

theorem proportion_uses_actual_end_and_calculated_intestate_stems_only_for_this_group :
    apportion.eligibility.established ∧ first.died.time = some 410 ∧ synthetic.context.fallAt = 520 ∧
    (apportion.quota child).map (·.statutoryQuota) = some (mkRat 1 3) ∧
    (apportion.quota child).map (·.fractionOfDescendantHalf) = some (mkRat 1 2) ∧
    (apportion.quota a).map (·.fractionOfDescendantHalf) = some (mkRat 1 4) ∧
    (apportion.quota b).map (·.fractionOfDescendantHalf) = some (mkRat 1 4) ∧
    apportion.quota nonparticipant = none ∧
    apportion.baseEntitlement child = some 3000 ∧ apportion.baseEntitlement a = some 1500 ∧
    duplicateSameShare.quotaTable = apportion.quotaTable ∧ openGuard extinctEvidence.eligibility ∧
    wrongDate.eligibility.established false ∧ missingFamily.quotaTable = none :=
  by decide

theorem previously_equalized_value_is_not_deducted_twice :
    advancement.remainingCents = 500 ∧
    (withAdvance.single child).map (·.payoutCents) = some 3250 ∧
    (withAdvance.single a).map (·.payoutCents) = some 1125 ∧
    (withAdvance.single b).map (·.payoutCents) = some 1625 ∧
    withAdvance.allocations.map (fun p => p.payable.foldl (fun sum entry => sum + entry.payoutCents) 0) = some 6000 ∧
    (alreadyEven.single a).map (·.payoutCents) = some 1500 ∧
    (fullyUncounted.single a).map (·.payoutCents) = some 750 ∧
    firstSplitUnknown.allocations = none ∧ openGuard (absurdEarlierValue.checked apportion) ∧
    (afterActualDeath.checked apportion).established false :=
  by decide

theorem large_advance_removes_that_participant_and_leaves_other_quotas_calculable :
    (largeAdvance.allocations.map (·.eliminated.map (·.person))) = some [a] ∧ largeAdvance.single a = none ∧
    (largeAdvance.single child).map (·.payoutCents) = some 4000 ∧
    (largeAdvance.single b).map (·.payoutCents) = some 2000 :=
  by decide

theorem compensation_burden_uses_actual_benefits_even_without_hypothetical_inheritance :
    openGuard beneficiaries.eligibility ∧ burden.scope.established ∧
    burden.debitOf remainingChild.person = some (mkRat 10000 3) ∧
    burden.debitOf b = some (mkRat 5000 3) ∧ burden.debitOf newChild.person = some 0 ∧
    benefitNotProved.scope.established false ∧ openGuard missingConfirmationOfEarlierBenefit.scope ∧
    (missingConfirmationOfEarlierBenefit.beneficiary b).established :=
  by decide

theorem starts_with_gross_shares_and_uses_individual_waiver_debit_once :
    finalShares.baseEntitlement remainingChild.person = some (mkRat 31501 4) ∧
    finalShares.baseEntitlement b = some (mkRat 31501 4) ∧
    (individualOneDebit.payoutOf remainingChild.person).map (·.cashStillAllocated) = some (mkRat 11501 4) ∧
    (individualOneDebit.payoutOf b).map (·.cashStillAllocated) = some (mkRat 31501 4) ∧
    individualOneDebit.combinedPayouts.map (fun payouts => payouts.foldl (fun sum p => sum + p.cashStillAllocated) (0 : Rat)) =
      some (mkRat 21501 2) ∧ interactingOffsetsUnknown.combinedPayouts = none ∧ otherFoundingDocument.combinedPayouts = none :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGQA-" ++ id,story,branches,some pendingDistribution.point.atTime,[],[]⟩

def cases : List PackageCase := [
  demo "SPAETERER-HYPOTHETISCHER-ERBFALL-DREI-BETEILIGTE" "Ein Kind und zwei Enkel desselben anderen Stamms teilen die Hälfte von 6.000 Cent. Ein weiteres Kind gehört zur hypothetischen Erbfolge, hält aber keinen Anteil an der fortgesetzten Masse."
    (apportion.rules child ++ apportion.rules a ++ apportion.rules b ++ apportion.rules nonparticipant),
  demo "FALSCHER-STICHTAG-ODER-STAMM-OFFEN" "In einer Variante wird für die Vergleichsrechnung der ursprüngliche Todesfall eingesetzt. In der anderen Variante ist die Erbfolge am richtigen Stichtag in Bezug auf die Stämme unvollständig."
    (wrongDate.rules a ++ missingFamily.rules a),
  demo "VOREMPFANG-NUR-ZUR-HAELFTE-IM-ERSTEN-NACHLASS-AUSGEGLICHEN"
    "Die Enkelin erhielt 1.000 Cent. Im ursprünglichen Nachlass wurden bereits 500 Cent ausgeglichen. Die restlichen 500 Cent werden genau einmal angerechnet."
    [withAdvance.entryRule advancement,withAdvance.rule child,withAdvance.rule a,withAdvance.rule b],
  demo "VOREMPFANG-VOLLSTAENDIG-ERST-AUSGEGLICHEN" "Der volle Wert dieses Vorempfangs wurde bereits bei der Teilung des ursprünglichen Nachlasses berücksichtigt."
    [alreadyEven.rule a,alreadyEven.rule b],
  demo "VOREMPFANG-FRUEHERER-AUSGLEICH-OFFEN" "Der Vorempfang ist belegt. Eine möglicherweise schon erfolgte frühere Verrechnung ist noch nicht vollständig geklärt."
    [firstSplitUnknown.rule a],
  demo "GROSSER-VOREMPFANG-SCHEIDET-AUS-ERNEUTER-VERTEILUNG-AUS" "Nach Abzug der bereits im ersten Nachlass ausgeglichenen 500 Cent übersteigt der Vorempfang den Anteil der betroffenen Enkelin."
    [largeAdvance.entryRule tooBig,largeAdvance.rule a,largeAdvance.rule child,largeAdvance.rule b],
  demo "ABFINDUNG-NUR-AUF-KONKRET-BEGUENSTIGTE" "Zwei Abkömmlinge profitierten konkret von einem Verzicht zu zwei Dritteln und einem Drittel. Eine später eingetretene weitere Person hielt bei der Auseinandersetzung einen Anteil, profitierte von diesem Verzicht aber nicht."
    [burden.rule remainingChild.person,burden.rule b,burden.rule newChild.person],
  demo "ANDERER-ANTEIL-ODER-UNGEKLAERTER-VORTEIL" "Der bisherige Anspruch aus Anwachsung wird in einer Variante einer fremden Person zugeordnet. In der anderen Variante ist die konkret zugeordnete Wirkung des Verzichts noch offen."
    [benefitNotProved.rule newChild.person,missingConfirmationOfEarlierBenefit.rule b],
  demo "KEIN-DOPPELTER-ABFINDUNGSABZUG-IN-DER-PERSONENRECHNUNG"
    "Zwei Abkömmlinge haben gleiche Quoten an der vorab rekonstruierten Hälfte. Eine Person trägt die Abfindung von 5.000 Cent. Die Summe der verbleibenden Auszahlungen entspricht der gemeinsam errechneten Nettohälfte."
    (finalShares.rules remainingChild.person ++ finalShares.rules b ++
      [individualOneDebit.payoutRule remainingChild.person,individualOneDebit.payoutRule b,
       interactingOffsetsUnknown.payoutRule b])]

def package : Package :=
  ⟨"continued-community-shares","Verteilung und Ausgleich innerhalb der Abkömmlingshälfte (§ 1503 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunitySharesCases
