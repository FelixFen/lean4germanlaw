import GermanLegalLean.Statutes.BGB.PackageTravelTermination
import GermanLegalLean.Statutes.BGB.PackageTravelReduction
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentPackageTravelTerminationAndReduction

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelTermination
open PackageTravelReduction (AffectedPeriod ValueComparison NoticeReview PaymentReview ActualUses MissedUses)
open PackageTravelContractCases (event tick rider openIssue)
open PackageTravelUnilateralChangesCases (booking expedition delivery day)
open PackageTravelDefectsCases (hotelDue absentTransport)
open PackageTravelCureCases (problem ordinaryRequest fixedPeriod noGrounds replacements)
open Std.Internal (mkRat)
open PackageTravelCure (TravellerCommunication)
open PackageTravelDefectNotification (DefectRef)

private def closeDeclaration (name : String) (sent received : Nat) : TravellerCommunication :=
  ⟨delivery name expedition.traveller booking.organiser (hotelDue + sent) (hotelDue + received),.unknown⟩

private def valid : Termination :=
  ⟨problem,.expired ordinaryRequest fixedPeriod,⟨rider.id,problem.id,tick (hotelDue + 2710),.yes⟩,
    closeDeclaration "Kündigung K7/1" 2700 2710,.yes,.yes,.unknown⟩

private def untilReturn : Closeout := .replacementWithoutTermination
  (.impossibleOffer ⟨rider.id,problem.id,.found (tick (hotelDue + 2720)),.yes⟩) replacements

private def orderedEnd : Closeout := .terminated valid
private def unavailableAt : Nat := hotelDue + 2720
private def lodging : FinishingMeasure :=
  ⟨rider.id,untilReturn.reference,"Beherbergung über Nacht bis zur Rückreise",.yes⟩
private def withoutTransport : ReturnArrangements :=
  ⟨⟨rider.id,untilReturn.reference,"Rückreise R8",.yes⟩,expedition.traveller,.no,
    .found (event "Abfahrt der Rückreise organisiert" (unavailableAt + 300)),.yes,.yes,.found "Zug in gleicher Klasse"⟩
private def transport : ReturnArrangements := {withoutTransport with transportOfThisPersonIncludedInTheContract := .yes}
private def extraExpense : AdditionalReturnCost :=
  ⟨rider.id,untilReturn.reference,transport.measure.id,"Zusätzliche Fahrtkosten",.found 8300,.yes⟩

private def usedPortion : PricePortion :=
  ⟨rider.id,untilReturn.reference,"Vorher geleisteter Transfer",.found 14000,.found 8700,.yes,.yes,
    .alreadyRendered (event "Transfer vor der Abwicklung" (hotelDue + 160)) .yes⟩
private def keptLodging : PricePortion := {usedPortion with id := "Unterkunft bis Rückreise",disposition := .neededForFinishing lodging}
private def lostPortion : PricePortion :=
  ⟨rider.id,untilReturn.reference,"Ausflug entfällt",.found 27000,.found 8200,.yes,.yes,.discontinued .yes⟩

private def period : AffectedPeriod :=
  ⟨rider.id,"1. Reiseabend in gebuchter Unterkunft",problem,.found (tick (hotelDue + 180)),
    .found (tick (hotelDue + 3200)),.found (tick (hotelDue + 210)),.yes⟩
private def value : ValueComparison :=
  ⟨rider.id,period.id,rider.concluded.name,.found rider.concluded.atTime,.found 16000,.found 40000,.found 10000,
    .yes,.yes,.directlyDetermined .yes,none⟩
private def unbarred : NoticeReview :=
  ⟨period.id,DefectRef.ofCase booking period.defect,period.begins,period.exclusiveEnd,.no⟩
private def paid : PaymentReview := ⟨rider.id,period.id,.found 13000,.yes⟩
private def actualBenefit : ActualUses := ⟨rider.id,period.id,"Zinsertrag U4",.yes⟩
private def missedBenefit : MissedUses := ⟨rider.id,period.id,"Erzielbarer Zinsertrag V5",.yes,.yes,.properManagement .yes,.found 150⟩
private def mixedDefect : AffectedPeriod := {period with defect.assessment := absentTransport}
private def premature : Termination := {valid with
  communication := closeDeclaration "Erklärung vor der Frist" 900 2710
  prematureIssueEffectiveOnLaterReceipt := .no}
private def isDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 15000
set_option maxHeartbeats 50000000

theorem termination_and_the_follow_on_route_have_distinct_requirements :
    (valid.operative booking expedition).established ∧
    ({valid with substantialImpairmentOfThePackage := .no}.operative booking expedition).established false ∧
    ({valid with unresolved.notCuredByTheOrganiserThroughThatTime := .no}.operative booking expedition).established false ∧
    (premature.operative booking expedition).established false ∧
    (untilReturn.effective booking expedition).established ∧
    (Closeout.effective (.replacementWithoutTermination .unknown replacements) booking expedition).established = false :=
  by decide +kernel

theorem necessary_lodging_and_transport_obligations_remain_separately_determined :
    (lodging.owed untilReturn booking expedition).established ∧
    (lodging.owed orderedEnd booking expedition).established false ∧
    (transport.owed untilReturn booking expedition).established ∧
    (withoutTransport.owed untilReturn booking expedition).established false ∧
    (transport.prompt untilReturn booking expedition).established ∧
    (transport.equivalent untilReturn booking expedition).established ∧
    ({transport with meansEquivalentToWhatWasAgreed := .no}.equivalent untilReturn booking expedition).established false ∧
    (extraExpense.organiserBears transport untilReturn booking expedition).established ∧
    ({extraExpense with measure := "Andere Rückreise"}.organiserBears transport untilReturn booking expedition).established false :=
  by decide +kernel

theorem actually_rendered_and_necessary_to_finish_parts_are_distinct_from_discontinued_parts :
    (usedPortion.remainsOwed untilReturn booking expedition).established ∧
    (keptLodging.remainsOwed untilReturn booking expedition).established ∧
    (lostPortion.priceLost untilReturn booking expedition).established ∧
    (lostPortion.refundCents untilReturn booking expedition) = some 8200 ∧
    ({lostPortion with originallyPaidCents := .found 0}.refundCents untilReturn booking expedition) = none ∧
    (usedPortion.refundCents untilReturn booking expedition) = none ∧
    (lostPortion.refundCents orderedEnd booking expedition) = none ∧
    openIssue ({lostPortion with disposition := .unknown}.priceLost untilReturn booking expedition) :=
  by decide +kernel

theorem time_of_defect_and_original_comparable_value_both_matter :
    (period.priceReduced value booking expedition).established ∧
    (value.exactAdjustedCents period.id booking expedition) = some (mkRat 4000 1) ∧
    (paid.refund period value unbarred booking expedition) = some (mkRat 9000 1) ∧
    ({period with defectObservedAt := .found (tick hotelDue)}.priceReduced value booking expedition).established false ∧
    isDisputed ({value with originalConclusionTime := .found (tick (hotelDue + 181))}.verified period.id booking expedition) ∧
    ({value with valuation := .estimated .yes .yes}.exactAdjustedCents period.id booking expedition) = some (mkRat 4000 1) ∧
    (paid.refund period {value with valuation := .estimated .no .yes} unbarred booking expedition) = none :=
  by decide +kernel

theorem only_the_bound_notice_exclusion_displaces_the_claim_and_related_uses :
    (period.priceReduced value booking expedition).established ∧
    (period.usableReduction value {unbarred with rightsExcludedUnder651oForThisExtent := .yes} booking expedition).established false ∧
    openIssue (period.usableReduction value {unbarred with rightsExcludedUnder651oForThisExtent := .unknown} booking expedition) ∧
    (unbarred.rightsUsable {period with begins := .found (tick (hotelDue + 181))} booking).gaps.any (·.evidence == .disputed) ∧
    openIssue (period.usableReduction value {unbarred with defect.defect := "Andere Beanstandung"} booking expedition) ∧
    (actualBenefit.toSurrender paid period value unbarred booking expedition).established ∧
    (missedBenefit.valued paid period value unbarred booking expedition).established ∧
    ({missedBenefit with legallyPossibleToObtain := .no}.compensationOwed paid period value unbarred booking expedition).established false ∧
    (actualBenefit.toSurrender {paid with totalPaidOnThisPortion := .found 4000} period value unbarred booking expedition).established false :=
  by decide +kernel

theorem both_remedies_identify_contradictory_shares_of_the_proven_total :
    let tooMuch := {lostPortion with allocatedPriceCents := .found 70000,originallyPaidCents := .found 66000}
    let excessiveValue := {value with agreedPriceForThisScopeCents := .found 70000}
    booking.priceValue = some 58000 ∧
    isDisputed (tooMuch.refundOwed untilReturn booking expedition) ∧
    tooMuch.refundCents untilReturn booking expedition = none ∧
    isDisputed (excessiveValue.verified period.id booking expedition) ∧
    excessiveValue.exactAdjustedCents period.id booking expedition = none ∧
    ({paid with totalPaidOnThisPortion := .found 66000}.refund period excessiveValue unbarred booking expedition) = none ∧
    ({keptLodging with allocatedPriceCents := .unknown}.remainsOwed untilReturn booking expedition).established :=
  by decide +kernel

theorem same_identifier_cannot_move_the_notice_review_to_another_service :
    (mixedDefect.established booking expedition).established ∧
    (period.defect.assessment.scope.service != mixedDefect.defect.assessment.scope.service) ∧
    openIssue (unbarred.rightsUsable mixedDefect booking) ∧
    openIssue (mixedDefect.usableReduction value unbarred booking expedition) ∧
    openIssue (mixedDefect.usableReduction value {unbarred with rightsExcludedUnder651oForThisExtent := .yes} booking expedition) :=
  by decide +kernel

theorem equivalence_needs_the_identified_arrangement_independently_of_promptness :
    let noEvidenceOfArrangement := {transport with arranged := .unknown}
    (noEvidenceOfArrangement.owed untilReturn booking expedition).established ∧
    openIssue (noEvidenceOfArrangement.prompt untilReturn booking expedition) ∧
    openIssue (noEvidenceOfArrangement.equivalent untilReturn booking expedition) ∧
    openIssue ({transport with identifiedMeansForThisArrangement := .unknown}.equivalent untilReturn booking expedition) ∧
    ({transport with arrangedWithoutUndueDelay := .no}.equivalent untilReturn booking expedition).established :=
  by decide +kernel

#print axioms termination_and_the_follow_on_route_have_distinct_requirements
#print axioms necessary_lodging_and_transport_obligations_remain_separately_determined
#print axioms actually_rendered_and_necessary_to_finish_parts_are_distinct_from_discontinued_parts
#print axioms time_of_defect_and_original_comparable_value_both_matter
#print axioms only_the_bound_notice_exclusion_displaces_the_claim_and_related_uses
#print axioms both_remedies_identify_contradictory_shares_of_the_proven_total
#print axioms same_identifier_cannot_move_the_notice_review_to_another_service
#print axioms equivalence_needs_the_identified_arrangement_independently_of_promptness

end GermanLegalLean.Verification.IndependentPackageTravelTerminationAndReduction
