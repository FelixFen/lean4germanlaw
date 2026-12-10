import GermanLegalLean.Statutes.BGB.PostDivorceEnding

namespace GermanLegalLean.Verification.IndependentPostDivorceEnding

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩


open PostDivorcePerformance
open PostDivorceNeed (AmountContext)

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)
private def con : AmountContext := ⟨claim,530⟩
private def m : MaintenanceMonth := ⟨con,"Geprüfter Kalendermonat M12",510,550,491,.yes,.yes,some 63000,.yes⟩
private def creditorDeath : ClaimEnding :=
  ⟨claim,claim.creditor,.known 533,.death .yes,.unknown,.unknown⟩
private def subsequent : Key := ⟨"Rechtswirksame spätere Ehe W15",claim.creditor,"Weitere Person Sigrid Held"⟩
private def remarriage : ClaimEnding := {creditorDeath with kind := .remarriage subsequent .yes}
private def partnership : ClaimEnding :=
  {creditorDeath with kind := .registeredPartnership "Mark Held" "Anwendbar beurteilte registrierte Partnerschaft L27" .yes}
private def exactlyDue := {creditorDeath with occurrence := .known 510}


open PostDivorceEnding
set_option maxRecDepth 16000
set_option maxHeartbeats 85000000

private def after := {at530 with claimedAt := 542}
private def exactMark := {at530 with claimedAt := 533}
private def endingDeath : Termination := ⟨creditorDeath,.yes,.unknown⟩
private def endingMarriage : Termination := ⟨remarriage,.yes,.unknown⟩
private def endingPartnership : Termination := ⟨partnership,.yes,.unknown⟩
private def monthlyAtEnding : MaintenanceMonth := {m with context := ⟨claim,533⟩}

theorem only_the_creditors_operative_events_extinguish_this_running_claim_in_the_correct_order :
    (endingDeath.byMoment after).established ∧ (endingMarriage.byMoment after).established ∧
    (endingPartnership.byMoment after).established ∧
    (endingDeath.byMoment at530).established false ∧
    pending (endingDeath.byMoment exactMark) ∧
    ({endingDeath with currentReviewFollowsEndingWithinSameTick := .yes}.byMoment exactMark).established ∧
    pending ({endingDeath with cause.person := claim.debtor}.byMoment after) ∧
    ({endingMarriage with cause.kind := .remarriage subsequent .no}.byMoment after).established false ∧
    ({endingDeath with rightStillExistedJustBeforeThisEvent := .no}.byMoment after).established false :=
  by decide

private def backgroundDefault : PostDivorcePast.Trigger :=
  ⟨claim,"Tatsächlich bejahter Verzug Z131",.default,.known 506,.yes,none⟩
private def priorAction : PostDivorcePast.Trigger :=
  ⟨claim,"Zugestellte Klage P550",.pendency,.known 545,.yes,none⟩
private def horizon : PostDivorcePast.PendencyHorizon := ⟨priorAction,519,.yes,.no⟩
private def activePast : PostDivorcePast.Assessment :=
  ⟨⟨claim,[backgroundDefault,priorAction],.yes⟩,⟨claim,555,.yes⟩,none,.yes,some horizon,.fulfillment,.yes⟩
private def tracked : PastAccrual := ⟨claim,527,.fulfillment,.unknown,some activePast,.unknown⟩
private def damages : PastAccrual := ⟨claim,526,.damagesForNonperformance,.yes,none,.unknown⟩
private def outsideMonth : MaintenanceMonth := {monthlyAtEnding with begins := 551, nextBegins := 588}

theorem a_proven_past_claim_and_an_already_due_month_have_independent_preservation_conditions :
    (activePast.recover {at530 with claimedAt := 527}).established ∧
    (tracked.bound after endingDeath).established ∧ (damages.bound after endingDeath).established ∧
    ({tracked with historicalAmountAssessedAt := 534}.bound after endingDeath).established false ∧
    pending ({tracked with remedy := .damagesForNonperformance}.bound after endingDeath) ∧
    endingDeath.dueMonthCents after monthlyAtEnding = some 63000 ∧
    endingPartnership.dueMonthCents after monthlyAtEnding = some 63000 ∧
    (endingPartnership.keepsDueMonth after outsideMonth).established false ∧
    (endingDeath.keepsDueMonth after {monthlyAtEnding with settledMonthlyCents := none}).established :=
  by decide

private def contested := {tracked with conditionsOfTheAccruedRemedyAreSatisfied := .no}
private def runningStatusUnclear := {endingDeath with rightStillExistedJustBeforeThisEvent := .unknown}

private def pastFindings := endingDeath.rules after [tracked,damages,contested]
private def fulfillmentKey := "accrued-past-" ++ PastAccrual.remedyCode tracked.remedy ++ "-527-survives-the-ending"
private def damagesKey := "accrued-past-" ++ PastAccrual.remedyCode damages.remedy ++ "-526-survives-the-ending"

theorem conflicting_merits_and_separate_periods_survive_distinct_from_the_running_right :
    disputed (contested.bound after endingDeath) ∧
    (pastFindings.filter (fun branch => branch.id == fulfillmentKey || branch.id == damagesKey)).length = 2 ∧
    pastFindings.any (fun branch => branch.id == fulfillmentKey && disputed branch.guard) ∧
    pastFindings.any (fun branch => branch.id == damagesKey && branch.guard.established) ∧
    pending (runningStatusUnclear.byMoment after) ∧
    (tracked.bound after runningStatusUnclear).established ∧
    (runningStatusUnclear.keepsDueMonth after monthlyAtEnding).established :=
  by decide

#print axioms only_the_creditors_operative_events_extinguish_this_running_claim_in_the_correct_order
#print axioms a_proven_past_claim_and_an_already_due_month_have_independent_preservation_conditions
#print axioms conflicting_merits_and_separate_periods_survive_distinct_from_the_running_right

end GermanLegalLean.Verification.IndependentPostDivorceEnding
