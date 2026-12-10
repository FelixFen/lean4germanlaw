import GermanLegalLean.Statutes.BGB.PostDivorceEnding

namespace GermanLegalLean.BGB.PostDivorceEndingCases

open PostDivorceEnding
open PostDivorceCare (ClaimKey Review)
open PostDivorcePerformance (ClaimEnding MaintenanceMonth)
open MarriageImpediments (Key)

private def marriage : Key := ⟨"Ehe ER7","Vera Luft","Sasha Kader"⟩
private def court : DivorceRequirements.Case := ⟨marriage,"Akte F237","Familiengericht",90,880,.no,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨marriage,court.proceeding,"Antrag F237",marriage.second,.known 170,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨marriage,court.proceeding,court.familyCourt,petition.petition,"Scheidung F237",.known 250,.known 310,.yes,.unknown,.unknown⟩
private def key : ClaimKey := ⟨marriage,court.proceeding,marriage.first,marriage.second,"Unterhaltsteil VR34"⟩
private def assessment : Review := ⟨key,court,petition,ruling,650,.yes⟩
private def marriageCause : ClaimEnding :=
  ⟨key,key.creditor,.known 610,.remarriage ⟨"Ehe E33",key.creditor,"Frieder Arnold"⟩ .yes,.unknown,.unknown⟩
private def partnershipCause : ClaimEnding := {marriageCause with
  kind := .registeredPartnership "Constantin Schmidt" "Lebenspartnerschaft Ausland K28" .yes}
private def deathCause : ClaimEnding := {marriageCause with kind := .death .yes}
private def deathOfDebtor : ClaimEnding := {deathCause with person := key.debtor}
private def invalidPartnership : ClaimEnding := {partnershipCause with
  kind := .registeredPartnership "Constantin Schmidt" "Nicht begründete Partnerschaft K29" .no}
private def spouseEnds : Termination := ⟨marriageCause,.yes,.unknown⟩
private def partnerEnds : Termination := {spouseEnds with cause := partnershipCause}
private def deathEnds : Termination := {spouseEnds with cause := deathCause}
private def uncertainOngoing : Termination := {deathEnds with rightStillExistedJustBeforeThisEvent := .unknown}
private def afterSameMark : Termination := {spouseEnds with currentReviewFollowsEndingWithinSameTick := .yes}
private def month : MaintenanceMonth :=
  ⟨⟨key,610⟩,"Kalendermonat P87",600,640,570,.yes,.yes,some 39800,.yes⟩
private def unpaidNotDue : MaintenanceMonth := {month with entitlementBeganAt := 613}
private def exactlyDue : MaintenanceMonth := {month with begins := 610}
private def afterDueInSameTick : Termination := {partnerEnds with
  cause := {partnershipCause with monthlyEntitlementAccruedBeforeEndingWithinSameTick := .yes}}
private def birthProof : PostDivorcePast.Trigger :=
  ⟨key,"Auskunft P75",.disclosure,.known 490,.yes,none⟩
private def pendingProof : PostDivorcePast.Trigger :=
  ⟨key,"Rechtshängigkeit K26",.pendency,.known 690,.yes,some ⟨680,710,.yes,.yes⟩⟩
private def pastAnalysis : PostDivorcePast.Assessment :=
  ⟨⟨key,[birthProof],.yes⟩,⟨key,720,.yes⟩,none,.yes,some ⟨pendingProof,465,.yes,.no⟩,.fulfillment,.yes⟩
private def historical : PastAccrual := ⟨key,520,.fulfillment,.unknown,some pastAnalysis,.unknown⟩
private def damages : PastAccrual := {historical with
  remedy := .damagesForNonperformance
  conditionsOfTheAccruedRemedyAreSatisfied := .yes
  regulatedPastAssessment := none}
private def futureDamages : PastAccrual := {damages with historicalAmountAssessedAt := 620}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 40000
set_option maxHeartbeats 235000000

theorem exactly_the_three_lawful_creditor_events_end_the_running_entitlement_at_their_time :
    (spouseEnds.byMoment assessment).established ∧ (partnerEnds.byMoment assessment).established ∧
    (deathEnds.byMoment assessment).established ∧
    ({spouseEnds with cause := invalidPartnership}.byMoment assessment).established false ∧
    openTest ({spouseEnds with cause := deathOfDebtor}.byMoment assessment) ∧
    (spouseEnds.byMoment {assessment with claimedAt := 609}).established false ∧
    openTest (spouseEnds.byMoment {assessment with claimedAt := 610}) ∧
    (afterSameMark.byMoment {assessment with claimedAt := 610}).established := by decide

theorem past_fulfillment_and_damages_remain_but_require_an_independent_prior_claim :
    (historical.bound assessment spouseEnds).established ∧
    openTest (uncertainOngoing.byMoment assessment) ∧ (historical.bound assessment uncertainOngoing).established ∧
    disputed ({historical with conditionsOfTheAccruedRemedyAreSatisfied := .no}.bound assessment deathEnds) ∧
    (spouseEnds.rules assessment [historical,damages]).any (·.id == "accrued-past-fulfillment-520-survives-the-ending") ∧
    (spouseEnds.rules assessment [historical,{damages with historicalAmountAssessedAt := 519}]).any
      (·.id == "accrued-past-damages-519-survives-the-ending") ∧ (damages.bound assessment partnerEnds).established ∧
    (futureDamages.bound assessment deathEnds).established false ∧
    openTest ({historical with regulatedPastAssessment := none}.bound assessment deathEnds) ∧
    ({damages with conditionsOfTheAccruedRemedyAreSatisfied := .no}.bound assessment deathEnds).established false :=
  by decide

theorem the_due_month_survives_all_three_events_with_a_separate_amount_and_same_tick_order :
    spouseEnds.dueMonthCents assessment month = some 39800 ∧
    partnerEnds.dueMonthCents assessment month = some 39800 ∧
    deathEnds.dueMonthCents assessment month = some 39800 ∧
    uncertainOngoing.dueMonthCents assessment month = some 39800 ∧
    (partnerEnds.keepsDueMonth assessment {month with settledMonthlyCents := none}).established ∧
    partnerEnds.dueMonthCents assessment {month with settledMonthlyCents := none} = none ∧
    (partnerEnds.keepsDueMonth assessment unpaidNotDue).established false ∧
    openTest (partnerEnds.keepsDueMonth assessment exactlyDue) ∧
    (afterDueInSameTick.keepsDueMonth assessment exactlyDue).established :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ENDE-UNTERHALT-" ++ name,story,results,some 880,[],[]⟩

def cases : List PackageCase := [
  demo "DREI-WIRKSAME-EREIGNISSE-DER-BERECHTIGTEN-PERSON"
    "Eine wirksame spätere Ehe, eine rechtlich zulässige registrierte Lebenspartnerschaft und der Tod der berechtigten Person beenden das zuvor bestehende Stammrecht. Gleichmarken, Tod des Verpflichteten und unwirksame Partnerschaft haben eigene Befunde."
    ([spouseEnds,partnerEnds,deathEnds,{spouseEnds with cause := invalidPartnership},{spouseEnds with cause := deathOfDebtor}].flatMap
      (·.rules assessment) ++ spouseEnds.rules {assessment with claimedAt := 609} ++
      spouseEnds.rules {assessment with claimedAt := 610} ++ afterSameMark.rules {assessment with claimedAt := 610}),
  demo "FRUEHERE-ERFUELLUNG-UND-SCHADENSERSATZ"
    "Ein tatsächlich nach § 1585b geprüfter Anspruch für einen früheren Abschnitt besteht ebenso fort wie ein begründeter historischer Schadensersatz. Ein späterer Sachverhalt oder unaufgeklärte damalige Anspruchsgrundlage reicht dafür allein nicht."
    (spouseEnds.rules assessment [historical,damages,futureDamages] ++
      uncertainOngoing.rules assessment [historical] ++
      deathEnds.rules assessment [{historical with conditionsOfTheAccruedRemedyAreSatisfied := .no},{damages with historicalAmountAssessedAt := 519}]),
  demo "FAELLIGER-MONAT-AUCH-BEI-LEBENSPARTNERSCHAFT"
    "Die vor allen drei Ereignissen bereits fällige Monatsrente in Höhe von 39.800 Cent bleibt erhalten. Bei einer nur geschuldeten, noch unbewerteten Monatsrente bleibt die genaue Höhe offen. Innerhalb einer gemeinsamen Zeitmarke braucht die Fälligkeit einen Zeitbeleg."
    ([spouseEnds,partnerEnds,deathEnds,uncertainOngoing].flatMap (·.rules assessment [] (some month)) ++
      partnerEnds.rules assessment [] (some {month with settledMonthlyCents := none}) ++
      partnerEnds.rules assessment [] (some unpaidNotDue) ++ partnerEnds.rules assessment [] (some exactlyDue) ++
      afterDueInSameTick.rules assessment [] (some exactlyDue))]

def package : Package := ⟨"post-divorce-ending","Erlöschen und fortbestehende Unterhaltsteile nach § 1586 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceEndingCases
