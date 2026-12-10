import GermanLegalLean.Statutes.BGB.TortAccountability

namespace GermanLegalLean.Verification.IndependentTortAccountability

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds TortAccountability
open PerformanceBreach (Occurrence)

private def actor := "Fabian Uhl"
private def injured := "Lina Reinhart"
private def known (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def conduct := known "Konkret zugeordneter Vorgang H11" 100
private def damages := known "Bestimmter Schaden D94" 108
private def key : IncidentKey := ⟨"Schadensakte K17",conduct.name,actor,injured,"Für diesen Vorgang bestätigter Sachschaden"⟩
private def harm : Harm := ⟨key,conduct,damages,.yes,.yes,.yes⟩
private def injury : RightInjury := ⟨key,.property,known "Der bezeichnete Rechtsgutseingriff" 105,.yes,.yes,.yes,.yes,.yes⟩
private def noActualFault : Fault := ⟨key,.right .property,100,.no,.no⟩
private def otherFault : Fault := {noActualFault with wasNegligent := .yes}
private def awake : StateAtConduct := ⟨key,100,.no,.no,.no⟩
private def unconscious : StateAtConduct := ⟨key,100,.yes,.unknown,.unknown⟩
private def diagnosedButNotQualified : StateAtConduct := ⟨key,100,.no,.yes,.unknown⟩
private def intoxicated : Intoxication := ⟨key,known "Rechtlich und tatsächlich beurteilte Eintrittszeit" 93,.alcoholicDrink,.yes,.yes,.yes,.no⟩
private def noAttribution := {intoxicated with stateWasEnteredWithoutFault := .yes}
private def adult : MinorAssessment := ⟨key,100,.found 22,.unknown,.unknown⟩
private def inTheCase : Accountability := ⟨unconscious,.established intoxicated,adult⟩
private def pleading : TortGround := .right harm injury noActualFault
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def rail : TrafficAccident := ⟨key,known "Tatsächlich zugeordneter Unfall U15" 101,.railway,.yes,.no⟩
private def continuingAccident : TrafficAccident := {rail with began.atTime := 95}
private def trafficAgeNine : MinorAssessment := ⟨key,100,.found 9,.accident rail,.no⟩
private def withIntent : MinorAssessment := {trafficAgeNine with traffic := .accident {rail with causingTheInjuryWasIntentional := .yes}}
private def nonTraffic (age : Nat) (insight : Evidence) : MinorAssessment :=
  ⟨key,100,.found age,.establishedOtherwise .yes,insight⟩

theorem the_inability_at_the_event_and_the_fault_in_entering_a_temporary_state_are_separate :
    (unconscious.excludingState harm 120).established ∧
    openIssue (diagnosedButNotQualified.mentalGround harm 120) ∧
    openIssue ({unconscious with conductAt := 90}.excludingState harm 120) ∧
    (intoxicated.imputedNegligence unconscious harm 120).established ∧
    (noAttribution.noFaultException unconscious harm 120).established ∧
    (noAttribution.imputedNegligence unconscious harm 120).established false ∧
    (inTheCase.ordinaryCompensation pleading 120).established ∧
    ({inTheCase with substance := .established noAttribution}.ordinaryCompensation pleading 120).established false ∧
    openIssue ({inTheCase with substance := .unknown}.ordinaryCompensation (.right harm injury otherFault) 120) :=
  by decide

theorem age_limits_and_the_intentional_traffic_exception_do_not_decide_the_capacity_for_insight :
    ((nonTraffic 6 .yes).youngerThanSeven harm 120).established ∧
    ((nonTraffic 7 .yes).youngerThanSeven harm 120).established false ∧
    (trafficAgeNine.trafficProtection harm 120).established ∧
    ({trafficAgeNine with completedYearsOfAge := .found 10}.trafficProtection harm 120).established false ∧
    (withIntent.deliberateTrafficInjury harm 120).established ∧
    (withIntent.trafficProtection harm 120).established false ∧
    (withIntent.lacksInsight harm 120).established ∧
    ((nonTraffic 17 .no).lacksInsight harm 120).established ∧
    ((nonTraffic 18 .no).lacksInsight harm 120).established false :=
  by decide

theorem an_already_ongoing_qualifying_accident_covers_a_later_damaging_act :
    (trafficAgeNine.trafficProtection harm 120).established ∧
    ({trafficAgeNine with traffic := .accident continuingAccident}.trafficProtection harm 120).established ∧
    ({trafficAgeNine with traffic := .accident {continuingAccident with began.atTime := 109}}.trafficProtection harm 120).established false ∧
    ({trafficAgeNine with traffic := .accident {continuingAccident with legallyQualifiesForThisDamage := .no}}.trafficProtection harm 120).established false :=
  by decide

private def lacksFreeVolition : StateAtConduct := ⟨key,100,.no,.yes,.yes⟩
private def impairedActor : Accountability := {inTheCase with state := lacksFreeVolition}
private def actsWithNaturalIntent : ImmoralDamageClaim :=
  ⟨harm,key,.yes,⟨key,.damage,100,.yes,.no⟩⟩
private def intentOnly := TortGround.immoralDamage actsWithNaturalIntent

theorem imputed_negligence_respects_an_intent_only_ground_and_preserves_the_prior_merits_for_equity :
    (lacksFreeVolition.mentalGround harm 120).established ∧
    (impairedActor.attributeNegligence harm 120).established ∧
    (actsWithNaturalIntent.compensation 120).established ∧
    (impairedActor.ordinaryCompensation pleading 120).established ∧
    (intentOnly.beforeAccountability 120).established ∧
    (impairedActor.excludesFor intentOnly 120).established ∧
    (impairedActor.ordinaryCompensation intentOnly 120).established false :=
  by decide

#print axioms the_inability_at_the_event_and_the_fault_in_entering_a_temporary_state_are_separate
#print axioms age_limits_and_the_intentional_traffic_exception_do_not_decide_the_capacity_for_insight
#print axioms an_already_ongoing_qualifying_accident_covers_a_later_damaging_act

#print axioms imputed_negligence_respects_an_intent_only_ground_and_preserves_the_prior_merits_for_equity

end GermanLegalLean.Verification.IndependentTortAccountability
