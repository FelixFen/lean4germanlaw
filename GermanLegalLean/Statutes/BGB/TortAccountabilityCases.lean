import GermanLegalLean.Statutes.BGB.TortFoundationsCases
import GermanLegalLean.Statutes.BGB.TortEquitableCompensation

namespace GermanLegalLean.BGB.TortAccountabilityCases

open TortFoundationsCases (event asOf key harm injury negligence)
open TortFoundations TortSpecialGrounds TortAccountability TortEquitableCompensation

private def noScope (guard : Guard) : Bool := !guard.established && !guard.established false
private def ordinaryState : StateAtConduct := ⟨key,100,.no,.no,.no⟩
private def unconscious : StateAtConduct := {ordinaryState with unconscious := .yes}
private def disturbance : StateAtConduct := {ordinaryState with
  pathologicalDisturbance := .yes
  impairedFreeVolitionToTheStatutoryDegree := .yes}
private def noSubstance : SubstanceRecord := .disproved .yes
private def minor (years : Nat) (traffic : TrafficContext := .establishedOtherwise .yes) (insight : Evidence := .yes) : MinorAssessment :=
  ⟨key,100,.found years,traffic,insight⟩
private def adult := minor 18
private def underSeven := minor 6
private def accident : TrafficAccident := ⟨key,event "Beginn des fortdauernden Schienenunfalls" 95,.railway,.yes,.no⟩
private def nineOnRail := minor 9 (.accident accident)
private def minorIntentNoInsight := minor 9 (.accident {accident with causingTheInjuryWasIntentional := .yes}) .no
private def intoxication : Intoxication := ⟨key,event "Beginn des nachgewiesenen vorübergehenden Zustands" 92,
  .alcoholicDrink,.yes,.yes,.yes,.no⟩
private def withoutFault := {intoxication with stateWasEnteredWithoutFault := .yes}
private def unrelatedSubstance := {intoxication with causedTheQualifyingStateAtConduct := .no}
private def rightOrdinary : TortGround := .right harm injury negligence
private def rightWithoutPersonalFault : TortGround := .right harm injury {negligence with wasNegligent := .no}
private def intentionalImmoral : TortGround := .immoralDamage ⟨harm,key,.yes,⟨key,.damage,100,.yes,.no⟩⟩

theorem qualifying_incapacity_and_fault_based_intoxication_have_distinct_effects :
    (unconscious.unconsciousGround harm asOf).established ∧
    (disturbance.mentalGround harm asOf).established ∧
    ({disturbance with impairedFreeVolitionToTheStatutoryDegree := .no}.mentalGround harm asOf).established false ∧
    ((Accountability.mk disturbance (.established intoxication) adult).ordinaryCompensation rightWithoutPersonalFault asOf).established ∧
    ((Accountability.mk disturbance (.established intoxication) adult).ordinaryCompensation intentionalImmoral asOf).established false ∧
    (withoutFault.noFaultException disturbance harm asOf).established ∧
    ((Accountability.mk disturbance (.established withoutFault) adult).ordinaryCompensation rightOrdinary asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_rail_accident_and_intention_exceptions_do_not_eliminate_the_separate_insight_test :
    (underSeven.youngerThanSeven harm asOf).established ∧
    ((minor 7 (.accident accident)).trafficProtection harm asOf).established ∧
    (nineOnRail.trafficProtection harm asOf).established ∧
    ((minor 10 (.accident accident)).trafficProtection harm asOf).established false ∧
    (minorIntentNoInsight.deliberateTrafficInjury harm asOf).established ∧
    (minorIntentNoInsight.trafficProtection harm asOf).established false ∧
    (minorIntentNoInsight.lacksInsight harm asOf).established ∧
    ((minor 17 .unknown .no).lacksInsight harm asOf).established ∧
    ((minor 18 .unknown .no).lacksInsight harm asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def equitable : EquitableClaim := ⟨rightOrdinary,⟨ordinaryState,noSubstance,underSeven⟩,.yes,.found 10000,"EUR",
  ⟨key,asOf,"EUR",.found 2100,.yes,.no⟩,⟨key,asOf,"EUR",.found 4500,.yes⟩,
  ⟨key,asOf,"EUR",.found 12000,.found 6000,.found 3000,.yes⟩⟩

private def wholeFromSupervisor := {equitable with
  assessedDamage := .unknown
  supervision.obtainableForThisDamage := .unknown
  supervision.recoverableInFull := .yes
  equity.warrantedAmount := .unknown}

private def ownNeedsOnly := {equitable with resources := ⟨key,asOf,"EUR",.found 6000,.found 6000,.unknown,.yes⟩}
private def legalMaintenanceOnly := {equitable with resources := ⟨key,asOf,"EUR",.found 6000,.unknown,.found 6000,.yes⟩}

theorem equitable_compensation_is_limited_by_coverage_equity_and_both_maintenance_reserves :
    equitable.afterSupervision asOf = .found 7900 ∧ equitable.amount asOf = .found 3000 ∧
    wholeFromSupervisor.amount asOf = .found 0 ∧ ownNeedsOnly.amount asOf = .found 0 ∧ legalMaintenanceOnly.amount asOf = .found 0 ∧
    ({equitable with supervision.recoverableInFull := .yes}.amount asOf = .disputed) ∧
    noScope ({equitable with resources.statutoryMaintenanceDuties := .unknown}.consequence asOf).guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

private def report (id text : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-accountability-" ++ id,text,findings,some asOf,[],[]⟩

private def finding (id source text : String) (guard : Guard) : Branch String :=
  ⟨id,[source],key.loss,text,guard,some harm.conduct.atTime⟩

private def stateFindings (state : StateAtConduct) (record : Intoxication := intoxication) : List (Branch String) := [
  finding "unconscious" unconsciousSource "Die festgestellte Bewusstlosigkeit stützt den Ausschluss der Verantwortlichkeit."
    (state.unconsciousGround harm asOf),
  finding "mental-condition" mentalConditionSource "Die den freien Willen ausschließende Störung stützt den Ausschluss der Verantwortlichkeit."
    (state.mentalGround harm asOf),
  finding "imputation" intoxicationSource "Der vorwerfbar herbeigeführte Zustand trägt eine Verantwortlichkeit wie bei Fahrlässigkeit."
    (record.imputedNegligence state harm asOf),
  finding "no-fault-intoxication" noFaultIntoxicationSource "Der schuldlose Eintritt in den Zustand schließt die besondere Verantwortlichkeit aus."
    (record.noFaultException state harm asOf)]

private def ageFindings (age : MinorAssessment) : List (Branch String) := [
  finding "age-under-seven" underSevenSource "Das Alter unter sieben Jahren schließt die Verantwortlichkeit aus."
    (age.youngerThanSeven harm asOf),
  finding "traffic-privilege" youngTrafficSource "Die Voraussetzungen des Unfallprivilegs sind erfüllt."
    (age.trafficProtection harm asOf),
  finding "intentional-injury" deliberateInjurySource "Die absichtlich herbeigeführte Verletzung verdrängt den Ausschluss für den Verkehrsunfall."
    (age.deliberateTrafficInjury harm asOf),
  finding "absent-insight" noInsightSource "Die fehlende Einsicht der minderjährigen Person schließt die Verantwortlichkeit im verbleibenden Anwendungsbereich aus."
    (age.lacksInsight harm asOf)]

private def equityFindings (claim : EquitableClaim) : List (Branch String) := [
  finding "qualifying-case" qualifyingTortSource "Der bezeichnete Fall fällt wegen fehlender Verantwortlichkeit in die besondere Prüfung."
    (claim.qualifiesByKind asOf),
  finding "supervisory-coverage" supervisionSource "Ein aufsichtspflichtiger Dritter deckt den Schaden im fraglichen Umfang nicht."
    (claim.outstandingFromSupervision asOf),
  finding "equity-required" equitySource "Billigkeit und Verhältnisse der Beteiligten tragen einen positiven Betrag."
    (positiveAmount (claim.warranted asOf) equitySource "Bei rechtlicher Abwägung benötigter Ersatz"),
  finding "own-and-legal-support" supportSource "Es sind Mittel oberhalb des angemessenen Unterhalts und der gesetzlichen Verpflichtungen verfügbar."
    (positiveAmount (claim.spareFunds asOf) supportSource "Nicht für den eigenen oder den gesetzlichen Unterhalt gebundene Mittel"),
  (claim.consequence asOf).map (fun amount => match amount with
    | .found n => s!"Der errechnete Ausgleich nach § 829 beträgt {n} Cent."
    | _ => "Der konkrete Ausgleich bleibt mangels eindeutiger Betragsgrundlage offen.")]

def package : Package := ⟨"tort-accountability","Deliktische Verantwortlichkeit und Billigkeitsersatz nach §§ 827–829 BGB",[
  report "unconscious" "Bei der schädigenden Handlung ist die Person nach den Feststellungen bewusstlos. Ein Zusammenhang mit berauschenden Mitteln ist ausgeschlossen."
    (stateFindings unconscious unrelatedSubstance),
  report "pathological-condition" "Die festgestellte krankhafte Störung schließt bei der Handlung die freie Willensbestimmung aus."
    (stateFindings disturbance unrelatedSubstance),
  report "retains-volition" "Trotz der Störung bleibt die freie Willensbestimmung nach der rechtlichen Beurteilung erhalten."
    (stateFindings {disturbance with impairedFreeVolitionToTheStatutoryDegree := .no}),
  report "culpable-intoxication" "Die Person versetzt sich selbst vorwerfbar in den vorübergehend ausschließenden Zustand."
    (stateFindings disturbance ++ [⟨"fiction-cannot-replace-intent",[],key.loss,
      "Der besondere Ersatzanspruch wegen vorsätzlicher sittenwidriger Schädigung ist trotz der Fahrlässigkeitszurechnung gestützt.",
      (Accountability.mk disturbance (.established intoxication) adult).ordinaryCompensation intentionalImmoral asOf,none⟩]),
  report "faultless-intoxication" "Die Person gerät ohne Verschulden in den vorübergehend ausschließenden Zustand."
    (stateFindings disturbance withoutFault),
  report "age-six" "Zum Zeitpunkt der Handlung sind sechs Lebensjahre vollendet." (ageFindings underSeven),
  report "age-seven" "Sieben Lebensjahre sind vollendet. Die Handlung fällt rechtlich unter einen noch laufenden Schienenunfall."
    (ageFindings (minor 7 (.accident accident))),
  report "age-nine" "Neun Lebensjahre sind vollendet. Die Verletzung im Schienenunfall war nicht beabsichtigt." (ageFindings nineOnRail),
  report "age-ten" "Zehn Lebensjahre sind vollendet. Die Verkehrsentscheidung bleibt im Übrigen gleich."
    (ageFindings (minor 10 (.accident accident))),
  report "intention-but-no-insight" "Die Neunjährige hat die Verletzung nachweislich vorsätzlich herbeigeführt. Die rechtlich erforderliche Einsicht fehlt."
    (ageFindings minorIntentNoInsight),
  report "age-seventeen" "Die Person ist 17 Jahre alt. Die erforderliche Einsicht fehlt ausdrücklich." (ageFindings (minor 17 .unknown .no)),
  report "age-eighteen" "Bei der Handlung sind 18 Jahre vollendet." (ageFindings adult),
  report "three-quantitative-limits" "Vom Schaden von 100 Euro sind beim Aufsichtspflichtigen 21 Euro erlangbar. Billigkeit ergibt höchstens 45 Euro. Nach Sicherung des Unterhalts sind 30 Euro frei."
    (equityFindings equitable),
  report "full-supervisor-recovery-amount-open" "Vollständiger Ersatz beim Aufsichtspflichtigen ist rechtlich festgestellt. Die absolute Höhe ist offen."
    (equityFindings wholeFromSupervisor),
  report "self-maintenance-reserves-assets" "Der eigene festgestellte Unterhalt bindet das gesamte verfügbare Vermögen. Weitere Pflichten sind offen."
    (equityFindings ownNeedsOnly),
  report "statutory-maintenance-reserves-assets" "Die festgestellten gesetzlichen Unterhaltspflichten binden das gesamte Vermögen. Der eigene Unterhalt ist noch offen."
    (equityFindings legalMaintenanceOnly),
  report "supervisory-amount-inconsistent" "Der behauptete vollständige Ersatz durch einen Aufsichtspflichtigen widerspricht den bezifferten Akten."
    (equityFindings {equitable with supervision.recoverableInFull := .yes})
]⟩

end GermanLegalLean.BGB.TortAccountabilityCases
