import GermanLegalLean.Statutes.BGB.TortMultipleDebtors
import GermanLegalLean.Statutes.BGB.TortFoundationsCases
import GermanLegalLean.Statutes.BGB.TortSupervisionRecovery

namespace GermanLegalLean.BGB.TortMultipleDebtorCases

open TortFoundationsCases (key harm injury negligence event asOf)
open TortSpecialGrounds TortAccountability TortEquitableCompensation TortOrganizationalLiability TortSupervisionRecovery
open TortBuildingLiability (BuildingDamage LandPossessor)
open TortMultipleDebtors

private def underlying : TortGround := .right harm injury negligence
private def adult : Accountability := ⟨⟨key,100,.no,.no,.no⟩,.disproved .yes,
  ⟨key,100,.found 24,.establishedOtherwise .yes,.yes⟩⟩
private def impaired : Accountability := {adult with minor.completedYearsOfAge := .found 6}
private def adultDuty : SupervisionDuty := ⟨⟨key,"Amina","Betreuung in der Werkstatt",100⟩,
  .contractual (event "Vertrag zur Betreuung in der Werkstatt" 83),.mentalCondition,.yes,.yes,.yes,.no⟩
private def childDuty : SupervisionDuty := {adultDuty with reason := .minorAge}
private def supervisor (duty : SupervisionDuty) : LiabilityPosition :=
  .supervision duty ⟨duty.duty,.no⟩ harm asOf
private def collectible : SupervisionFile :=
  ⟨[⟨childDuty,⟨childDuty.duty,.no⟩⟩],asOf,.yes,.yes,.found 7200,.no⟩
private def assessedEquity : EquitableClaim :=
  ⟨underlying,impaired,.yes,.found 10000,"EUR",⟨key,asOf,"EUR",.unknown,.unknown,.unknown⟩,
    ⟨key,asOf,"EUR",.found 5000,.yes⟩,⟨key,asOf,"EUR",.found 7000,.found 1000,.found 500,.yes⟩⟩
private def equityPosition : LiabilityPosition := .equitable (assessedEquity.withSupervisionFinding collectible asOf) asOf
private def ordinaryPosition : LiabilityPosition := .ordinary underlying adult asOf
private def joint : JointExposure := ⟨.fromHarm harm,harm.damage,some ("EUR",2800),.yes⟩
private def landDamage : BuildingDamage :=
  ⟨⟨key.incident,"Flurstück J4","Werkstatthalle",key.injured,key.loss⟩,
    .separation "Verkleidung",.propertyDamage,event "Werkstattverkleidung löst sich" 106,
    harm.damage,.yes,.yes,.no,.yes,.yes⟩
private def landHolder : LandPossessor := ⟨⟨landDamage.scope,"Leo",106,.yes⟩,.yes,.no⟩
private def landPosition : LiabilityPosition := .forLand landHolder landDamage (.checked landDamage.scope 106 [] .yes) asOf
private def wrongLoss : JointExposure := {joint with loss.position := "Andere Tür, Nachbargrundstück"}
private def disputedChronology : JointExposure := {joint with damage.atTime := harm.damage.atTime + 1}
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem outside_and_inside_are_different_questions_for_multiple_tort_debtors :
    (joint.jointAndSeveral (supervisor adultDuty) ordinaryPosition asOf).established ∧
    (joint.actorAlone (supervisor adultDuty) ordinaryPosition asOf).established ∧
    (wrongLoss.jointAndSeveral (supervisor adultDuty) ordinaryPosition asOf).established false ∧
    (joint.jointAndSeveral ordinaryPosition ordinaryPosition asOf).established false ∧
    isOpen (disputedChronology.jointAndSeveral (supervisor adultDuty) ordinaryPosition asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_equitable_amount_sets_a_real_upper_bound_for_the_joint_scope :
    (assessedEquity.withSupervisionFinding collectible asOf).amount asOf = .found 2800 ∧
    (joint.supervisorAlone (supervisor childDuty) equityPosition asOf).established ∧
    (joint.actorAlone (supervisor childDuty) equityPosition asOf).established false ∧
    ({joint with comparedShare := some ("EUR",2801)}.jointAndSeveral (supervisor childDuty) equityPosition asOf).established false ∧
    isOpen ({joint with comparedShare := none}.jointAndSeveral (supervisor childDuty) equityPosition asOf) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_building_holder_and_the_concrete_third_party_remain_separate_debtors :
    (joint.jointAndSeveral landPosition ordinaryPosition asOf).established ∧
    (joint.thirdPartyAlone landPosition ordinaryPosition asOf .yes).established ∧
    (joint.thirdPartyAlone (supervisor adultDuty) ordinaryPosition asOf .yes).established false ∧
    isOpen (joint.thirdPartyAlone landPosition ordinaryPosition asOf .unknown) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def finding (id source subject effect : String) (guard : Guard) : Branch String :=
  ⟨id,[source],subject,effect,guard,some harm.damage.atTime⟩

private def ordinaryFindings (scope : JointExposure) (first second : LiabilityPosition) : List (Branch String) := [
  finding "external" externalSource scope.loss.position "Für denselben Schaden haften mehrere Personen als Gesamtschuldner."
    (scope.jointAndSeveral first second asOf),
  finding "actor-alone" actorSource second.debtor "Im Innenverhältnis trägt die verantwortlich schädigende Person die konkrete Last allein."
    (scope.actorAlone first second asOf),
  finding "supervisor-alone" TortMultipleDebtors.equitySource first.debtor "Bei der Billigkeitshaftung des Schädigers trägt die Aufsichtspflichtige die interne Last allein."
    (scope.supervisorAlone first second asOf)]

private def row (id desc : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-multiple-" ++ id,desc,findings,some asOf,[],[]⟩

def package : Package := ⟨"tort-multiple-debtors","Gesamtschuld und Innenlast nach § 840 BGB",[
  row "for-same-damage" "Beide Außenansprüche betreffen die Werkstattreparatur. Vera und die vertraglich zur Aufsicht verpflichtete Amina haften für denselben Schadensanteil."
    (ordinaryFindings joint (supervisor adultDuty) ordinaryPosition),
  row "other-loss" "Die geprüfte Forderung betrifft eine andere Tür am Nachbargrundstück."
    (ordinaryFindings wrongLoss (supervisor adultDuty) ordinaryPosition),
  row "one-debtor" "Zwei Befunde betreffen dieselbe verantwortliche Person."
    (ordinaryFindings joint ordinaryPosition ordinaryPosition),
  row "disputed-chronology" "In zwei festgestellten Angaben steht dieselbe Schadensereigniskennung für verschiedene Schadenszeiten."
    (ordinaryFindings disputedChronology (supervisor adultDuty) ordinaryPosition),
  row "equitable-scope" "Von 100 Euro sind 72 Euro aus der Aufsichtshaftung tatsächlich zu erlangen. Für den verbleibenden Anteil von 28 Euro greifen die Billigkeits- und Unterhaltsgrenzen."
    (ordinaryFindings joint (supervisor childDuty) equityPosition),
  row "beyond-equitable-scope" "Geprüft werden 28,01 Euro. Die belegte Billigkeitshaftung des Kindes beträgt 28 Euro."
    (ordinaryFindings {joint with comparedShare := some ("EUR",2801)} (supervisor childDuty) equityPosition),
  row "shared-amount-open" "Beide Haftungsgründe stehen fest. Der gemeinsame Betrag ist bei der betragsbeschränkten Billigkeitshaftung noch offen."
    (ordinaryFindings {joint with comparedShare := none} (supervisor childDuty) equityPosition),
  row "building-holder-and-third-party" "Der Eigenbesitzer hat die gesetzlich gebotene Vorsorge versäumt. Die konkret bezeichnete Dritte haftet aus eigener schuldhafter Schädigung."
    [finding "external" externalSource key.loss "Beide haften gegenüber dem Geschädigten."
      (joint.jointAndSeveral landPosition ordinaryPosition asOf),
     finding "third-party-alone" thirdPartySource ordinaryPosition.debtor
      "Im Innenverhältnis trägt die verantwortliche Dritte den geprüften Anteil allein."
      (joint.thirdPartyAlone landPosition ordinaryPosition asOf .yes)],
  row "unknown-third-party" "Die beiden Außenansprüche sind weiterhin geprüft. Die Dritteigenschaft für die geltend gemachte interne Lastverteilung ist offen."
    [finding "third-party-alone" thirdPartySource ordinaryPosition.debtor
      "Im Innenverhältnis trägt die verantwortliche Dritte den geprüften Anteil allein."
      (joint.thirdPartyAlone landPosition ordinaryPosition asOf .unknown)]
]⟩

end GermanLegalLean.BGB.TortMultipleDebtorCases
