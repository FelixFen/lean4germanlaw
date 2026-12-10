import GermanLegalLean.Statutes.BGB.TortMultipleDebtors

namespace GermanLegalLean.Verification.IndependentTortMultipleDebtors

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds TortAccountability TortEquitableCompensation
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def at150 : Tick := 150
private def conducted : Occurrence := ⟨"Tatsächlich geprüfter Eigentumseingriff E35",102,.yes⟩
private def key : IncidentKey :=
  ⟨"Ersatzprüfung P72",conducted.name,"Rudolf Heilmann","Inga Winter","Betroffenes Stück K14"⟩
private def harm : Harm :=
  ⟨key,conducted,⟨"Kausal zugeordneter Schaden S14",108,.yes⟩,.yes,.yes,.yes⟩
private def injury : RightInjury := ⟨key,.property,⟨"Rechtswidrige Schädigung am Stück K14",105,.yes⟩,.yes,.yes,.yes,.yes,.yes⟩
private def ground : TortGround := .right harm injury ⟨key,.right .property,102,.no,.no⟩
private def responsibility : Accountability :=
  ⟨⟨key,102,.no,.no,.no⟩,.disproved .yes,⟨key,102,.found 6,.unknown,.unknown⟩⟩
private def third : SupervisionRecovery := ⟨key,at150,"EUR",.found 2100,.yes,.unknown⟩
private def equitableAmount : EquityAssessment := ⟨key,at150,"EUR",.found 4500,.yes⟩
private def budget : MaintenanceProtection :=
  ⟨key,at150,"EUR",.found 16000,.found 8000,.found 5000,.yes⟩
private def equitable : EquitableClaim := ⟨ground,responsibility,.yes,.found 10000,"EUR",third,equitableAmount,budget⟩

open TortMultipleDebtors TortOrganizationalLiability TortBuildingLiability

private def supervision : SupervisionDuty :=
  ⟨⟨key,"Aufsichtsperson Miriam Kelz","Belegte gesetzliche Aufsicht S18",102⟩,
    .statutory "Rechtlich geprüfte Personensorge",.minorAge,.yes,.yes,.yes,.no⟩
private def defence : DueCareDefence := ⟨supervision.duty,.no⟩
private def responsibleSupervisor := LiabilityPosition.supervision supervision defence harm at150
private def legallyCappedActor := LiabilityPosition.equitable equitable at150
private def jointPart : JointExposure := ⟨.fromHarm harm,harm.damage,some ("EUR",3000),.yes⟩
private def widerPart := {jointPart with comparedShare := some ("EUR",3001)}
private def currencyError := {jointPart with comparedShare := some ("CHF",3000)}
private def noAmount := {jointPart with comparedShare := none}
private def age16 := {responsibility with
  minor.completedYearsOfAge := .found 16
  minor.requiredInsightAtConduct := .yes}
private def ordinarilyLiableGround : TortGround := .right harm injury ⟨key,.right .property,102,.no,.yes⟩
private def ordinaryActor := LiabilityPosition.ordinary ordinarilyLiableGround age16 at150
private def scopeOfTheBuilding : StructureKey := ⟨key.incident,"Eigenes Grundstück bei der Mitverursachung Q91","Bezeichnetes Vordach L43",key.injured,key.loss⟩
private def occurredByBuilding : BuildingDamage := ⟨scopeOfTheBuilding,.separation "Fallender Dachteil",.propertyDamage,
  ⟨"Getrennt datierte Ablösung an L43",105,.yes⟩,harm.damage,.yes,.yes,.no,.yes,.yes⟩
private def keeper : BuildingUnderRight := ⟨⟨scopeOfTheBuilding,"Besitzer des Vordachs D37",105,.yes⟩,"Gesondertes Recht zu L43",.yes,.yes,.no⟩
private def buildingActor := LiabilityPosition.forWork keeper occurredByBuilding at150
private def exactAmount (amt : Datum Nat) (target : Nat) : Bool :=
  match amt with | .found value => value == target | _ => false
private def withOtherDamageOccurrence (event : Occurrence) : LiabilityPosition :=
  LiabilityPosition.ordinary (.right {harm with damage := event} injury ⟨key,.right .property,102,.no,.yes⟩) age16 at150
private def datesDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem an_independently_computed_equity_cap_controls_joint_liability_to_the_cent :
    exactAmount (equitable.amount at150) 3000 ∧
    (jointPart.jointAndSeveral responsibleSupervisor legallyCappedActor at150).established ∧
    (widerPart.jointAndSeveral responsibleSupervisor legallyCappedActor at150).established false ∧
    (currencyError.jointAndSeveral responsibleSupervisor legallyCappedActor at150).established false ∧
    openIssue (noAmount.jointAndSeveral responsibleSupervisor legallyCappedActor at150) ∧
    (jointPart.supervisorAlone responsibleSupervisor legallyCappedActor at150).established ∧
    (jointPart.actorAlone responsibleSupervisor legallyCappedActor at150).established false := by decide

theorem the_actual_causative_actor_and_the_independent_third_party_have_distinct_internal_routes :
    (jointPart.actorAlone responsibleSupervisor ordinaryActor at150).established ∧
    (jointPart.supervisorAlone responsibleSupervisor ordinaryActor at150).established false ∧
    (jointPart.thirdPartyAlone buildingActor ordinaryActor at150 .yes).established ∧
    (jointPart.thirdPartyAlone buildingActor ordinaryActor at150 .no).established false ∧
    (jointPart.jointAndSeveral ordinaryActor ordinaryActor at150).established false ∧
    ({jointPart with loss.position := "Gleichzeitig entstandener anderer Schaden"}.jointAndSeveral buildingActor ordinaryActor at150).established false := by decide

theorem zero_or_unidentified_quantified_scope_cannot_establish_joint_liability :
    ({jointPart with comparedShare := some ("EUR",0)}.jointAndSeveral responsibleSupervisor ordinaryActor at150).established false ∧
    ({jointPart with comparedShare := some ("",1)}.jointAndSeveral responsibleSupervisor ordinaryActor at150).established false ∧
    (noAmount.jointAndSeveral responsibleSupervisor ordinaryActor at150).established := by decide

theorem conflicting_dates_are_distinguished_from_two_distinct_events :
    datesDisputed (jointPart.jointAndSeveral responsibleSupervisor (withOtherDamageOccurrence {harm.damage with atTime := 109}) at150) ∧
    openIssue (jointPart.jointAndSeveral responsibleSupervisor (withOtherDamageOccurrence {harm.damage with atTime := 109}) at150) ∧
    (jointPart.jointAndSeveral responsibleSupervisor (withOtherDamageOccurrence {harm.damage with name := "Selbstständiger anderer Schadenseintritt"}) at150).established false := by decide

#print axioms conflicting_dates_are_distinguished_from_two_distinct_events
#print axioms an_independently_computed_equity_cap_controls_joint_liability_to_the_cent
#print axioms the_actual_causative_actor_and_the_independent_third_party_have_distinct_internal_routes
#print axioms zero_or_unidentified_quantified_scope_cannot_establish_joint_liability

end GermanLegalLean.Verification.IndependentTortMultipleDebtors
