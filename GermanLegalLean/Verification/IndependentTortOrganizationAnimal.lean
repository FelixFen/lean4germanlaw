import GermanLegalLean.Statutes.BGB.TortAccountability
import GermanLegalLean.Statutes.BGB.TortOrganizationalLiability
import GermanLegalLean.Statutes.BGB.TortAnimalLiability

namespace GermanLegalLean.Verification.IndependentTortOrganizationAnimal

open GermanLegalLean.BGB

open TortFoundations TortAccountability TortOrganizationalLiability TortAnimalLiability
open PerformanceBreach (Occurrence)

private def incidentHolder := "Verena Wuttke"
private def ward := "Paul Glaser"
private def victim := "Gunter Maier"
private def animalSupervisor := "Leon Anhalt"
private def occurred (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def actorAct := occurred "Bewirkte Handlung H72" 105
private def harmed := occurred "Konkreter Folgeschaden Z22" 120
private def key : IncidentKey := ⟨"Einheitliche Akte S33",actorAct.name,ward,victim,"Kausal bestätigter Sachschaden"⟩
private def damage : Harm := ⟨key,actorAct,harmed,.yes,.yes,.yes⟩
private def appointmentKey : DutyKey := ⟨key,incidentHolder,"Auftrag B31",105⟩
private def assignment : AssignedTask :=
  ⟨appointmentKey,"Konkrete Arbeit im überlassenen Lager",occurred "Übernahme der Verrichtung A15" 82,.yes,.yes,.yes⟩
private def sufficientSelection : AssignmentCare :=
  ⟨appointmentKey,.yes,⟨.no,.unknown⟩,⟨.yes,.yes⟩⟩
private def deficientSelection := {sufficientSelection with selectedWithDueCare := .no}
private def avoidable : DueCareDefence := ⟨appointmentKey,.no⟩
private def inescapable := {avoidable with identicalDamageWithProperCare := .yes}
private def contractedSelection : ContractedOrganization :=
  ⟨⟨key,"Friedrich Otto","Gesonderte Auswahl B22",105⟩,appointmentKey,occurred "Werkbezogen geschlossener Vertrag B35" 73,.selection,.yes,.no⟩

private def superDuty : SupervisionDuty :=
  ⟨⟨key,incidentHolder,"Aufsicht A72 zur tatsächlichen Tat",105⟩,.statutory "In diesem Fall geprüfte gesetzliche Aufgabe",.minorAge,.yes,.yes,.yes,.no⟩
private def properButNotInTime : SupervisionDuty :=
  {superDuty with basis := .contractual (occurred "Mit Ablauf der Tat erst geschlossener Vertrag" 108),actualSupervisionMetTheConcreteDuty := .yes}
private def superDutyAvoidable : DueCareDefence := ⟨superDuty.duty,.no⟩
private def legallyUnderSeven : MinorAssessment := ⟨key,105,.found 6,.unknown,.unknown⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem different_organizational_duties_and_unavoidability_are_matched_to_the_exact_appointment :
    (assignment.applies damage 145 assignmentSource).established ∧
    ({assignment with lossWasCausedInExecutionOfThisTask := .no}.compensation deficientSelection avoidable damage 145).established false ∧
    (assignment.compensation deficientSelection avoidable damage 145).established ∧
    (assignment.compensation sufficientSelection avoidable damage 145).established false ∧
    (assignment.compensation deficientSelection inescapable damage 145).established false ∧
    openIssue (assignment.compensation {sufficientSelection with equipment.thisDutyWasRequired := .unknown} avoidable damage 145) ∧
    (contractedSelection.compensation assignment ⟨contractedSelection.contractor,.no⟩ damage 145).established ∧
    ({contractedSelection with contract.atTime := 86}.compensation assignment ⟨contractedSelection.contractor,.no⟩ damage 145).established false :=
  by decide

theorem the_supervised_persons_own_incapacity_does_not_cancel_a_separate_supervision_claim :
    (legallyUnderSeven.excludes damage 145).established ∧
    (superDuty.compensation superDutyAvoidable damage 145).established ∧
    ({superDuty with actualSupervisionMetTheConcreteDuty := .yes}.compensation superDutyAvoidable damage 145).established false ∧
    ({superDuty with actualSupervisionMetTheConcreteDuty := .no}.compensation {superDutyAvoidable with identicalDamageWithProperCare := .yes} damage 145).established false ∧
    (properButNotInTime.applies damage 145).established false ∧
    openIssue (({superDuty with duty.atConduct := 104}).applies damage 145) :=
  by decide

private def animalAct := occurred "Dokumentiertes Verhalten des Tieres K44" 78
private def animalLoss := occurred "Tatsächliche Beschädigung des Gegenstands L27" 82
private def animalKey : AnimalDamageKey := ⟨"Tierfall U80","Das Tier F119",victim,.damageToProperty,"Beschädigte Sache B33",animalAct.name⟩
private def animal : AnimalDamage := ⟨animalKey,animalAct,animalLoss,.yes,.yes,.yes⟩
private def keeper : Keeper := ⟨⟨animalKey,incidentHolder,78⟩,.yes⟩
private def professionalUse : DomesticUse := ⟨keeper.role,.yes,.yes,.unknown,.unknown⟩
private def solelyDisprovedProfession := {professionalUse with intendedToServeTheKeepersOccupation := .no}
private def lawfulCare : AnimalCare := ⟨keeper.role,.yes,.no⟩
private def supervisor : AnimalSupervisor :=
  ⟨⟨animalKey,animalSupervisor,78⟩,keeper.role,occurred "Vertraglich übernommene Aufsicht V31" 73,.yes,.yes⟩
private def correctSupervisor := AnimalCare.mk supervisor.role .yes .no
private def deficientSupervisor := AnimalCare.mk supervisor.role .no .no

theorem other_domestic_purposes_and_the_supervisors_own_defence_remain_separate :
    (keeper.compensation animal professionalUse lawfulCare 125).established false ∧
    openIssue (keeper.compensation animal solelyDisprovedProfession lawfulCare 125) ∧
    (keeper.compensation animal {solelyDisprovedProfession with intendedToServeTheKeepersEmployment := .yes} lawfulCare 125).established false ∧
    (keeper.compensation animal {solelyDisprovedProfession with intendedToServeTheKeepersEmployment := .no,intendedToServeTheKeepersSubsistence := .no} lawfulCare 125).established ∧
    (supervisor.compensation keeper animal correctSupervisor 125).established false ∧
    (supervisor.compensation keeper animal deficientSupervisor 125).established :=
  by decide

private def keeperInjured : AnimalDamage := {animal with key.injured := incidentHolder}
private def involvedKeeper : Keeper := {keeper with role.damage := keeperInjured.key}
private def involvedSupervisor : AnimalSupervisor := {
  supervisor with
  forKeeper := involvedKeeper.role
  role.damage := keeperInjured.key
  injuredIsThirdPartyForThisContractualSupervision := .unknown
}
private def defendantCare : AnimalCare := {deficientSupervisor with role := involvedSupervisor.role}

theorem where_the_keeper_is_injured_the_status_of_keeper_and_the_statutory_third_party_question_are_distinct :
    (involvedKeeper.applies keeperInjured caretakerSource).established ∧
    openIssue (involvedSupervisor.compensation involvedKeeper keeperInjured defendantCare 125) ∧
    ({involvedSupervisor with injuredIsThirdPartyForThisContractualSupervision := .yes}.compensation involvedKeeper keeperInjured defendantCare 125).established ∧
    ({involvedSupervisor with injuredIsThirdPartyForThisContractualSupervision := .no}.compensation involvedKeeper keeperInjured defendantCare 125).established false :=
  by decide

#print axioms different_organizational_duties_and_unavoidability_are_matched_to_the_exact_appointment
#print axioms the_supervised_persons_own_incapacity_does_not_cancel_a_separate_supervision_claim
#print axioms other_domestic_purposes_and_the_supervisors_own_defence_remain_separate
#print axioms where_the_keeper_is_injured_the_status_of_keeper_and_the_statutory_third_party_question_are_distinct

end GermanLegalLean.Verification.IndependentTortOrganizationAnimal
