import GermanLegalLean.Statutes.BGB.TortSupervisionRecovery
import GermanLegalLean.Statutes.BGB.TortOrganizationalLiability
import GermanLegalLean.Statutes.BGB.TortAnimalLiability

namespace GermanLegalLean.Verification.IndependentTortSupervisionBridge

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

open TortSupervisionRecovery TortEquitableCompensation
open TortSpecialGrounds (TortGround)
open Obligations (Datum)

private def afterCare := {superDuty with actualSupervisionMetTheConcreteDuty := .yes}
private def anotherDutyKey : DutyKey := {superDuty.duty with obliged := "Tobias Herbert",assignedDuty := "Vertraglich erkannte unabhängige weitere Aufsicht"}
private def secondSupervisor : SupervisionDuty :=
  {superDuty with duty := anotherDutyKey, basis := .contractual (occurred "Wirksamer zweiter Aufsichtsvertrag" 96)}
private def secondDefence : DueCareDefence := ⟨anotherDutyKey,.no⟩
private def bothExamined : SupervisionFile :=
  ⟨[⟨afterCare,superDutyAvoidable⟩,⟨secondSupervisor,secondDefence⟩],145,.yes,.yes,.found 5000,.no⟩
private def onlyWellPerforming := {bothExamined with positions := [⟨afterCare,superDutyAvoidable⟩]}
private def amountUnknown (amount : Datum Nat) : Bool :=
  match amount with | .unknown => true | _ => false
private def amountDisputed (amount : Datum Nat) : Bool :=
  match amount with | .disputed => true | _ => false
private def property : RightInjury := ⟨key,.property,occurred "Festgestellte Verletzung des Eigentums" 107,.yes,.yes,.yes,.yes,.yes⟩
private def ownSituation : Accountability :=
  ⟨⟨key,105,.no,.no,.no⟩,.disproved .yes,legallyUnderSeven⟩
private def equity : EquitableClaim :=
  ⟨.right damage property ⟨key,.right .property,105,.no,.no⟩,ownSituation,.yes,.found 10000,"EUR",
    ⟨key,145,"EUR",.unknown,.unknown,.unknown⟩,⟨key,145,"EUR",.found 10000,.yes⟩,
    ⟨key,145,"EUR",.found 15000,.found 3000,.found 2000,.yes⟩⟩
private def moneyIs (amount : Datum Nat) (expected : Nat) : Bool :=
  match amount with | .found value => value == expected | _ => false

theorem systemic_supervisory_coverage_is_not_decided_by_the_order_of_the_examined_supervisors :
    (afterCare.compensation superDutyAvoidable damage 145).established false ∧
    (secondSupervisor.compensation secondDefence damage 145).established ∧
    moneyIs ((bothExamined.recovery damage "EUR" 145).obtainableForThisDamage) 5000 ∧
    moneyIs (({bothExamined with positions := bothExamined.positions.reverse}.recovery damage "EUR" 145).obtainableForThisDamage) 5000 ∧
    moneyIs ((EquitableClaim.withSupervisionFinding equity bothExamined 145).amount 145) 5000 ∧
    amountDisputed ((onlyWellPerforming.recovery damage "EUR" 145).obtainableForThisDamage) ∧
    moneyIs (({onlyWellPerforming with obtainable := .unknown}.recovery damage "EUR" 145).obtainableForThisDamage) 0 ∧
    amountUnknown (({onlyWellPerforming with theRelevantSupervisoryClaimsWereFullyExamined := .unknown}.recovery damage "EUR" 145).obtainableForThisDamage) ∧
    amountUnknown (({bothExamined with date := 144}.recovery damage "EUR" 145).obtainableForThisDamage) :=
  by decide

#print axioms systemic_supervisory_coverage_is_not_decided_by_the_order_of_the_examined_supervisors

end GermanLegalLean.Verification.IndependentTortSupervisionBridge
