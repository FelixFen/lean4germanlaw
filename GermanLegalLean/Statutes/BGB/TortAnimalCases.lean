import GermanLegalLean.Statutes.BGB.TortFoundationsCases
import GermanLegalLean.Statutes.BGB.TortAnimalLiability

namespace GermanLegalLean.BGB.TortAnimalCases

open TortFoundationsCases (event asOf)
open TortAnimalLiability

private def injury : AnimalDamageKey := ⟨"Schadensvorgang Tier H2","Hund H2","Jule",.damageToProperty,
  "Beschädigter Gegenstand der Jule","Tatsächliches Verhalten Hund H2"⟩
private def damage : AnimalDamage := ⟨injury,event injury.occurrence 101,event "Schaden am Gegenstand H2" 106,.yes,.yes,.yes⟩
private def keeper : Keeper := ⟨⟨injury,"Halterin Ina",101⟩,.yes⟩
private def privateUse : DomesticUse := ⟨keeper.role,.yes,.no,.no,.no⟩
private def businessUse : DomesticUse := ⟨keeper.role,.yes,.no,.yes,.unknown⟩
private def unclearUse : DomesticUse := ⟨keeper.role,.yes,.no,.unknown,.unknown⟩
private def diligent : AnimalCare := ⟨keeper.role,.yes,.no⟩
private def inadequate : AnimalCare := ⟨keeper.role,.no,.no⟩
private def supervisor : AnimalSupervisor := ⟨⟨injury,"Vertragliche Aufseherin Kaja",101⟩,keeper.role,
  event "Aufsichtsvertrag zum Hund H2" 91,.yes,.yes⟩
private def supervisorCare : AnimalCare := ⟨supervisor.role,.no,.no⟩
private def victimKeeperDamage := {damage with key.injured := keeper.role.byPerson}
private def victimKeeper := {keeper with role.damage := victimKeeperDamage.key}
private def victimSupervisor := {supervisor with
  role.damage := victimKeeperDamage.key
  forKeeper := victimKeeper.role
  injuredIsThirdPartyForThisContractualSupervision := .unknown}
private def victimSupervisorCare := {supervisorCare with role := victimSupervisor.role}

private def openGuard (guard : Guard) : Bool := !guard.established && !guard.established false

theorem the_keeper_exception_depends_on_its_actual_domestic_purpose_and_an_independent_defence :
    (keeper.compensation damage privateUse diligent asOf).established ∧
    (keeper.privileged damage businessUse diligent).established ∧
    (keeper.compensation damage businessUse diligent asOf).established false ∧
    (keeper.compensation damage businessUse inadequate asOf).established ∧
    (keeper.privileged damage businessUse {inadequate with identicalLossDespiteProperCare := .yes}).established ∧
    openGuard (keeper.compensation damage unclearUse diligent asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_supervisor_has_an_independent_contract_and_an_individual_defence :
    (supervisor.compensation keeper damage supervisorCare asOf).established ∧
    (supervisor.compensation keeper damage {supervisorCare with concreteDutyOfCareWasSatisfied := .yes} asOf).established false ∧
    (supervisor.compensation keeper damage {supervisorCare with identicalLossDespiteProperCare := .yes} asOf).established false ∧
    ({supervisor with contract.atTime := 104}.compensation keeper damage supervisorCare asOf).established false ∧
    (victimKeeper.applies victimKeeperDamage caretakerSource).established ∧
    openGuard (victimSupervisor.compensation victimKeeper victimKeeperDamage victimSupervisorCare asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id desc : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-animal-" ++ id,desc,findings,some asOf,[],[]⟩

private def finding (id source who label : String) (guard : Guard) : Branch String :=
  ⟨id,[source],who,label,guard,some damage.animalAct.atTime⟩

private def keeperFindings (use : DomesticUse) (care : AnimalCare) : List (Branch String) := [
  finding "keeper-liable" keeperSource keeper.role.byPerson "Die Tierhalterin haftet für den konkret verursachten Schaden."
    (keeper.compensation damage use care asOf),
  finding "keeper-privilege" keeperPrivilegeSource keeper.role.byPerson "Der besondere Zweck und ein konkret begründeter Entlastungsweg schließen die Halterhaftung aus."
    (keeper.privileged damage use care)]

private def supervisorFindings (taking : AnimalSupervisor) (care : AnimalCare) : List (Branch String) := [
  finding "contractual-supervisor" caretakerSource taking.role.byPerson "Die vertragliche Aufseherin haftet für den gesetzlichen Schadentyp."
    (taking.compensation keeper damage care asOf),
  finding "supervisor-care" caretakerCareSource taking.role.byPerson "Die gebotene Sorgfalt bei der konkreten Aufsicht ist festgestellt."
    (care.diligence taking.role caretakerCareSource),
  finding "supervisor-unavoidable" caretakerUnavoidableSource taking.role.byPerson "Der konkrete Schaden wäre auch bei der gebotenen Aufsicht eingetreten."
    (care.unavoidable taking.role caretakerUnavoidableSource)]

def package : Package := ⟨"tort-animal-liability","Haftung von Tierhalter und Tieraufseher nach §§ 833–834 BGB",[
  row "private-domestic" "Der privat gehaltene Hund verursacht einen konkreten Sachschaden. Die Halterin hat sorgfältig beaufsichtigt."
    (keeperFindings privateUse diligent),
  row "business-and-care" "Der Hund dient nachweislich der Erwerbstätigkeit. Die Aufsicht entsprach der erforderlichen Sorgfalt."
    (keeperFindings businessUse diligent),
  row "business-without-care" "Beim Erwerbtier genügte die konkrete Beaufsichtigung nicht. Der Schaden wäre bei gebotener Sorgfalt vermeidbar gewesen."
    (keeperFindings businessUse inadequate),
  row "business-unavoidable" "Der Hund dient der Erwerbstätigkeit. Der konkrete Schaden wäre auch bei sorgfältiger Aufsicht eingetreten."
    (keeperFindings businessUse {inadequate with identicalLossDespiteProperCare := .yes}),
  row "business-use-open" "Der Berufszweck ist widerlegt. Erwerbs- und Unterhaltszweck sind offen. Die Aufsicht war sorgfältig."
    (keeperFindings unclearUse diligent),
  row "supervisor-unexcused" "Die vertragliche Aufseherin hat das Tier nicht mit der gebotenen Sorgfalt beaufsichtigt."
    (keeperFindings businessUse diligent ++ supervisorFindings supervisor supervisorCare),
  row "supervisor-diligent" "Die vertragliche Aufseherin hat die für den konkreten Schaden maßgebliche Sorgfalt eingehalten."
    (supervisorFindings supervisor {supervisorCare with concreteDutyOfCareWasSatisfied := .yes}),
  row "supervisor-unavoidable" "Der Schaden wäre trotz gehöriger Aufsicht auch bei der Aufseherin entstanden."
    (supervisorFindings supervisor {supervisorCare with identicalLossDespiteProperCare := .yes}),
  row "supervision-contract-too-late" "Der Vertrag zur Aufsicht wurde erst nach dem schadensursächlichen Tierverhalten abgeschlossen."
    (supervisorFindings {supervisor with contract.atTime := 104} supervisorCare),
  row "keeper-victim-open" "Die Halterin wurde selbst geschädigt. Ihre Einordnung im Verhältnis zur vertraglichen Aufseherin bleibt offen."
    [finding "supervisor" caretakerSource victimSupervisor.role.byPerson "Die geschädigte Person ist vom konkreten Schutz der Aufsicht erfasst."
      (victimSupervisor.compensation victimKeeper victimKeeperDamage victimSupervisorCare asOf)]
]⟩

end GermanLegalLean.BGB.TortAnimalCases
