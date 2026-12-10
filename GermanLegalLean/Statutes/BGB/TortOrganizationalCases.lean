import GermanLegalLean.Statutes.BGB.TortFoundationsCases
import GermanLegalLean.Statutes.BGB.TortSupervisionRecovery

namespace GermanLegalLean.BGB.TortOrganizationalCases

open TortFoundationsCases (event asOf key harm injury negligence)
open TortFoundations TortSpecialGrounds TortAccountability TortOrganizationalLiability
open TortEquitableCompensation TortSupervisionRecovery

private def taskKey : DutyKey := ⟨key,"Geschäftsherrin Alma","Anvertraute Wartung J4",100⟩
private def task : AssignedTask := ⟨taskKey,"Wartung der konkret bezeichneten Anlage",
  event "Bestellung für die Anlage J4" 94,.yes,.yes,.yes⟩
private def careful : AssignmentCare := ⟨taskKey,.yes,⟨.yes,.yes⟩,⟨.no,.unknown⟩⟩
private def failedProcurement : AssignmentCare := {careful with equipment.requiredCareExercised := .no}
private def defaultExcuse : DueCareDefence := ⟨taskKey,.no⟩
private def delegated : ContractedOrganization := ⟨{taskKey with obliged := "Beauftragte Betreiberin"},taskKey,
  event "Vertragliche Beschaffung für die Anlage" 93,.procurement,.yes,.no⟩
private def delegatedExcuse : DueCareDefence := ⟨delegated.contractor,.no⟩

theorem deficiencies_in_necessary_procurement_and_the_contractors_own_role_are_separate :
    (task.applies harm asOf assignmentSource).established ∧
    (task.compensation failedProcurement defaultExcuse harm asOf).established ∧
    (task.compensation careful defaultExcuse harm asOf).established false ∧
    (task.compensation failedProcurement {defaultExcuse with identicalDamageWithProperCare := .yes} harm asOf).established false ∧
    (delegated.compensation task delegatedExcuse harm asOf).established ∧
    ({delegated with assumed := .selection,contract.atTime := 97}.compensation task delegatedExcuse harm asOf).established false ∧
    ({delegated with handledWithDueCare := .yes}.compensation task delegatedExcuse harm asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def supervisorKey : DutyKey := ⟨key,"Sorgeberechtigte Nia","Aufsicht über Vera",100⟩
private def supervision : SupervisionDuty := ⟨supervisorKey,.statutory "§ 1631 Abs. 1 BGB",.minorAge,.yes,.yes,.yes,.no⟩
private def noExcuse : DueCareDefence := ⟨supervisorKey,.no⟩
private def competentContractor : SupervisionDuty := {supervision with
  duty.obliged := "Aufseherin Kaja"
  basis := .contractual (event "Tatsächlich geschlossener Aufsichtsvertrag" 91)}
private def noContractExcuse : DueCareDefence := ⟨competentContractor.duty,.no⟩

private def poverty : EquitableClaim :=
  let ground : TortGround := .right harm injury negligence
  let age : MinorAssessment := ⟨key,100,.found 6,.establishedOtherwise .yes,.no⟩
  ⟨ground,⟨⟨key,100,.no,.no,.no⟩,.disproved .yes,age⟩,.yes,.found 10000,"EUR",
    ⟨key,asOf,"EUR",.unknown,.unknown,.unknown⟩,⟨key,asOf,"EUR",.found 9000,.yes⟩,
    ⟨key,asOf,"EUR",.found 10000,.found 1000,.found 1000,.yes⟩⟩

private def collect : SupervisionFile := ⟨[⟨supervision,noExcuse⟩],asOf,.yes,.yes,.found 6000,.no⟩
private def allExcused : SupervisionFile := {collect with
  positions := [⟨{supervision with actualSupervisionMetTheConcreteDuty := .yes},noExcuse⟩]
  obtainable := .found 0}
private def anotherRemains : SupervisionFile := {allExcused with
  positions := allExcused.positions ++ [⟨competentContractor,noContractExcuse⟩]
  obtainable := .found 6000}

theorem proper_supervision_or_unavoidability_each_excuse_the_individually_bound_obligation :
    (supervision.compensation noExcuse harm asOf).established ∧
    ({supervision with actualSupervisionMetTheConcreteDuty := .yes}.compensation noExcuse harm asOf).established false ∧
    (supervision.compensation {noExcuse with identicalDamageWithProperCare := .yes} harm asOf).established false ∧
    (competentContractor.compensation noContractExcuse harm asOf).established ∧
    (competentContractor.compensation noExcuse harm asOf).gaps.any (·.evidence == Evidence.unknown) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem recoverable_supervision_compensation_updates_equity_using_the_same_incident_and_all_supervisors :
    (poverty.withSupervisionFinding collect asOf).amount asOf = .found 4000 ∧
    (poverty.withSupervisionFinding allExcused asOf).amount asOf = .found 8000 ∧
    (poverty.withSupervisionFinding anotherRemains asOf).amount asOf = .found 4000 ∧
    (poverty.withSupervisionFinding {collect with aggregateCollectibleCoverageWithoutDoubleCountingWasExamined := .unknown}
      asOf).amount asOf = .unknown ∧
    (poverty.withSupervisionFinding {allExcused with obtainable := .found 6000} asOf).amount asOf = .disputed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

private def row (id desc : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-organization-" ++ id,desc,findings,some asOf,[],[]⟩

private def finding (id source subject label : String) (guard : Guard) : Branch String :=
  ⟨id,[source],subject,label,guard,some harm.conduct.atTime⟩

private def assignmentFindings (care : AssignmentCare) (unavoidable : DueCareDefence := defaultExcuse) : List (Branch String) := [
  finding "assignment-liability" assignmentSource taskKey.obliged "Für die widerrechtliche Schädigung in Ausführung der konkret übertragenen Verrichtung haftet der Geschäftsherr."
    (task.compensation care unavoidable harm asOf),
  finding "assignment-care" assignmentCareSource taskKey.obliged "Die tatsächlich gebotene Auswahl-, Beschaffungs- und Leitungssorgfalt ist festgestellt."
    (care.satisfied task),
  finding "assignment-unavoidable" assignmentUnavoidableSource taskKey.obliged "Der konkrete Schaden wäre auch bei der gebotenen Sorgfalt eingetreten."
    (unavoidable.unavoidable taskKey assignmentUnavoidableSource)]

private def organizationFinding (contract : ContractedOrganization) : Branch String :=
  finding "contracted-organization" contractedAssignmentSource contract.contractor.obliged
    "Die eigene vertraglich übernommene Sorgfaltsaufgabe trägt die entsprechende persönliche Haftung."
    (contract.compensation task delegatedExcuse harm asOf)

private def supervisionFindings (duty : SupervisionDuty) (unavoidable : DueCareDefence) : List (Branch String) := [
  finding "supervision" duty.source duty.duty.obliged "Aus der konkret zugeordneten Aufsichtspflicht folgt der Schadensersatzanspruch."
    (duty.compensation unavoidable harm asOf),
  finding "sufficient-supervision" supervisionCareSource duty.duty.obliged "Der Aufsichtspflicht ist in diesem Fall genügt worden."
    duty.properlyExercised,
  finding "supervision-unavoidable" supervisionUnavoidableSource duty.duty.obliged "Derselbe Schaden wäre bei gehöriger Aufsicht eingetreten."
    (unavoidable.unavoidable duty.duty supervisionUnavoidableSource)]

private def bridgeFinding (file : SupervisionFile) : Branch String :=
  ((poverty.withSupervisionFinding file asOf).consequence asOf).map (fun extent => match extent with
    | .found n => s!"Der Betrag nach Anwendung der tatsächlich erlangbaren Aufsichtsdeckung und der Billigkeitsgrenzen beträgt {n} Cent."
    | _ => "Derzeit ist der tatsächliche Umfang der Aufsichtsdeckung oder des Billigkeitsanspruchs offen.")

def package : Package := ⟨"tort-organizational-liability","Haftung aus Verrichtung und Aufsicht nach §§ 831–832 BGB",[
  row "required-equipment-care-failed" "Die gebotene Beschaffungssorgfalt ist widerlegt, obwohl die Auswahl ordnungsgemäß war."
    (assignmentFindings failedProcurement),
  row "organizational-care" "Die konkrete Geschäftsherrin hat bei allen ihr obliegenden Aufgaben die Sorgfalt eingehalten."
    (assignmentFindings careful),
  row "assignment-unavoidable" "Selbst bei gehöriger Auswahl und Beschaffung wäre derselbe Schaden eingetreten."
    (assignmentFindings failedProcurement {defaultExcuse with identicalDamageWithProperCare := .yes}),
  row "contractor" "Eine andere Person übernimmt die maßgebliche Beschaffungsaufgabe durch Vertrag und wahrt die Sorgfalt nicht."
    [organizationFinding delegated],
  row "contractor-careful" "Die vertraglich übernommene Beschaffung wurde mit der gebotenen Sorgfalt wahrgenommen."
    [organizationFinding {delegated with handledWithDueCare := .yes}],
  row "statutory-supervision" "Die konkrete gesetzliche Aufsichtspflicht besteht. Der Aufsicht wurde erwiesenermaßen nicht genügt."
    (supervisionFindings supervision noExcuse),
  row "supervisor-careful" "Die gesetzliche Aufsichtsperson genügte dem konkret geprüften Aufsichtsmaßstab."
    (supervisionFindings {supervision with actualSupervisionMetTheConcreteDuty := .yes} noExcuse),
  row "supervisor-unavoidable" "Die ordnungsgemäße Aufsicht hätte denselben konkret bezeichneten Schaden nicht verhindert."
    (supervisionFindings supervision {noExcuse with identicalDamageWithProperCare := .yes}),
  row "contractual-supervision" "Die Aufsicht beruht auf einem Vertrag und war im maßgeblichen Umfang wirksam übertragen."
    (supervisionFindings competentContractor noContractExcuse),
  row "contractual-supervision-foreign-proof" "Die Aufsicht ist vertraglich übernommen. Die vorgelegte Unvermeidbarkeitsakte betrifft eine andere Person."
    (supervisionFindings competentContractor noExcuse),
  row "partly-covered" "Von 100 Euro Schaden sind für denselben Vorgang 60 Euro aus der Aufsichtshaftung erlangbar."
    (supervisionFindings supervision noExcuse ++ [bridgeFinding collect]),
  row "other-supervisor-remains" "Eine Aufsichtsperson ist entlastet, eine weitere haftet für denselben Schaden. 60 Euro sind insgesamt erlangbar."
    (supervisionFindings competentContractor noContractExcuse ++ [bridgeFinding anotherRemains]),
  row "all-supervisors-excused" "Die einzige rechtlich einschlägige Aufsichtsperson hat die gebotene Aufsicht geführt."
    (supervisionFindings {supervision with actualSupervisionMetTheConcreteDuty := .yes} noExcuse ++ [bridgeFinding allExcused])
]⟩

end GermanLegalLean.BGB.TortOrganizationalCases
