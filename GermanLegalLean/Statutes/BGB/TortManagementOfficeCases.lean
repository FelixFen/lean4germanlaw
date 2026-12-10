import GermanLegalLean.Statutes.BGB.TortManagementOffice
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.TortManagementOfficeCases

open TortFoundations TortSpecialGrounds TortAccountability
open TortFoundationsCases (key harm injury negligence event asOf)
open OfficialDutyLiability (OfficialClaim EntrustedPublicOffice)
open TortMultipleDebtors (JointExposure LiabilityPosition)
open TortManagementOffice

private def officerKey : IncidentKey := {key with conductId := "Amtspflichtverletzung J4", responsible := "Elif"}
private def office : OfficialClaim :=
  ⟨⟨officerKey,event officerKey.conductId 95,harm.damage,.yes,.unknown,.yes⟩,
    ⟨officerKey,"Aufsicht für Geschäftsführung J4","Pflicht gegenüber dem Geschäftsherrn",95,.yes,.yes,.yes,.yes⟩,
    ⟨officerKey,"Pflicht gegenüber dem Geschäftsherrn",95,.yes,.no⟩,⟨officerKey,asOf,.unknown⟩,
    ⟨officerKey,"Pflicht gegenüber dem Geschäftsherrn",.otherOfficeAct .yes⟩,
    ⟨officerKey,"Pflicht gegenüber dem Geschäftsherrn","Geprüfter Straftatbestand",.unknown⟩,
    ⟨officerKey,asOf,[],.yes⟩⟩
private def publicAccount : EntrustedPublicOffice :=
  ⟨officerKey,officerKey.responsible,office.duty.office,"Stadt West",95,.yes,.yes⟩
private def liableOffice : ExternalOfficialDebtor := .publicCarrier publicAccount .yes
private def ordinary : LiabilityPosition :=
  .ordinary (.right harm injury negligence)
    ⟨⟨key,100,.no,.no,.no⟩,.disproved .yes,⟨key,100,.found 36,.establishedOtherwise .yes,.yes⟩⟩ asOf
private def common : JointExposure := ⟨.fromHarm harm,harm.damage,none,.yes⟩
private def appointment : ManagementOfficeDuty :=
  ⟨officerKey,office.duty.relevantDuty,.appointment,"Verwaltung am Hof J4",key.responsible,key.injured,95,.yes,.yes,none⟩
private def supervision : ManagementOfficeDuty := {appointment with duty := .supervision}
private def approval : ManagementOfficeDuty :=
  {appointment with duty := .assent "Rechtsgeschäft LG4", approvalOfThisLegalTransaction := some ("Rechtsgeschäft LG4",.yes)}

private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem management_duties_allocate_internal_responsibility_to_the_same_causative_manager :
    (appointment.managerAlone common office liableOffice ordinary asOf).established ∧
    (supervision.managerAlone common office liableOffice ordinary asOf).established ∧
    (approval.managerAlone common office liableOffice ordinary asOf).established ∧
    isOpen ({approval with duty := .assent "Anderes Rechtsgeschäft"}.managerAlone common office liableOffice ordinary asOf) ∧
    isOpen (approval.managerAlone common office (.publicCarrier publicAccount .unknown) ordinary asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (duty : ManagementOfficeDuty) (position : LiabilityPosition) : PackageCase :=
  ⟨"tort-management-office-" ++ id,description,[
    ⟨"manager-alone",[duty.duty.source],position.debtor,"Im Innenverhältnis trägt der konkret verantwortliche Geschäftsführer die gemeinsame Last allein.",
      duty.managerAlone common office liableOffice position asOf,some harm.damage.atTime⟩
  ],some asOf,[],[]⟩

def package : Package := ⟨"tort-management-office","Interne Ausgleichung bei Amtspflichtverletzung nach § 841 BGB",[
  row "appointment" "Die konkret verletzte Amtspflicht betraf die Bestellung von Vera zur Geschäftsführung. Beide Haftungsgründe betreffen dieselbe Reparatur."
    appointment ordinary,
  row "supervision" "Die konkret verletzte Amtspflicht betraf die Aufsicht über dieselbe Geschäftsführung."
    supervision ordinary,
  row "approval" "Die Amtspflicht betraf die Mitwirkung durch Genehmigung des bezeichneten Rechtsgeschäfts dieser Geschäftsführung."
    approval ordinary,
  row "other-approval" "Der Nachweis der Mitwirkungspflicht bezeichnet ein anderes Rechtsgeschäft."
    {approval with duty := .assent "Anderes Rechtsgeschäft"} ordinary,
  row "different-loss" "Der eigene Ersatzgrund der Geschäftsführerin betrifft eine andere Schadensposition."
    appointment {ordinary with loss.position := "Andere Reparaturposition"}
]⟩

end GermanLegalLean.BGB.TortManagementOfficeCases
