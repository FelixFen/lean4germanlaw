import GermanLegalLean.Statutes.HGB.Commission385
import GermanLegalLean.Statutes.HGB.Commission384Cases

namespace GermanLegalLean.HGB.Commission385
namespace Examples

def deviation : Deviation := ⟨Commission384.Examples.execution,.yes,.yes,.no,.absent,.no,.no,.no,.yes,.yes⟩
def dangerousDelay : Deviation := { deviation with dangerInWaiting := .yes, reasonableToAssumePrincipalWouldApprove := .yes }
def noticeTime : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-06-01"),0⟩
def afterWaiting : Deviation :=
  { deviation with
    reasonableToAssumePrincipalWouldApprove := .yes
    divergenceNotified := noticeTime
    principalDecisionAwaited := .yes }
def noWaiting : Deviation := { afterWaiting with principalDecisionAwaited := .no }
def noLoss : Deviation := { deviation with lossFromDeviation := .no }
def noFault : Deviation := { deviation with attributableFault := .no }
def onlyPrice : Deviation := { deviation with priceDeviationOnly := .yes }
def approvalDisputed : Deviation := { dangerousDelay with reasonableToAssumePrincipalWouldApprove := .disputed }
def noInstruction : Deviation := { deviation with applicableInstruction := .no }

theorem loss_from_unexcused_instruction_breach_requires_causation_and_fault :
    deviation.liable.established ∧ noLoss.liable.established false ∧ noFault.liable.established false ∧
    dangerousDelay.liable.established false := by decide

theorem nonprice_deviation_can_be_rejected_without_proven_loss :
    deviation.mayRejectForNonpriceDeviation.established ∧ noLoss.mayRejectForNonpriceDeviation.established ∧
    onlyPrice.mayRejectForNonpriceDeviation.established false ∧ noInstruction.mayRejectForNonpriceDeviation.established false := by decide

theorem section_665_allows_waiting_or_proven_danger_with_expected_approval :
    dangerousDelay.authorisedUnder665.established ∧ afterWaiting.authorisedUnder665.established ∧
    noWaiting.authorisedUnder665.established false ∧
    !(approvalDisputed.authorisedUnder665.established || approvalDisputed.authorisedUnder665.established false) := by decide

private def row (id description : String) (d : Deviation) : BGB.PackageCase :=
  let a := d.execution.commission.assessment
  ⟨"hgb-commission-385-" ++ id,description,[
    a.finding damagesSource [damagesSource] "Die nicht gerechtfertigte Weisungsverletzung begründet einen Schadensersatzanspruch" (d.liable),
    a.finding rejectionSource [rejectionSource] "Der Kommittent braucht das nicht preisbedingt weisungswidrige Geschäft nicht für seine Rechnung gelten zu lassen" (d.mayRejectForNonpriceDeviation),
    a.finding departureSource [departureSource] "Die Abweichung ist unter § 665 BGB erlaubt" (d.authorisedUnder665)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "unauthorised" "Der Kommissionär weicht ohne Erlaubnis von einer Weisung über die Lieferart ab und verursacht schuldhaft einen Schaden." deviation,
  row "danger" "Ein Aufschub wäre gefährlich und die Billigung durfte angenommen werden." dangerousDelay,
  row "notice-and-waiting" "Der Kommissionär zeigt die beabsichtigte Abweichung an und wartet die Entschließung ab." afterWaiting,
  row "no-waiting" "Die Abweichung wird zwar angekündigt, aber ohne Gefahr vorzeitig ausgeführt." noWaiting,
  row "no-loss" "Die Weisungsverletzung verursacht keinen Schaden." noLoss,
  row "no-fault" "Der Weisungsverstoß ist nach den konkreten Umständen nicht zu vertreten." noFault,
  row "price-limit-only" "Ausschließlich ein Höchst- oder Mindestpreis wird missachtet." onlyPrice,
  row "approval-disputed" "Ob der Kommissionär eine Billigung annehmen durfte, ist streitig." approvalDisputed,
  row "no-governing-instruction" "Eine wirksame Weisung für dieses Geschäft ist ausgeschlossen." noInstruction
]

end Examples

def package : BGB.Package := ⟨"commission-385","Weisungsverletzung und erlaubte Abweichung nach § 385 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission385
