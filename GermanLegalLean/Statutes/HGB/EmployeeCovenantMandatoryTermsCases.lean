import GermanLegalLean.Statutes.HGB.EmployeeCovenantMandatoryTerms
import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases
namespace GermanLegalLean.HGB.EmployeeCovenantMandatoryTerms

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def adverse : Review :=
  ⟨EmployeeNoncompete.Examples.complete,EmployeeNoncompete.Examples.relationship.operation.business.operator,
    .yes,"74",.lowerEntitlement 30000 20000,.none,.no⟩
def equalTerms := { adverse with departure := .lowerEntitlement 30000 30000 }
def favorable := { adverse with departure := .lowerEntitlement 30000 35000 }
def duration := { adverse with provision := "74a", departure := .longerRestraint 24 30 }
def unknownEffect := { adverse with departure := .other .yes .unknown }
def foreignProvision := { adverse with provision := "89b" }
def offset := { equalTerms with device := .offset 10000, aimsAtAvoidingMinimum := .yes }
def otherDevice := { equalTerms with device := .other "Rückzahlungsabrede", aimsAtAvoidingMinimum := .yes }
def lawfulOffset := { offset with aimsAtAvoidingMinimum := .no }
def unknownPurpose := { offset with aimsAtAvoidingMinimum := .unknown }
def worker := { adverse with claimant := adverse.covenant.relationship.employee }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem adverse_term_bound_to_protected_provision_and_invoking_party :
    adverse.cannotInvokeDeparture.established ∧ duration.cannotInvoke.established ∧
    equalTerms.cannotInvoke.established false ∧ favorable.cannotInvoke.established false ∧
    foreignProvision.cannotInvokeDeparture.established false ∧ worker.cannotInvoke.established false ∧
    !(unknownEffect.cannotInvoke.established || unknownEffect.cannotInvoke.established false) := by decide

theorem evasion_turns_on_purpose_for_either_kind_of_device :
    offset.cannotInvokeEvasion.established ∧ otherDevice.cannotInvokeEvasion.established ∧
    lawfulOffset.cannotInvokeEvasion.established false ∧
    !(unknownPurpose.cannotInvoke.established || unknownPurpose.cannotInvoke.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-covenant-mandatory-terms-" ++ id,details,[
    a.finding departureSource [departureSource] "Der Prinzipal kann sich auf die nachteilige Abweichung nicht berufen" (r.cannotInvokeDeparture),
    a.finding evasionSource [evasionSource] "Der Prinzipal kann sich auf die bezweckte Umgehung des Mindestmaßes nicht berufen" (r.cannotInvokeEvasion)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "lower" "Die Klausel senkt die jährliche Karenzentschädigung unter den gesetzlichen Betrag." adverse,
  row "longer" "Die Bindung dauert dreißig statt der zulässigen vierundzwanzig Monate." duration,
  row "equal" "Beide Vergleichswerte sind gleich." equalTerms,
  row "favorable" "Die Vereinbarung erhöht die Entschädigung." favorable,
  row "different-law" "Die Abweichung betrifft eine Vorschrift außerhalb des Normenbereichs." foreignProvision,
  row "worker" "Der Gehilfe beruft sich auf die Abrede." worker,
  row "unknown-disadvantage" "Die Auswirkung einer anderen Abweichung ist offen." unknownEffect,
  row "offset" "Ein Teil der nominell ausreichenden Zahlung soll durch eine Verrechnung abgeschöpft werden." offset,
  row "other-device" "Eine Rückzahlungsklausel bezweckt die Umgehung des Mindestbetrags." otherDevice,
  row "lawful-offset" "Die Verrechnung hat einen festgestellten anderen Zweck." lawfulOffset,
  row "purpose-open" "Der Zweck einer Verrechnung ist ungeklärt." unknownPurpose
]

end Examples

def package : BGB.Package :=
  ⟨"employee-covenant-mandatory-terms","Einseitig zwingende Wettbewerbsregeln nach § 75d HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCovenantMandatoryTerms
