import GermanLegalLean.Statutes.HGB.EmployeeCovenantPenalty

namespace GermanLegalLean.HGB.EmployeeCovenantPenalty

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

open BGB.EarnestAndContractualPenalty
open BGB.PerformanceBreach.Examples (absentRecord recorded)

def violation : Penalty.Enforcement := { BGB.EarnestAndContractualPenalty.Examples.omissionCase with
  demands := recorded BGB.EarnestAndContractualPenalty.Examples.claimPenalty
  damages := some BGB.EarnestAndContractualPenalty.Examples.damages }

def ordinary : Review :=
  ⟨⟨violation.clause.key.beneficiary,⟨date("2026-03-16"),0⟩,.yes⟩,
    violation.clause.key.liable,.yes,violation.clause.key.duty,.yes,.no,
    { BGB.EarnestAndContractualPenalty.Examples.reduction with enforcement := violation }⟩

def unpaidNoElection := { ordinary with reduction := { ordinary.reduction with
  enforcement := { violation with demands := absentRecord } } }
def unviolated := { ordinary with reduction := { ordinary.reduction with
  enforcement := { violation with breach := { violation.breach with prohibited := absentRecord } } } }
def paid := { ordinary with reduction := { ordinary.reduction with
  payments := recorded BGB.EarnestAndContractualPenalty.Examples.fullPayment } }
def historic := { unpaidNoElection with independentBindingBasis := .yes }
def basisOpen := { ordinary with independentBindingBasis := .unknown }
def differentDuty := { ordinary with covenantDuty := "Anderer Vertrag" }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem ordinary_penalty_election_and_damage_depend_on_violation :
    ordinary.penaltyInstead.established ∧ ordinary.performanceExcludedByElection.established ∧
    unpaidNoElection.performanceExcludedByElection.established false ∧ unviolated.penaltyInstead.established false ∧
    (ordinary.damageRule "penalty-minimum-damage").established ∧
    (ordinary.damageRule "further-damage-remains-claimable").established := by decide

theorem application_and_payment_change_reduction :
    ordinary.reductionAvailable.established ∧ paid.reductionAvailable.established false ∧ differentDuty.reductionAvailable.established false := by decide

theorem exception_leaves_only_forfeited_penalty :
    historic.specialPenaltyOnly.established ∧ historic.specialBasis.established ∧
    (historic.damageRule "further-damage-remains-claimable").established false ∧
    ordinary.specialBasis.established false ∧
    !(basisOpen.specialBasis.established || basisOpen.specialBasis.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-covenant-penalty-" ++ id,details,[
    a.finding electionSource [electionSource] "Die verwirkte Strafe kann anstelle der Erfüllung verlangt werden" (r.penaltyInstead),
    a.finding reductionSource [reductionSource] "Die Voraussetzungen der gerichtlichen Herabsetzung liegen vor" (r.reductionAvailable),
    a.finding specialSource [specialSource] "Beim entschädigungsunabhängig verbindlichen Verbot ist allein die verwirkte Strafe forderbar" (r.specialPenaltyOnly),
    a.finding exclusionSource [exclusionSource] "Erfüllung und weiterer Schadensersatz sind nach Absatz 2 ausgeschlossen" (r.specialBasis)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary" "Der Gehilfe verstößt gegen die gesicherte Unterlassung. Der Prinzipal verlangt die Strafe und weist weiteren Schaden nach." ordinary,
  row "no-election" "Die Strafe ist verwirkt, der Prinzipal hat sie noch nicht verlangt." unpaidNoElection,
  row "no-violation" "Die vollständig geprüfte Vorgangsliste weist keine Zuwiderhandlung aus." unviolated,
  row "paid" "Die Strafe ist vor der gerichtlichen Entscheidung vollständig entrichtet." paid,
  row "special" "Eine eigenständig nachgewiesene entschädigungsunabhängige Bindung wird bedingt geprüft." historic,
  row "basis-open" "Die behauptete Sondergrundlage ist ungeklärt." basisOpen,
  row "wrong-duty" "Das Versprechen sichert eine andere Pflicht." differentDuty
]

end Examples

def package : BGB.Package :=
  ⟨"employee-covenant-penalty","Vertragsstrafe beim Wettbewerbsverbot nach § 75c HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCovenantPenalty
