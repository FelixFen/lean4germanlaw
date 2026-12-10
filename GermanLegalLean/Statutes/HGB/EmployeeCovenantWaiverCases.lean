import GermanLegalLean.Statutes.HGB.EmployeeCovenantWaiver
import GermanLegalLean.Statutes.HGB.ProcurationGrantCases
namespace GermanLegalLean.HGB.EmployeeCovenantWaiver

namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def relationship : CommercialEmployeeTerms.Relationship :=
  ⟨ProcurationGrant.Examples.direct.operation,.ordinary,"Eva Brandt",.yes,.yes,.yes⟩
def waiver : Review :=
  ⟨relationship,⟨date("2027-03-16"),0⟩,relationship.operation.business.operator,relationship.employee,
    .yes,.yes,.yes,.occurred ⟨date("2026-03-15"),4000⟩,.occurred ⟨date("2026-05-01"),0⟩,.yes⟩
def anniversary := { waiver with asOf := ⟨date("2027-03-15"),86399⟩ }
def afterEnd := { waiver with received := .occurred ⟨date("2026-05-01"),0⟩ }
def oral := { waiver with writtenForm := .no }
def unknownReceipt := { waiver with received := .unknown }
def differentEmployee := { waiver with employee := "Max Krug" }
def noPay := { waiver with underlyingPayObligation := .no }
def leapWaiver := { waiver with
  received := .occurred ⟨date("2024-02-29"),0⟩
  serviceEnds := .absent
  asOf := ⟨date("2025-03-01"),0⟩ }

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem waiver_must_reach_correct_employee_before_service_ends :
    waiver.waiverEffective.established ∧ afterEnd.waiverEffective.established false ∧
    oral.waiverEffective.established false ∧ differentEmployee.waiverEffective.established false ∧
    !(unknownReceipt.waiverEffective.established || unknownReceipt.waiverEffective.established false) := by decide

theorem compensation_release_follows_expiry_of_full_calendar_year :
    anniversary.waiverEffective.established ∧ anniversary.releasedFromCompensation.established false ∧
    waiver.releasedFromCompensation.established ∧ leapWaiver.releasedFromCompensation.established ∧
    noPay.releasedFromCompensation.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-covenant-waiver-" ++ id,details,[
    a.finding waiverSource [waiverSource] "Der Verzicht des Prinzipals auf das bezeichnete Verbot ist wirksam" (r.waiverEffective),
    a.finding releaseSource [releaseSource] "Der Verzicht befreit ab dem Prüfzeitpunkt von der Entschädigungspflicht" (r.releasedFromCompensation)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "waiver" "Ein schriftlicher Verzicht geht der Gehilfin vor Vertragsende zu. Das folgende Kalenderjahr ist abgelaufen." waiver,
  row "anniversary" "Am Ende des Jahrestags besteht die Nachlauffrist noch." anniversary,
  row "late" "Die Erklärung geht genau bei Beendigung des Dienstverhältnisses zu." afterEnd,
  row "oral" "Die Erklärung wahrt die Schriftform nicht." oral,
  row "receipt-open" "Der Zugang ist noch ungeklärt." unknownReceipt,
  row "wrong-person" "Die Erklärung bezeichnet eine andere Person." differentEmployee,
  row "no-pay" "Eine zugrunde liegende Entschädigungspflicht fehlt." noPay,
  row "leap-year" "Auf den Zugang am 29. Februar folgt das Fristende am 28. Februar des Folgejahres." leapWaiver
]

end Examples

def package : BGB.Package :=
  ⟨"employee-covenant-waiver","Verzicht auf das Wettbewerbsverbot nach § 75a HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCovenantWaiver
