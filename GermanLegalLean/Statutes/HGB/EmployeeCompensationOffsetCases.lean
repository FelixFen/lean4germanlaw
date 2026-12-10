import GermanLegalLean.Statutes.HGB.EmployeeCompensationOffset
import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases

namespace GermanLegalLean.HGB.EmployeeCompensationOffset
namespace Examples

def core := EmployeeNoncompete.Examples.complete
def current (amount : Nat) (kind : Receipt) : Entry := ⟨"August",amount,kind⟩
def atLimit : Review :=
  ⟨core,"August",.yes,50,100,[current 60 .labourIncome],.yes,.no,.no,.free,.yes,core.relationship.operation.business.operator⟩
def above := { atLimit with earnings := [current 61 .labourIncome] }
def refused := { atLimit with earnings := [current 61 (.foregoneLabour .yes)] }
def noMalice := { atLimit with earnings := [current 61 (.foregoneLabour .no)] }
def different := { atLimit with earnings := [⟨"Juli",400,.labourIncome⟩,current 400 .otherIncome] }
def relocated := { above with movedHome := .yes, moveCompelledByCovenant := .yes }
def privateMove := { above with movedHome := .yes }
def prisoner := { above with custodyThroughoutPeriod := .serving }
def remand := { above with custodyThroughoutPeriod := .remand }
def stranger := { atLimit with requestingPerson := "Dritter" }
def noRequest := { atLimit with informationRequested := .no }
def unresolved := { atLimit with earnings := [current 61 (.foregoneLabour .disputed)] }

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem period_and_origin_limit_income :
    above.countsActual.established ∧ different.countsActual.established false ∧ different.appliesCredit.established false := by decide

theorem only_malicious_omission_counts :
    refused.countsOmission.established ∧ refused.appliesCredit.established ∧ noMalice.countsOmission.established false ∧ noMalice.appliesCredit.established false := by decide

theorem threshold_only_reduces_the_excess :
    atLimit.appliesCredit.established false ∧ above.appliesCredit.established ∧ above.creditTwentieths false 0 = 20 := by decide

theorem relocation_raises_only_the_compelled_threshold :
    relocated.forcedMove.established ∧ relocated.appliesCredit.established false ∧ privateMove.appliesCredit.established := by decide

theorem custody_bar_and_employer_request_are_separate :
    prisoner.custodyBar.established ∧ remand.custodyBar.established false ∧ atLimit.mustDisclose.established ∧ stranger.mustDisclose.established false ∧ noRequest.mustDisclose.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-compensation-offset-" ++ id,description,[
    a.finding workSource [workSource] "Ein tatsächlicher anderweitiger Arbeitserwerb zählt zur Rechengröße" (r.countsActual),
    a.finding omissionSource [omissionSource] "Ein böswillig unterlassener Erwerb zählt zur Rechengröße" (r.countsOmission),
    a.finding thresholdSource [thresholdSource] "Ein abzuziehender Betrag verbleibt nach der einschlägigen Anrechnungsgrenze" (r.appliesCredit),
    a.finding relocationSource [relocationSource] "Die Anrechnung erfolgt mit der erhöhten Grenze für erzwungenen Wohnsitzwechsel" (r.forcedMove),
    a.finding sentenceSource [sentenceSource] "Für die Dauer der Strafverbüßung ist der Entschädigungsanspruch gesperrt" (r.custodyBar),
    a.finding disclosureSource [disclosureSource] "Der Gehilfe schuldet dem Prinzipal Auskunft über die Höhe seines Erwerbs" (r.mustDisclose)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "exact-threshold" "Die Summe aus Entschädigung und Verdienst erreicht genau 110 Prozent." atLimit,
  row "excess-one" "Eine Einheit übersteigt den regulären Freibetrag." above,
  row "malicious" "Eine konkret bewertete Arbeitsmöglichkeit wurde böswillig ausgeschlagen." refused,
  row "without-malice" "Ohne Böswilligkeit ungenutzte Erwerbsmöglichkeiten erhöhen den Anrechnungsbetrag nicht." noMalice,
  row "other-period-and-capital" "Erwerb eines Vormonats und reiner Kapitalertrag bleiben außer Ansatz." different,
  row "compelled-move" "Das Verbot zwang zur Wohnsitzverlegung." relocated,
  row "private-move" "Die Gehilfin zog aus privaten Gründen um." privateMove,
  row "prison-sentence" "Die Gehilfin verbüßt während des abgegrenzten Zeitraums eine Freiheitsstrafe." prisoner,
  row "remand" "Die Gehilfin befindet sich in Untersuchungshaft." remand,
  row "third-party-request" "Ein Dritter verlangt Auskunft." stranger,
  row "no-request" "Der Prinzipal hat keine Auskunft verlangt." noRequest,
  row "malice-unresolved" "Ob die Gehilfin eine Erwerbsmöglichkeit böswillig ungenutzt ließ, ist streitig." unresolved
]

end Examples

def package : BGB.Package :=
  ⟨"employee-compensation-offset","Anrechnung anderweitigen Erwerbs nach § 74c HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCompensationOffset
