import GermanLegalLean.Statutes.HGB.EmployeeSalaryDate
import GermanLegalLean.Statutes.HGB.EmployeeCompetitionCases

namespace GermanLegalLean.HGB.EmployeeSalaryDate
namespace Examples

def feb : Review := ⟨EmployeeCompetition.Examples.employee,.salary,.yes,date("2024-02-02"),date("2024-02-29"),
  .none,"Berlin",[⟨date("2024-02-29"),"Berlin",.no⟩,⟨date("2024-02-27"),"Berlin",.no⟩]⟩
def before : Review := { feb with assessmentDay := date("2024-02-28") }
def deferred : Review := { feb with agreement := .fixed date("2024-03-15") }
def early : Review := { before with agreement := .fixed date("2024-02-27") }
def equalDay : Review := { feb with agreement := .fixed date("2024-02-29") }
def weekend : Review := { feb with
  salaryMonth := date("2024-03-01")
  assessmentDay := date("2024-04-01")
  holidays := [⟨date("2024-04-01"),"Berlin",.yes⟩,⟨date("2024-04-02"),"Berlin",.no⟩] }
def workingDay : Review := { weekend with assessmentDay := date("2024-04-02") }
def holidayMissing : Review := { weekend with holidays := [] }
def termUnknown : Review := { before with agreement := .disputed }
def commission : Review := { deferred with item := .commission }
def noSalary : Review := { deferred with entitledForMonth := .no }

set_option maxRecDepth 8192 in
theorem month_end_and_local_holidays_control_the_payment_day : feb.lastCalendarDay = date("2024-02-29") ∧ before.due.established false ∧
    feb.due.established ∧ weekend.due.established false ∧ workingDay.due.established ∧
    workingDay.statutoryDay = some date("2024-04-02") := by decide

set_option maxRecDepth 8192 in
theorem a_later_term_cannot_postpone_salary_but_an_earlier_term_can_accelerate_it : deferred.invalidLaterAgreement.established ∧ deferred.due.established ∧
    early.invalidLaterAgreement.established false ∧ early.due.established ∧ equalDay.invalidLaterAgreement.established false ∧
    commission.invalidLaterAgreement.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.relationship.employee,⟨r.assessmentDay,0⟩,r.relationship.operation.pinnedVersionApplies⟩
  ⟨"hgb-employee-salary-date-" ++ id,details,[
    a.finding paymentSource [paymentSource] "Das zustehende Monatsgehalt ist zur Zahlung fällig" r.due,
    a.finding invalidSource [invalidSource] "Die vertragliche Verschiebung des Gehaltstermins ist nichtig" r.invalidLaterAgreement],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "leap-month" "Im Schaltjahr endet der Gehaltsmonat am 29. Februar." feb,
  row "prior-day" "Am Vortag fehlt eine frühere Abrede." before,
  row "deferral" "Die Parteien vereinbaren den 15. des Folgemonats." deferred,
  row "early" "Ein früherer Werktag ist vereinbart und erreicht." early,
  row "equal-date" "Die Abrede bestätigt den gesetzlichen Termin." equalDay,
  row "weekend-holiday" "Der März endet an einem Sonntag, der folgende Montag ist Feiertag." weekend,
  row "next-working-day" "Am Dienstag ist der verschobene Zahlungstag erreicht." workingDay,
  row "holiday-open" "Der örtliche Feiertagsbefund fehlt." holidayMissing,
  row "disputed-agreement" "Vor Monatsende ist eine frühere Zahlungsabrede streitig." termUnknown,
  row "commission" "Die geprüfte Position ist ausschließlich eine Provision." commission,
  row "no-entitlement" "Für den angegebenen Monat steht kein Gehalt zu." noSalary
]

end Examples

def package : BGB.Package := ⟨"employee-salary-date","Monatlicher Gehaltstermin nach § 64 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeSalaryDate
