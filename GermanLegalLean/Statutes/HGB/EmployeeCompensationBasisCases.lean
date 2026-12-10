import GermanLegalLean.Statutes.HGB.EmployeeCompensationBasis
import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases

namespace GermanLegalLean.HGB.EmployeeCompensationBasis
namespace Examples

open Std.Time
def core := EmployeeNoncompete.Examples.complete
def ordinary : Pay := ⟨50,25,30⟩
def higher : Pay := ⟨100,50,45⟩
def thirtySix : History := ⟨List.replicate 24 ordinary ++ List.replicate 12 higher,none,.yes⟩
def atEnd : Review :=
  ⟨core,.yes,date("2024-02-01"),date("2024-02-29"),thirtySix,⟨100,1⟩,900,⟨1000,1⟩⟩
def long := { atEnd with history := { thirtySix with newestFirst := thirtySix.newestFirst ++ [(⟨9000,9000,0⟩ : Pay)] } }
def before := { atEnd with asOf := date("2024-02-28") }
def noRight := { atEnd with entitlementForMonth := .no }
def overstates := { atEnd with claimedVariableMonthly := ⟨110,1⟩ }
def short := { atEnd with history := ⟨[ordinary],some ⟨⟨50,25,35⟩,1,2⟩,.yes⟩ }
def divideByThreeYears := { short with claimedVariableMonthly := ⟨150,36⟩ }
def expensesAdded := { atEnd with claimedTotalMonthly := ⟨1035,1⟩ }
def openRecord := { atEnd with history := { thirtySix with complete := .unknown } }

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem each_month_ends_on_its_own_calendar_day :
    atEnd.monthEndReached.established ∧ before.monthEndReached.established false ∧ noRight.monthEndReached.established false := by decide

theorem only_the_latest_thirty_six_months_count :
    atEnd.threeYearAverage.established ∧ long.threeYearAverage.established ∧ overstates.threeYearAverage.established false := by decide

theorem shorter_agreement_uses_actual_duration :
    short.shorterAverage.established ∧ divideByThreeYears.shorterAverage.established false ∧ short.threeYearAverage.established false := by decide

theorem expenses_do_not_raise_the_compensation_basis :
    atEnd.basisWithoutExpenses.established ∧ short.basisWithoutExpenses.established ∧ expensesAdded.basisWithoutExpenses.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-compensation-basis-" ++ id,description,[
    a.finding dueSource [dueSource] "Der gesetzliche Monatsendtermin der geschuldeten Rate ist erreicht" (r.monthEndReached),
    a.finding averageSource [averageSource] "Der variable Ansatz ist als Dreijahresdurchschnitt richtig" (r.threeYearAverage),
    a.finding shorterSource [shorterSource] "Der variable Ansatz ist für die kürzere Vertragsdauer richtig" (r.shorterAverage),
    a.finding expensesSource [expensesSource] "Die Vergleichsbasis lässt besonderen Auslagenersatz außer Ansatz" (r.basisWithoutExpenses)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "leap-month-end" "Der 29. Februar schließt den Bezugsmonat ab. Zwölf hohe und 24 niedrigere Bezüge ergeben den Dreijahresdurchschnitt." atEnd,
  row "older-earnings" "Vor den letzten drei Jahren fiel eine einmalig besonders hohe Provision an." long,
  row "before-month-end" "Am 28. Februar des Schaltjahrs ist das Monatsende noch nicht erreicht." before,
  row "no-entitlement" "Für den geprüften Monat besteht kein Entschädigungsanspruch." noRight,
  row "overstated-average" "Der angesetzte variable Monatsdurchschnitt liegt über den belegten Bezügen." overstates,
  row "recent-variation" "Die Vergütungsbestimmung galt einen vollen und einen halben Monat." short,
  row "wrong-divisor" "Eine erst seit anderthalb Monaten geltende Klausel wurde mit 36 Monaten angesetzt." divideByThreeYears,
  row "expenses-added" "Die Berechnung schlägt den durchschnittlichen besonderen Auslagenersatz der Vergütung zu." expensesAdded,
  row "history-open" "Die Vollständigkeit des Bezugsverlaufs ist ungeklärt." openRecord
]

end Examples

def package : BGB.Package :=
  ⟨"employee-compensation-basis","Fälligkeit und Bemessung der Karenzentschädigung nach § 74b HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCompensationBasis
