import GermanLegalLean.Statutes.HGB.EmployeeCompetitionRemedies
import GermanLegalLean.Statutes.HGB.EmployeeCompetitionCases

namespace GermanLegalLean.HGB.EmployeeCompetitionRemedies
namespace Examples

def occurrence (d : BGB.Deadlines.Date) : BGB.AvoidanceGrounds.Observation := .occurred ⟨d,0⟩
def holidays : BGB.Deadlines.Holidays := [
  ⟨date("2021-04-30"),"Berlin",.no⟩, ⟨date("2026-02-02"),"Berlin",.no⟩]
def own : Review := ⟨EmployeeCompetition.Examples.own,.transaction,.yes,.yes,.no,.no,
  occurrence date("2021-01-31"),occurrence date("2021-01-31"),.absent,⟨date("2021-04-30"),0⟩,"Berlin",holidays⟩
def damages : Review := { own with election := .damages }
def noLoss : Review := { damages with causedLoss := .no }
def noFault : Review := { damages with attributableFault := .no }
def paid : Review := { own with competition := EmployeeCompetition.Examples.third, remunerationReceived := .yes }
def unpaid : Review := { paid with remunerationReceived := .no, remunerationOutstanding := .yes }
def wages : Review := { paid with competition := EmployeeCompetition.Examples.employedRival }
def consent : Review := { paid with competition := EmployeeCompetition.Examples.approved }
def shortEnded : Review := { own with asOf := ⟨date("2021-05-01"),0⟩ }
def constructive : Review := { shortEnded with actualKnowledge := .absent, knowledgeWithoutGrossNegligence := own.actualKnowledge }
def outerLast : Review := { own with actualKnowledge := .absent, asOf := ⟨date("2026-02-02"),0⟩ }
def outerEnded : Review := { outerLast with asOf := ⟨date("2026-02-03"),0⟩ }
def unclear : Review := { shortEnded with actualKnowledge := .disputed, remunerationReceived := .unknown }
def foreignOpen : Review := { paid with remunerationReceived := .unknown, remunerationOutstanding := .disputed }
def openBreach : Review := { damages with competition := { damages.competition with competitiveDanger := .disputed } }
def calendarOpen : Review := { outerEnded with holidays := [] }

theorem damages_and_entry_follow_different_elections : damages.damages.established ∧ own.damages.established false ∧
    damages.entry.established false ∧ own.entry.established ∧ noFault.damages.established false ∧
    noLoss.damages.established false := by decide

theorem account_and_payment_determine_the_transfer : paid.handOver.established ∧ unpaid.assign.established ∧
    paid.assign.established false ∧ unpaid.handOver.established false ∧ paid.entry.established false ∧
    wages.handOver.established false ∧ consent.handOver.established false := by decide

set_option maxRecDepth 8192 in
theorem knowledge_and_absolute_periods_end_after_the_last_full_day : own.shortExpired.established false ∧ shortEnded.shortExpired.established ∧
    constructive.shortExpired.established ∧ outerLast.longExpired.established false ∧ outerEnded.longExpired.established ∧
    outerEnded.shortExpired.established false ∧ outerEnded.ordinaryPeriodExpired.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.competition.relationship.employee,r.asOf,r.competition.relationship.operation.pinnedVersionApplies⟩
  ⟨"hgb-employee-competition-remedies-" ++ id,details,[
    a.finding damageSource [damageSource] "Der Prinzipal kann den verursachten Schaden ersetzt verlangen" r.damages,
    a.finding entrySource [entrySource] "Das Eigengeschäft kann für Rechnung des Prinzipals gelten" r.entry,
    a.finding paySource [paySource] "Die bezogene Vergütung ist herauszugeben" r.handOver,
    a.finding assignmentSource [assignmentSource] "Der ausstehende Vergütungsanspruch ist abzutreten" r.assign,
    a.finding shortSource [shortSource] "Die reguläre kenntnisbezogene Dreimonatsfrist ist verstrichen" r.shortExpired,
    a.finding longSource [longSource] "Die reguläre kenntnisunabhängige Fünfjahresfrist ist verstrichen" r.longExpired],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "own" "Der Prinzipal wählt Eintritt in das Eigengeschäft." own,
  row "damages" "Der schuldhafte Verstoß hat einen nachgewiesenen Schaden verursacht." damages,
  row "no-loss" "Trotz Pflichtverletzung fehlt ein kausaler Vermögensschaden." noLoss,
  row "no-fault" "Der Gehilfe hat den Verstoß nicht zu vertreten." noFault,
  row "paid" "Die Vergütung aus dem Fremdgeschäft ist eingegangen." paid,
  row "unpaid" "Die Vergütung aus dem Fremdgeschäft steht aus." unpaid,
  row "rival-wages" "Der Konkurrent zahlt Arbeitslohn ohne Bezug zu einem bestimmten Drittgeschäft." wages,
  row "consent" "Der Prinzipal hatte das Fremdgeschäft vorab gebilligt." consent,
  row "three-months" "Nach dem gekürzten Monatsende ist die Dreimonatsfrist abgelaufen." shortEnded,
  row "gross-negligence" "Der Prinzipal hätte den Abschluss ohne grobe Fahrlässigkeit erfahren." constructive,
  row "saturday" "Das Ende der Fünfjahresfrist fällt auf einen Samstag. Montag ist der letzte Tag." outerLast,
  row "outer-limit" "Am Dienstag ist die Frist auch ohne Kenntnis abgelaufen." outerEnded,
  row "unclear-knowledge" "Der Kenntniszeitpunkt ist umstritten." unclear,
  row "unclear-payment" "Zufluss und Forderungsbestand sind ungeklärt." foreignOpen,
  row "unclear-breach" "Die Gefährdung der Wettbewerbsinteressen ist streitig." openBreach,
  row "unclear-calendar" "Die örtliche Feiertagslage fehlt." calendarOpen
]

end Examples

def package : BGB.Package := ⟨"employee-competition-remedies","Rechtsfolgen unerlaubter Konkurrenz nach § 61 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCompetitionRemedies
