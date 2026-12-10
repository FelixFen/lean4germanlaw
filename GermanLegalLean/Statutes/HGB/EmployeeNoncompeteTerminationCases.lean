import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteTermination
import GermanLegalLean.Statutes.HGB.EmployeeCompensationBasisCases

namespace GermanLegalLean.HGB.EmployeeNoncompeteTermination
namespace Examples

open BGB (Stamp)
open BGB.AvoidanceGrounds (Moment)
open BGB.ServiceContracts (ServiceRef)
open BGB.ExtraordinaryServiceTermination (TerminationReview ForCause)
open Std.Time

def covenant := EmployeeNoncompete.Examples.complete
def basis : EmployeeCompensationBasis.Review :=
  { EmployeeCompensationBasis.Examples.atEnd with asOf := date("2027-03-31"), monthOfPayment := date("2027-03-01") }
def dates (day : PlainDate) (second : Fin 86400 := 0) : Moment := ⟨day,second⟩
def atNotice := dates date("2027-01-29") 36000
def nextDay := dates date("2027-01-30") 36000
def caseTime := dates date("2027-04-05")
def place := "Berlin"
def ref : ServiceRef :=
  ⟨"Arbeitsvertrag Einkauf",covenant.relationship.employee,covenant.relationship.operation.business.operator,"Kaufmännischer Einkauf"⟩
def paper : BGB.Form.Facts := {declarations := .single EmployeeNoncompete.Examples.signed}
def receivedNotice (fromEmployer : Bool) : TerminationReview :=
  let (sender,recipient) := if fromEmployer then (ref.recipient,ref.provider) else (ref.provider,ref.recipient)
  ⟨⟨⟨ref,caseTime,.occurred (dates date("2025-01-02")),.yes,.yes,.yes⟩,.employment .yes⟩,
    ⟨ref,"Kündigung N1",sender,recipient,.occurred atNotice,
      some (.assessed ⟨"Kündigung N1",recipient,Stamp.known (atNotice.tick?.getD 0),.yes⟩),
      .termination,paper,.yes⟩,atNotice,.yes,.yes⟩
def reasoned (n : TerminationReview) : ForCause :=
  let ground := "Schwere arbeitsvertragliche Pflichtverletzung"
  ⟨n,⟨n.key,ground,.occurred (dates date("2027-01-23")),.yes,.yes,.yes,.yes,
    .ordinaryNoticeEnds (dates date("2027-03-01")) .yes⟩,
    ⟨n.key,ground,n.notice.sender,.occurred (dates date("2027-01-24")),.yes,.yes,place,.yes,[]⟩⟩
def resignation (fromEmployer : Bool) : Election :=
  let (sender,recipient) := if fromEmployer then (ref.recipient,ref.provider) else (ref.provider,ref.recipient)
  ⟨sender,recipient,paper,.yes,.occurred nextDay,place,[⟨date("2027-03-01"),place,.no⟩]⟩
def noOffer : FullOffer := ⟨.absent,.no,.no,.no,.no,[]⟩
def fullTerms : FullOffer := ⟨.occurred atNotice,.yes,.yes,.yes,.yes,[⟨12000,12000⟩]⟩
def employeeExit : Review :=
  ⟨basis,reasoned (receivedNotice false),.yes,.yes,.yes,ref.recipient,.no,resignation false,noOffer⟩
def shortMonth :=
  { employeeExit with election := { employeeExit.election with received := .occurred (dates date("2027-03-01") 86399) } }
def late :=
  { shortMonth with election := { shortMonth.election with received := .occurred (dates date("2027-03-02")) } }
def openCalendar := { shortMonth with election := { shortMonth.election with holidays := [] } }
def withoutBreach := { employeeExit with breachCausedTermination := .no }
def ordinary : Review :=
  { employeeExit with notice := reasoned (receivedNotice true), extraordinary := .no, breachCausedTermination := .no }
def personal := { ordinary with significantPersonalReasonForDismissal := .yes }
def noForm := { ordinary with election := { ordinary.election with declaration := covenant.form } }
def full := { ordinary with offer := fullTerms }
def short := { full with offer := { fullTerms with periods := [⟨12000,11999⟩] } }
def afterNotice := { full with offer := { fullTerms with received := .occurred nextDay } }
def openCause := { ordinary with significantPersonalReasonForDismissal := .unknown }
def employerExit :=
  { ordinary with
    extraordinary := .yes, breachCausedTermination := .yes, breachingPerson := ref.provider,
    significantPersonalReasonForDismissal := .yes, election := resignation true }
def noElection := { employerExit with election := { employerExit.election with received := .absent } }

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem employment_ends_for_the_other_partys_breach :
    employeeExit.employeeTerminates.established ∧ withoutBreach.employeeTerminates.established false ∧ employerExit.employeeTerminates.established false := by decide

theorem correct_party_elects_in_writing_within_the_calendar_month :
    employeeExit.employeeRelease.established ∧ shortMonth.employeeRelease.established ∧ late.employeeRelease.established false ∧ !openCalendar.employeeRelease.established ∧ !(openCalendar.employeeRelease.established false) := by decide

theorem employer_dismissal_can_allow_employee_election :
    ordinary.releaseAfterDismissal.established ∧ personal.personalException.established ∧ ordinary.personalException.established false ∧ personal.releaseAfterDismissal.established false ∧ noForm.releaseAfterDismissal.established false := by decide

theorem full_offer_is_contemporaneous_and_covers_all_benefits :
    full.fullOffer.established ∧ full.section74bApplies.established ∧ full.paymentCalculatedUnder74b.established ∧ full.releaseAfterDismissal.established false ∧ short.fullOffer.established false ∧ afterNotice.section74bApplies.established false := by decide

theorem employers_election_is_separate_from_termination :
    employerExit.employerRelease.established ∧ noElection.employerRelease.established false ∧ ordinary.employerRelease.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-noncompete-termination-" ++ id,description,[
    a.finding employeeSource [employeeSource] "Die Gehilfin hat nach § 626 BGB wegen der Pflichtverletzung des Prinzipals gekündigt" (r.employeeTerminates),
    a.finding electionSource [electionSource] "Das Wettbewerbsverbot wird nach der Kündigung der Gehilfin durch ihre Lossagung unwirksam" (r.employeeRelease),
    a.finding dismissalSource [dismissalSource] "Die Gehilfin löst das Verbot nach Arbeitgeberkündigung durch ihre Lossagung" (r.releaseAfterDismissal),
    a.finding causeSource [causeSource] "Ein erheblicher Anlass in der Person der Gehilfin schließt ihre Lossagung nach Absatz 2 aus" (r.personalException),
    a.finding fullSource [fullSource] "Das bei Kündigung abgegebene volle Leistungsangebot schließt die Lossagung nach Absatz 2 aus" (r.fullOffer),
    a.finding basisSource [basisSource] "Die Regeln des § 74b sind auf die zugesagten vollen Leistungen entsprechend anzuwenden" (r.section74bApplies),
    a.finding employerSource [employerSource] "Bei außerordentlicher Kündigung wegen des Vertragsverstoßes der Gehilfin löst die fristgerechte Lossagung das Verbot" (r.employerRelease),
    a.finding "actual-calculation-under-section-74b" [basisSource, fullSource] "Fälligkeit und Berechnung der geprüften vollen Leistung entsprechen § 74b" (r.paymentCalculatedUnder74b)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "employee-notice" "Die Gehilfin kündigt fristlos wegen einer schweren Pflichtverletzung des Prinzipals und erklärt schriftlich die Lossagung." employeeExit,
  row "month-last-workday" "Auf die Kündigung am 29. Januar folgt im Februar ein Monatsende am Sonntag. Die Erklärung geht am Montag ein." shortMonth,
  row "outside-month" "Die Erklärung geht erst am Dienstag nach dem verlängerten Fristende ein." late,
  row "calendar-open" "Für den Montag fehlt der örtliche Feiertagsbefund." openCalendar,
  row "another-reason" "Die Kündigung beruht nicht auf der bezeichneten Pflichtverletzung." withoutBreach,
  row "ordinary-dismissal" "Der Prinzipal kündigt. Es gibt weder einen erheblichen persönlichen Anlass noch eine volle Leistungszusage." ordinary,
  row "personal-reason" "Die Kündigung hat einen erheblichen Anlass in der Person der Gehilfin." personal,
  row "wrong-form" "Die Akte enthält eine Vertragsurkunde beider Parteien anstelle der einseitigen Lossagung." noForm,
  row "full-offer" "Der Prinzipal verspricht bei Ausspruch der Kündigung die vollen letzten Vertragsleistungen für die ganze Karenz." full,
  row "partial-offer" "Die bindende Zusage unterschreitet die vollen letzten Vertragsleistungen um eine Einheit." short,
  row "late-offer" "Die Zusage erreicht die Gehilfin erst am Tag nach der Kündigung." afterNotice,
  row "personal-reason-open" "Der erhebliche Anlass in der Person der Gehilfin ist ungeklärt." openCause,
  row "employer-election" "Der Prinzipal kündigt wirksam außerordentlich wegen eines Vertragsverstoßes der Gehilfin und erklärt schriftlich die Lossagung." employerExit,
  row "employer-no-election" "Nach derselben wirksamen Kündigung geht keine Lossagung zu." noElection
]

end Examples

def package : BGB.Package :=
  ⟨"employee-noncompete-termination","Lossagung bei Kündigung nach § 75 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeNoncompeteTermination
