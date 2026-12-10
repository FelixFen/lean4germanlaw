import GermanLegalLean.Statutes.BGB.ExecutorCertificates
import GermanLegalLean.Verification.IndependentInheritanceCertificateReliance

namespace GermanLegalLean.Verification.IndependentExecutorCertificate

open GermanLegalLean GermanLegalLean.BGB
open ExecutorCertificates
open InheritanceAcceptance (Observed)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorAssumption (AppointmentRef)
open InheritanceCertificates (Certificate DecisionStatus)
open GermanLegalLean.Verification.IndependentInheritanceCertificateReliance (estate event transaction life)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def executorContext : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨estate.caseId,"G bestätigte eine Anordnung im Testament N",estate.asOf,.yes⟩,"Testament N",estate.decedent,.at 52⟩,
    estate.estate,"Vollstreckung zur Verwaltung der Nachlassuhr",100,.at 100,.yes,estate.probateCourt,.yes⟩

def acceptance : TestamentaryExecutorAppointment.Acceptance := ⟨executorContext.key,"Anton","Ernennung A",.at 113,.yes⟩

def officeAtApplication : OfficeState := ⟨executorContext,acceptance,120,.yes⟩

def application : Application := ⟨estate,officeAtApplication,"Anton","Zeugnisantrag Anton",
  event "Antrag auf Zeugnis von Ernennung A eingegangen" 120,.yes,.yes⟩

def order : InheritanceCertificates.IssuanceDecision := ⟨estate.estate,estate.probateCourt,application.applicationId,
  event "Zeugnisbeschluss erlassen" 145,.yes,.yes,.common .yes⟩

def certificate : Certificate := ⟨estate,"Zeugnis E-A",event "Zeugnis über A erteilt" 156,"Anton",
  .executor ⟨"Anton",officeAtApplication.ref⟩,.estate,[],.yes,.yes⟩

def issuance : Issuance := ⟨application,certificate,order,.yes,some {officeAtApplication with atTime := certificate.issued.atTime}⟩

def ended (c : Certificate) (o : AppointmentRef) (t : Tick) : Termination :=
  ⟨c.key,⟨o,"Anton",.otherThanRevocation,event "Kündigung dieser genauen Ernennung" t,.yes⟩⟩

def currentCertificate (c : Certificate) (o : AppointmentRef) : OfficeCertificate :=
  ⟨c,life c,.noEndForThisAppointment c.key o estate.asOf .yes⟩

def endedCertificate (c : Certificate) (o : AppointmentRef) (t : Tick) : OfficeCertificate :=
  ⟨c,life c,.ended (ended c o t)⟩

def secondAppointment : AppointmentRef := {officeAtApplication.ref with id := "Ernennung B im gleichen Nachlass"}

def relianceFor (office : OfficeCertificate) : Reliance :=
  let key := office.certificate.key
  ⟨office,transaction,⟨key,transaction.key,[]⟩,⟨key,transaction.key,.no,.noneKnownAfterExamination .yes⟩,.yes⟩

theorem rule_follows_the_exact_appointment_and_two_time_views :
    issuance.application.eligible.established = true ∧ issuance.readyAndIssued.established = true ∧
    ((endedCertificate certificate officeAtApplication.ref 410).available 405).established = true ∧
    ((endedCertificate certificate officeAtApplication.ref 410).available 420).established false = true ∧
    (endedCertificate certificate officeAtApplication.ref 410).termination.established = true ∧
    (relianceFor (endedCertificate certificate officeAtApplication.ref 410)).protected.established false = true ∧
    (relianceFor (endedCertificate certificate secondAppointment 410)).protected.established = false ∧
    (relianceFor (currentCertificate certificate officeAtApplication.ref)).protected.established = true := by decide +kernel

def endedBeforeIssuance : OfficeCertificate := endedCertificate certificate officeAtApplication.ref 140

def cannotIssue : Issuance :=
  let old := {officeAtApplication with atTime := certificate.issued.atTime,stillHoldsThisOfficeAtTime := .no}
  {issuance with officeAtIssue := some old}

theorem lawful_issuance_requires_the_same_office_to_continue_at_that_date :
    ((ended certificate officeAtApplication.ref 140).endsOffice certificate 156).established = true ∧
    cannotIssue.application.eligible.established = true ∧ cannotIssue.readyAndIssued.established false = true ∧
    ({issuance with officeAtIssue := none}).readyAndIssued.established = false ∧
    (endedBeforeIssuance.available 156).established false = true := by decide +kernel

def foreignAppointment : AppointmentRef := {officeAtApplication.ref with key := {officeAtApplication.ref.key with
  estate := "Anderer Nachlass",caseId := "Andere Akte",testator := "Ellen"}}

def conflictingDocument : Certificate := {certificate with contents := .executor ⟨"Anton",foreignAppointment⟩}

def conflictingCertificate := currentCertificate conflictingDocument foreignAppointment

theorem a_document_with_a_foreign_appointment_cannot_legitimate_the_actor_for_this_estate :
    conflictingDocument.estate.decedent = "Nora" ∧ foreignAppointment.key.testator = "Ellen" ∧
    (conflictingCertificate.available transaction.transaction.atTime).established = false ∧
    (relianceFor conflictingCertificate).protected.established = false := by decide +kernel

#print axioms rule_follows_the_exact_appointment_and_two_time_views
#print axioms lawful_issuance_requires_the_same_office_to_continue_at_that_date
#print axioms a_document_with_a_foreign_appointment_cannot_legitimate_the_actor_for_this_estate

end GermanLegalLean.Verification.IndependentExecutorCertificate
