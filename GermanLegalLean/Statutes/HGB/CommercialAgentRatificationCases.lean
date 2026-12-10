import GermanLegalLean.Statutes.HGB.CommercialAgentRatification

namespace GermanLegalLean.HGB.CommercialAgentRatification.Examples

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

def baseReview : Review := ⟨⟨"Geschäft mit der Abnehmerin",⟨date("2026-03-20"),0⟩,.yes⟩,.intermediary,
  .occurred ⟨date("2026-03-01"),0⟩,.yes,.no,.no,.occurred ⟨date("2026-03-02"),0⟩,
  .agent,.yes,.yes,.yes,.absent,.yes,.counterparty,.yes⟩
def concluding := { baseReview with mandate := .concluding, informer := .counterparty }
def informed := { baseReview with thirdKnowsDefect := .yes }
def otherPerson := { baseReview with mandate := .outsider }
def empowered := { concluding with authorityForDeal := .yes }
def ownName := { baseReview with inPrincipalName := .no }
def hearsay := { baseReview with informer := .bystander }
def incomplete := { baseReview with reportsEssentialTerms := .no }
def beforeDeal := { baseReview with notice := .occurred ⟨date("2026-02-28"),0⟩ }
def rejected := { baseReview with rejection := .occurred ⟨date("2026-03-02"),1⟩ }
def agentOnly := { rejected with rejectionRecipient := .agent }
def late := { rejected with rejectionWithoutCulpableDelay := .no }
def pending := { baseReview with promptResponsePeriodElapsed := .no }
def unknownNotice := { baseReview with notice := .unknown }
def disputedRejection := { baseReview with rejection := .disputed }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem roles_and_ratification :
    baseReview.intermediaryApproved.established ∧ concluding.concludingApproved.established ∧ empowered.concludingApproved.established false ∧ pending.intermediaryApproved.established false ∧ otherPerson.intermediaryApproved.established false := by decide

theorem knowledge_at_transaction :
    baseReview.protectedThird.established ∧ informed.protectedThird.established false ∧ ownName.protectedThird.established false := by decide

theorem complete_notice_required :
    concluding.qualifyingNotification.established ∧ incomplete.qualifyingNotification.established false ∧ hearsay.qualifyingNotification.established false ∧ beforeDeal.qualifyingNotification.established false ∧ !(unknownNotice.qualifyingNotification.established || unknownNotice.qualifyingNotification.established false) := by decide

theorem rejection_has_addressee :
    rejected.timelyRejection.established ∧ agentOnly.timelyRejection.established false ∧ late.timelyRejection.established false ∧ !(disputedRejection.timelyRejection.established || disputedRejection.timelyRejection.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agent-ratification-" ++ id,details,[
    r.assessment.finding intermediarySource [intermediarySource] "Der Abschluss des Vermittlungsvertreters gilt als genehmigt" r.intermediaryApproved,
    r.assessment.finding knowledgeSource [knowledgeSource] "Der Dritte ist beim vollmachtlosen Vertretergeschäft gutgläubig im Sinne dieser Norm" r.protectedThird,
    r.assessment.finding noticeSource [noticeSource] "Eine den Reaktionszeitraum auslösende Unterrichtung ist erfolgt" r.qualifyingNotification,
    r.assessment.finding rejectionSource [rejectionSource] "Der Unternehmer hat gegenüber dem Dritten unverzüglich abgelehnt" r.timelyRejection,
    r.assessment.finding concludingSource [concludingSource] "Auch der Abschluss des insoweit unbefugten Abschlussvertreters gilt als genehmigt" r.concludingApproved],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "baseReview" "Der reine Vermittler meldet einen vollmachtlosen Abschluss vollständig. Der Unternehmer schweigt über die Reaktionszeit hinaus." baseReview,
  row "concluding" "Ein Abschlussvertreter überschreitet seine Vollmacht. Die Kundin unterrichtet den Unternehmer vollständig." concluding,
  row "informed" "Die Kundin weiß bei Abschluss vom Vollmachtsmangel." informed,
  row "otherPerson" "Ein außenstehender Dritter gibt sich als Vertreter aus." otherPerson,
  row "empowered" "Das Geschäft liegt innerhalb der erteilten Abschlussvollmacht." empowered,
  row "ownName" "Der Vertreter kontrahiert im eigenen Namen." ownName,
  row "hearsay" "Eine unbeteiligte Person trägt dem Unternehmer die Einzelheiten zu." hearsay,
  row "incomplete" "Die Nachricht verschweigt wesentliche Vertragsbedingungen." incomplete,
  row "beforeDeal" "Der Unternehmer erhielt lediglich vor Abschluss eine Mitteilung über Verhandlungen." beforeDeal,
  row "rejected" "Die rechtzeitige Ablehnung erreicht die Kundin." rejected,
  row "agentOnly" "Die Ablehnung erreicht allein den Vertreter." agentOnly,
  row "late" "Die Kundin erhält die Ablehnung erst nach schuldhaftem Zögern." late,
  row "pending" "Die nach den Umständen angemessene Reaktionszeit läuft noch." pending,
  row "unknownNotice" "Der Zugang der Nachricht beim Unternehmer ist ungeklärt." unknownNotice,
  row "disputedRejection" "Der Zugang einer rechtzeitigen Ablehnung ist streitig." disputedRejection
]

end GermanLegalLean.HGB.CommercialAgentRatification.Examples

namespace GermanLegalLean.HGB.CommercialAgentRatification

def package : BGB.Package := ⟨"agent-ratification","Genehmigung vollmachtloser Abschlüsse nach § 91a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentRatification
