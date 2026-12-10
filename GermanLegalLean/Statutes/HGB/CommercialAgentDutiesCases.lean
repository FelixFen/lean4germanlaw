import GermanLegalLean.Statutes.HGB.CommercialAgentDuties
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.CommercialAgentDuties
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def event : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-03-01"),0⟩
def message : Notice := ⟨"Geschäft A",agent.operation.business.operator,agent.principal,.occurred ⟨date("2026-03-02"),0⟩,.yes⟩

def successful : Review := ⟨agent,.yes,.yes,.yes,.contractConclusion,message.subject,event,message,.none⟩
def noDeal : Review := { successful with occasion := .otherNews .no, event := .absent }
def inactive : Review := { successful with reasonableEfforts := .no }
def conflict : Review := { successful with principalInterests := .no }
def marketNews : Review := { successful with occasion := .otherNews .yes }
def notNecessary : Review := { successful with occasion := .otherNews .no }
def wrongRecipient : Review := { successful with notice := { message with recipient := "anderes Unternehmen" } }
def noReport : Review := { successful with notice := { message with received := .absent } }
def mediation : Review := { successful with occasion := .mediation }
def tooLate : Review := { successful with notice := { message with withoutCulpableDelay := .no } }
def beforeEvent : Review := { successful with notice := { message with received := .occurred ⟨date("2026-02-28"),0⟩ } }
def wrongSubject : Review := { successful with id := "Geschäft B" }
def dateOpen : Review := { successful with notice := { message with received := .unknown } }
def careless : Review := { successful with prudentDiligence := .no }
def careOpen : Review := { successful with prudentDiligence := .unknown }
def waiveReports : Review := { successful with derogatingClause := .requiredInformation }
def waiveEfforts : Review := { successful with derogatingClause := .efforts }
def careClause : Review := { successful with derogatingClause := .diligence }
def noRelationship : Review := { successful with relationship := CommercialAgentStatus.Examples.oneOff }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem endeavour_to_mediate_or_conclude_cases :
    (successful.effortComplies).established ∧
    (noDeal.effortComplies).established ∧
    (inactive.effortComplies).established false ∧
    (noRelationship.effortComplies).established false := by decide

theorem protect_principal_interests_cases :
    (successful.interestsObserved).established ∧
    (conflict.interestsObserved).established false ∧
    (noRelationship.interestsObserved).established false := by decide

theorem give_necessary_information_cases :
    (successful.necessaryInformationGiven).established ∧
    (marketNews.necessaryInformationGiven).established ∧
    (notNecessary.necessaryInformationGiven).established false ∧
    (wrongRecipient.necessaryInformationGiven).established false ∧
    (noReport.necessaryInformationGiven).established false := by decide

theorem report_each_intermediation_and_conclusion_without_delay_cases :
    (successful.promptDealReport).established ∧
    (mediation.promptDealReport).established ∧
    (tooLate.promptDealReport).established false ∧
    (beforeEvent.promptDealReport).established false ∧
    (wrongSubject.promptDealReport).established false ∧
    (marketNews.promptDealReport).established false ∧
    !((dateOpen.promptDealReport).established || (dateOpen.promptDealReport).established false) := by decide

theorem diligence_of_prudent_merchant_cases :
    (successful.diligenceObserved).established ∧
    (careless.diligenceObserved).established false ∧
    !((careOpen.diligenceObserved).established || (careOpen.diligenceObserved).established false) := by decide

theorem agreements_derogating_from_first_two_paragraphs_ineffective_cases :
    (waiveReports.derogationIneffective).established ∧
    (waiveEfforts.derogationIneffective).established ∧
    (careClause.derogationIneffective).established false ∧
    (successful.derogationIneffective).established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-duties-" ++ id,details,[
    a.finding effortSource [effortSource] "Die vertragsgemäßen Bemühungen sind belegt" (r.effortComplies),
    a.finding interestSource [interestSource] "Die Tätigkeit wahrt das Interesse des Unternehmers" (r.interestsObserved),
    a.finding informationSource [informationSource] "Eine geschuldete erforderliche Nachricht ist dem Unternehmer zugegangen" (r.necessaryInformationGiven),
    a.finding promptSource [promptSource] "Die einzelne Geschäftsvermittlung oder der Abschluss wurde unverzüglich mitgeteilt" (r.promptDealReport),
    a.finding careSource [careSource] "Der Handelsvertreter hat die Sorgfalt eines ordentlichen Kaufmanns gewahrt" (r.diligenceObserved),
    a.finding mandatorySource [mandatorySource] "Die abweichende Vereinbarung ist nach Absatz 4 unwirksam" (r.derogationIneffective)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "successful" "Der Vertreter bemüht sich pflichtgemäß und meldet den konkreten Abschluss ohne schuldhaftes Zögern." successful,
  row "no-deal" "Trotz hinreichender Bemühungen kommt kein Geschäft zustande." noDeal,
  row "inactive" "Die vertraglich erforderliche Akquise unterbleibt." inactive,
  row "conflict" "Der Vertreter bevorzugt sein eigenes Interesse zulasten des Prinzipals." conflict,
  row "market-news" "Ein erforderlicher Marktbericht geht dem Prinzipal zu." marketNews,
  row "not-necessary" "Die sonstige Nachricht ist für den Unternehmer unerheblich." notNecessary,
  row "wrong-recipient" "Die Mitteilung wird an einen anderen Unternehmer gerichtet." wrongRecipient,
  row "no-report" "Eine Geschäftsmitteilung ist nicht zugegangen." noReport,
  row "mediation" "Die konkrete Geschäftsvermittlung wird rechtzeitig mitgeteilt." mediation,
  row "too-late" "Der Vertreter meldet das Geschäft schuldhaft verspätet." tooLate,
  row "before-event" "Eine Voranfrage vor dem Abschluss dokumentiert keine Mitteilung über den erfolgten Abschluss." beforeEvent,
  row "wrong-subject" "Die Nachricht betrifft einen anderen Abschluss." wrongSubject,
  row "date-open" "Der Zugang der Nachricht ist ungeklärt." dateOpen,
  row "careless" "Der Vertreter verletzt den kaufmännischen Sorgfaltsmaßstab." careless,
  row "care-open" "Ob die konkreten Maßnahmen ausreichend sorgfältig waren, ist offen." careOpen,
  row "waive-reports" "Eine Klausel soll den Vertreter von den notwendigen Nachrichten befreien." waiveReports,
  row "waive-efforts" "Eine Vertragsklausel soll die Pflicht zur Vermittlungsbemühung ausschließen." waiveEfforts,
  row "care-clause" "Die Abrede betrifft ausschließlich Absatz 3." careClause,
  row "no-relationship" "Es liegt nur ein Einzelauftrag vor." noRelationship
]

end Examples

def package : BGB.Package :=
  ⟨"agent-duties","Bemühungs-, Interessen- und Mitteilungspflichten nach § 86 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentDuties
