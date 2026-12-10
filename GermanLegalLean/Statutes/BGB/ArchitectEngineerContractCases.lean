import GermanLegalLean.Statutes.BGB.ArchitectEngineerContracts

namespace GermanLegalLean.BGB.ArchitectEngineerContractCases

open ArchitectEngineerContracts
open AvoidanceGrounds (Moment)
open WorkContracts (Review WorkRef caseFor finding)
open Std.Time

def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := WorkContracts.Examples.day 2031 m d
def april := day 4
def ref : WorkRef := ⟨"Planungsvertrag A16","Planungsbüro Adler","Saja","Planung und Bauüberwachung der Bibliothek"⟩
def review : Review := ⟨ref,april 28,.occurred (april 2),.yes,.yes,.yes⟩
def project : Project := ⟨review,⟨"Bibliothek A2",.main .buildingOrStructure,.yes⟩,.architect,.yes⟩
def goal : Goal := ⟨ref,project.site.id,"Barrierefreier Zugang",.planning,.occurred (april 2),.yes⟩
def activity : Requirement := ⟨ref,project.site.id,goal.id,"Zugangsplan mit Höhenentwicklung",review.asOf,
  "Vorplanung","Ausführung noch nicht begonnen",.yes,.yes⟩
def undecided : EssentialGoal := ⟨"Anzahl der Obergeschosse",.planning,.yes,.no⟩
def preliminary : Preliminary := ⟨ref,project.site.id,.occurred (april 2),
  [⟨goal.id,.planning,.yes,.yes⟩,undecided],.yes⟩
def submitted : Presentation := ⟨ref,project.site.id,"Vorlage V15",ref.contractor,ref.customer,
  "Planungsskizze S1","Kosteneinschätzung K7",.occurred (april 11),[undecided.id],.yes,.yes,.yes⟩
def allAgreed : Preliminary := {preliminary with goals := [{undecided with agreementAtAssessment := .yes}]}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

theorem owed_performance_needs_agreed_goal_and_necessity_at_relevant_stage :
    (activity.owed goal project).established ∧
    ({activity with necessaryForTheSpecifiedGoal := .no}.owed goal project).established false ∧
    (activity.owed {goal with agreedByBothForThisProject := .no} project).established false ∧
    (activity.owed goal {project with role := .engineer}).established ∧
    (activity.owed goal {project with site.relation := .main .outdoorFacility}).established ∧
    ({activity with assessedAt := april 27}.owed goal project).established false ∧
    openIssue ({activity with necessaryForTheSpecifiedGoal := .unknown}.owed goal project) := by decide

theorem only_essential_unagreed_goals_require_the_preliminary_foundation_and_suitable_joint_submission :
    (preliminary.required project).established ∧
    (preliminary.presentationOwed project).established ∧
    (activity.owed goal project).established ∧
    (allAgreed.required project).established false ∧
    openIssue ({preliminary with goals := [{undecided with agreementAtAssessment := .unknown}]}.required project) ∧
    (submitted.qualified preliminary project).established ∧
    ({submitted with costEstimate := ""}.qualified preliminary project).established false ∧
    ({submitted with submittedTogetherForOwnersApproval := .no}.qualified preliminary project).established false ∧
    ({submitted with goalIds := [goal.id]}.qualified preliminary project).established false := by decide

private def examine (id description : String) (r : Requirement) (g : Goal) (n : Preliminary)
    (b : Presentation) (p : Project := project) : PackageCase := caseFor id description p.review [
  finding p.review "stage-appropriate-planning-or-supervision-owed" [performanceSource]
    "Die für das vereinbarte Ziel beim gegebenen Planungs- und Ausführungsstand erforderliche Leistung ist geschuldet."
    (r.owed g p),
  finding p.review "preliminary-planning-foundation-owed" [foundationSource]
    "Der Unternehmer muss für die noch offenen wesentlichen Ziele zunächst eine Planungsgrundlage erstellen."
    (n.required p),
  finding p.review "foundation-and-estimate-owed-for-approval" [submissionSource]
    "Planungsgrundlage und Kosteneinschätzung sind dem Besteller zusammen zur Zustimmung vorzulegen."
    (n.presentationOwed p),
  finding p.review "qualifying-preliminary-documents-actually-submitted" [submissionSource]
    "Planungsgrundlage und rechtlich genügende Kosteneinschätzung liegen zusammen zur Zustimmung vor."
    (b.qualified n p)]

def cases : List PackageCase := [
  examine "650p-VEREINBARTES-ZIEL-UND-OFFENE-PLANUNG" "Der barrierefreie Zugang ist vereinbart. Die Anzahl der Obergeschosse ist noch offen."
    activity goal preliminary submitted,
  examine "650p-LEISTUNG-BEIM-STAND-NICHT-ERFORDERLICH" "Die geprüfte Leistung ist beim festgestellten Planungs- und Ausführungsstand nicht erforderlich."
    {activity with necessaryForTheSpecifiedGoal := .no} goal preliminary submitted,
  examine "650p-ERFORDERLICHKEIT-OFFEN" "Die notwendige fachliche Beurteilung der konkreten Leistung ist offen."
    {activity with necessaryForTheSpecifiedGoal := .unknown} goal preliminary submitted,
  examine "650p-ALLE-WESENTLICHEN-ZIELE-VEREINBART" "Alle wesentlichen Ziele wurden vereinbart. Der verglichene Leistungsbedarf besteht fort."
    activity goal allAgreed submitted,
  examine "650p-KOSTENEINSCHAETZUNG-FEHLT" "Den offenen Zielvorgaben sind Planungsskizzen zugeordnet. Die Kosteneinschätzung fehlt in der Vorlage."
    activity goal preliminary {submitted with costEstimate := ""},
  examine "650p-VORLAGE-ERFASST-OFFENES-ZIEL-NICHT" "Die Vorlage erfasst das geplante Zugangsmerkmal, aber nicht die offene Geschosszahl."
    activity goal preliminary {submitted with goalIds := [goal.id]},
  examine "650p-INGENIEUR-AUSSENANLAGE" "Die Planung bezweckt die konkret bezeichnete Außenanlage. Die Rollen und notwendigen Aufträge sind belegt."
    activity goal preliminary submitted {project with role := .engineer,site.relation := .main .outdoorFacility}]

def package : Package := ⟨"architect-engineer-contracts","Vertragstypische Planungs- und Überwachungspflichten nach § 650p BGB",cases⟩

end GermanLegalLean.BGB.ArchitectEngineerContractCases
