import GermanLegalLean.Statutes.BGB.ArchitectEngineerJointLiability
import GermanLegalLean.Statutes.BGB.ArchitectEngineerContractCases

namespace GermanLegalLean.BGB.ArchitectEngineerJointLiabilityCases

open ArchitectEngineerJointLiability
open ArchitectEngineerContractCases (project ref review april)
open WorkContracts (Review caseFor finding)

def defect : Defect := ⟨project.site.id,"Baumangel M14","Abdichtung im Untergeschoss"⟩
def claim : Claim := ⟨ref,defect,"Schadensersatzverlangen F6",.occurred (april 27),.supervision,.yes,.yes,.yes⟩
def builder : Review := ⟨⟨"Ausführungsvertrag N8","Tiefbau GmbH T11",ref.customer,"Untergeschoss"⟩,
  review.asOf,.occurred (april 4),.yes,.yes,.yes⟩
def liability : ExecutingLiability := ⟨builder,defect,review.asOf,.yes,.yes,.unknown⟩
def foreignLiability (related : Evidence) : ExecutingLiability := {liability with
  construction.ref.customer := "Eigentümer anderer Vertragspartei"
  liabilityCoversThisClaimantDespiteDifferentConstructionCustomer := related}
def failed : CureAttempt := ⟨builder.ref,defect,"Nacherfüllungsfrist D9",ref.customer,builder.ref.contractor,
  .occurred (april 17),.found (april 25),.yes,.yes⟩
def noDeadline : CureHistory := ⟨builder.ref,defect,review.asOf,[],.yes⟩
def exhausted : CureHistory := {noDeadline with attempts := [failed]}
def ongoing : CureHistory := {noDeadline with attempts := [{failed with lastTimely := .found (april 29)}]}
def foreignHistory : CureHistory := {noDeadline with contract := (foreignLiability .unknown).construction.ref}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

theorem refusal_requires_supervision_causation_and_liability_of_the_builder_for_the_same_defect :
    (mayRefuse claim liability noDeadline project).established ∧
    (mayRefuse {claim with kind := .planningOnly} liability noDeadline project).established false ∧
    (mayRefuse {claim with errorCausedThisDefect := .no} liability noDeadline project).established false ∧
    (mayRefuse claim {liability with isLiableForThisSameDefect := .no} noDeadline project).established false ∧
    (mayRefuse claim {liability with defect.id := "Anderer Mangel"} noDeadline project).established false ∧
    openIssue (mayRefuse claim {liability with isLiableForThisSameDefect := .unknown} noDeadline project) := by decide

theorem qualified_expired_cure_period_displaces_refusal_and_open_history_remains_open :
    (mayRefuse claim liability exhausted project).established false ∧
    (mayRefuse claim liability ongoing project).established ∧
    (mayRefuse claim liability {exhausted with attempts := [{failed with defect.id := "Anderer Mangel"}]}
      project).established ∧
    (mayRefuse claim liability {exhausted with attempts := [{failed with receivedBy := ref.contractor}]}
      project).established ∧
    openIssue (mayRefuse claim liability {noDeadline with completeForThisDefectThroughReview := .unknown} project) ∧
    openIssue (mayRefuse claim liability {exhausted with attempts := [{failed with noSufficientCureByThisDeadline := .unknown}]}
      project) := by decide

theorem builder_liability_to_a_foreign_customer_requires_a_confirmed_link_to_the_actual_claimant :
    (mayRefuse claim (foreignLiability .no) foreignHistory project).established false ∧
    openIssue (mayRefuse claim (foreignLiability .unknown) foreignHistory project) ∧
    (mayRefuse claim (foreignLiability .yes) foreignHistory project).established := by decide

private def render (id description : String) (a : Claim) (l : ExecutingLiability) (h : CureHistory) : PackageCase :=
  caseFor id description review [
    finding review "supervision-error-caused-defect" [refusalSource]
      "Die Inanspruchnahme des Planers betrifft gerade den Überwachungsfehler, der diesen Baumangel verursacht hat."
      (a.qualifies project),
    finding review "builder-also-liable-for-the-same-defect" [refusalSource]
      "Der bauausführende Unternehmer haftet ebenfalls für diesen Mangel."
      (l.qualified a project),
    finding review "adequate-cure-period-was-unsuccessful" [refusalSource]
      "Eine dem bauausführenden Unternehmer zugeordnete angemessene Frist ist ohne hinreichende Nacherfüllung verstrichen."
      (h.failed l project),
    finding review "planner-may-refuse-performance" [refusalSource]
      "Der Planer kann gegenüber der bezeichneten Inanspruchnahme seine Leistung verweigern."
      (mayRefuse a l h project)]

def cases : List PackageCase := [
  render "650t-UEBERWACHUNGSFEHLER-OHNE-FRIST" "Überwachungsfehler und Haftung des Bauunternehmers treffen denselben Mangel. Ein Fristablauf fehlt nach vollständig geprüfter Akte."
    claim liability noDeadline,
  render "650t-ANGEMESSENE-FRIST-ERFOLGLOS" "Gerade diesem Bauunternehmer wurde die angemessene Frist gesetzt. Sie ist erfolglos abgelaufen."
    claim liability exhausted,
  render "650t-FRIST-LAEUFT-NOCH" "Die zugeordnete Nacherfüllungsfrist läuft noch."
    claim liability ongoing,
  render "650t-NUR-PLANUNGSFEHLER" "Die Inanspruchnahme beruht auf einem Planungsfehler."
    {claim with kind := .planningOnly} liability noDeadline,
  render "650t-HAFTUNG-BAUUNTERNEHMER-FEHLT" "Der bauausführende Unternehmer haftet für den Mangel nach belegter Prüfung nicht."
    claim {liability with isLiableForThisSameDefect := .no} noDeadline,
  render "650t-FREMDE-HAFTUNG-ZUORDNUNG-FEHLT" "Die Haftung aus dem Bauvertrag gegenüber einer anderen Person steht fest. Ein Übergang auf den Anspruchsteller ist ausgeschlossen."
    claim (foreignLiability .no) foreignHistory,
  render "650t-FREMDE-HAFTUNG-RECHTSBEZUG-BELEGT" "Der Anspruchsteller hat den für die bezeichnete Haftung maßgeblichen Rechtsbezug zum fremden Bauvertrag."
    claim (foreignLiability .yes) foreignHistory,
  render "650t-FREMDE-HAFTUNG-RECHTSBEZUG-OFFEN" "Ob die Haftung aus dem fremden Bauvertrag gerade diesem Anspruchsteller zugeordnet ist, ist offen."
    claim (foreignLiability .unknown) foreignHistory,
  render "650t-ANDERE-FRIST-ANDERER-MANGEL" "Die Fristsetzung aus der vollständigen Akte betrifft einen anderen Mangel."
    claim liability {exhausted with attempts := [{failed with defect.id := "Anderer Mangel"}]},
  render "650t-FRISTAKTE-UNVOLLSTAENDIG" "Die Akte enthält keine Fristsetzung. Ob sie vollständig ist, ist offen."
    claim liability {noDeadline with completeForThisDefectThroughReview := .unknown}]

def package : Package :=
  ⟨"architect-engineer-joint-liability","Leistungsverweigerungsrecht bei Überwachungsfehlern nach § 650t BGB",cases⟩

end GermanLegalLean.BGB.ArchitectEngineerJointLiabilityCases
