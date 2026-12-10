import GermanLegalLean.Statutes.BGB.ArchitectEngineerApplicableLaw
import GermanLegalLean.Statutes.BGB.ArchitectEngineerContractCases

namespace GermanLegalLean.BGB.ArchitectEngineerApplicableLawCases

open ArchitectEngineerApplicableLaw
open ArchitectEngineerContractCases (project ref review april)
open WorkContracts (caseFor finding)

def selection (rule : Provision) : Correspondence :=
  ⟨ref,project.site.id,rule,"Rechtsfolge für die bezeichnete Architektenleistung",.fullyReviewed .yes,.yes⟩
def displaced : Correspondence :=
  {selection (.generalWorkRule "648") with specialRule := .overlapping "650r" .yes .yes}
def order : OrderFinding := ⟨ref,project.site.id,"Änderung A17",.occurred (april 24),.yes⟩
def added : AffectedService := ⟨ref,project.site.id,order.id,"Zusätzliche Entwurfsplanung",.additionallyDue,.yes⟩
def removed : AffectedService := ⟨ref,project.site.id,order.id,"Entfallene Projektkommunikation",.ceasesToBeDue,.yes⟩
def coverage (s : AffectedService) (e : Evidence) : HOAIAssessment :=
  ⟨s.contract,s.site,s.order,s.position,.found pinnedHOAI,.yes,e⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem the_work_chapter_and_each_named_rule_apply_correspondingly_subject_to_special_law :
    (chapterOne.all fun nr => ((selection (.generalWorkRule nr)).applies project).established) ∧
    ([Provision.constructionChange,.constructionMortgage,.contractorSecurity,.conditionReport,.terminationForm].all
      fun p => ((selection p).applies project).established) ∧
    ((selection (.elsewhere "650d")).applies project).established false ∧
    ((selection (.elsewhere "650c")).applies project).established false ∧
    (displaced.applies project).established false ∧
    openIssue ({displaced with specialRule := .overlapping "650r" .unknown .yes}.applies project) := by decide

theorem fee_regime_is_selected_per_added_or_omitted_service_for_an_effective_order :
    (hoaiGoverns added (coverage added .yes) order project).established ∧
    (section650cGoverns added (coverage added .yes) order project).established false ∧
    (section650cGoverns removed (coverage removed .no) order project).established ∧
    (hoaiGoverns removed (coverage removed .no) order project).established false ∧
    (hoaiGoverns added (coverage removed .yes) order project).established false ∧
    (hoaiGoverns added (coverage added .yes) {order with dulyOrderedUnderCorrespondingSection650bTwo := .no}
      project).established false ∧
    openIssue (section650cGoverns added (coverage added .unknown) order project) ∧
    openIssue (hoaiGoverns added {coverage added .yes with version := .found "andere Fassung"} order project) :=
  by decide

theorem both_fee_regimes_cannot_be_supported_for_the_same_assessment
    (s : AffectedService) (h : HOAIAssessment) (o : OrderFinding) (p : ArchitectEngineerContracts.Project) :
    ¬ ((hoaiGoverns s h o p).Holds true ∧ (section650cGoverns s h o p).Holds true) := by
  intro both
  have positive : h.coverage.Holds true := both.1.2.2
  have negative : h.coverage.Holds false := both.2.2.2
  cases hh : h.coveredByHOAI <;> simp [HOAIAssessment.coverage,Guard.fact,Guard.Holds,hh] at positive negative

private def general (id description : String) (c : Correspondence) : PackageCase := caseFor id description review [
  finding review "corresponding-work-or-construction-law" [generalSource]
    s!"§ {c.provision.number} findet für diese Frage im zugeordneten Planungsvertrag entsprechende Anwendung."
    (c.applies project)]

private def rates (id description : String) (o : OrderFinding) (s : AffectedService) (h : HOAIAssessment) : PackageCase :=
  caseFor id description review [
    finding review "hoai-fee-calculation-governs" [hoaiSource]
      s!"Die Entgeltberechnungsregeln der geltenden HOAI sind für die Position {s.position} heranzuziehen."
      (hoaiGoverns s h o project),
    finding review "section-650c-applies-correspondingly" [fallbackSource]
      s!"§ 650c gilt entsprechend für die Position {s.position}."
      (section650cGoverns s h o project)]

def cases : List PackageCase := [
  general "650q-WERKVERTRAGSRECHT-ABNAHME" "Die gewöhnliche Abnahmeregel aus dem ersten Kapitel passt zur geprüften Planerleistung."
    (selection (.generalWorkRule "640")),
  general "650q-SCHRIFTFORM-650H" "Die Schriftform für Kündigungen gilt für den qualifizierten Planungsvertrag entsprechend."
    (selection .terminationForm),
  general "650q-VORRANG-INDIVIDUELL-GEPRUEFT" "Für den konkret eingeordneten Kündigungsfolgenausschnitt verdrängt die speziellere Regel den allgemeinen Rückgriff."
    displaced,
  general "650q-EILRECHT-650D-AUSSERHALB" "§ 650d gehört nicht zu den von Absatz 1 in Bezug genommenen Vorschriften."
    (selection (.elsewhere "650d")),
  rates "650q-HOAI-HINZUKOMMENDE-LEISTUNG" "Eine wirksame Anordnung führt zu einer erfassten Grundleistung der Entwurfsplanung."
    order added (coverage added .yes),
  rates "650q-650C-ENTFALLENDE-LEISTUNG" "Eine andere Position derselben Anordnung entfällt. Die geltende HOAI erfasst sie nicht."
    order removed (coverage removed .no),
  rates "650q-HOAI-EINORDNUNG-OFFEN" "Die Zuordnung der einzeln bezeichneten Leistung zum Leistungsbild bleibt offen."
    order added (coverage added .unknown),
  rates "650q-ANORDNUNG-UNWIRKSAM" "Die bezeichnete Anordnung erfüllt die entsprechende Anwendungsregel des § 650b Abs. 2 nicht."
    {order with dulyOrderedUnderCorrespondingSection650bTwo := .no} added (coverage added .yes),
  rates "650q-HOAI-FASSUNG-OFFEN" "Die für die konkrete Anordnung geltende HOAI-Fassung ist noch nicht bestimmt."
    order added {coverage added .yes with version := .unknown}]

def package : Package := ⟨"architect-engineer-applicable-law","Werkvertragsrecht und Vergütungsanpassung nach § 650q BGB",cases⟩

end GermanLegalLean.BGB.ArchitectEngineerApplicableLawCases
