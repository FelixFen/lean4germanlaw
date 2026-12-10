import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialTraineeCovenant

abbrev volunteerSource := "hgb.82a.1.unpaid-commercial-training-outside-apprenticeship"
abbrev referenceSource := "hgb.82a.1.noncompete-provisions-independent-of-employee-pay"

structure Training where
  assessment : CompanyRegister.Assessment
  commercialServices : Evidence
  engagedForTraining : Evidence
  apprenticeship : Evidence
  remunerationAgreed : Evidence
  otherPayEntitlement : Evidence
  vocationalSkillsOrExperience : Evidence
  employmentContract : Evidence
  withinBBiGScope : Evidence
  deriving Repr

/-- § 26 BBiG refers other vocational training relationships to § 17(1).
    Actual receipt of wages is unnecessary for the statutory entitlement. -/
def Training.payUnderBBiG26 (t : Training) : Guard := .all [
  t.assessment.scope volunteerSource,
  .fact "Sachlicher, räumlicher und zeitlicher Geltungsbereich des BBiG einschließlich seiner Ausnahmen"
    t.withinBBiGScope [volunteerSource],
  .fact "Einstellung zur Ausbildung" t.engagedForTraining [volunteerSource],
  .fact "Erwerb beruflicher Fertigkeiten, Kenntnisse, Fähigkeiten oder Erfahrungen"
    t.vocationalSkillsOrExperience [volunteerSource],
  .deny (.fact "Berufsausbildungsverhältnis" t.apprenticeship [volunteerSource]),
  .deny (.fact "Vereinbartes Arbeitsverhältnis" t.employmentContract [volunteerSource])]

def Training.volunteer (t : Training) : Guard := .all [
  t.assessment.scope volunteerSource,
  .fact "Beschäftigung mit kaufmännischen Diensten" t.commercialServices [volunteerSource],
  .fact "Ausbildung als Zweck der Beschäftigung" t.engagedForTraining [volunteerSource],
  .deny (.fact "Annahme als Lehrling" t.apprenticeship [volunteerSource]),
  .deny (.fact "Entgelt für die geleisteten Dienste ist vereinbart" t.remunerationAgreed [volunteerSource]),
  .deny (.fact "Ein anderer Rechtsgrund begründet einen Anspruch auf Entgelt für die Dienste"
    t.otherPayEntitlement [volunteerSource]),
  .deny t.payUnderBBiG26]

/-- Classification of the concrete provision or separable part of a provision.
    The second predicate concerns remuneration for the commercial services. -/
structure Provision where
  employeeCompetitionRule : Evidence
  refersToPayForServices : Evidence
  deriving Repr

def Training.ruleApplies (t : Training) (p : Provision) : Guard := .all [
  t.volunteer,
  .fact "Vorschrift für Wettbewerbsverbote gegenüber Handlungsgehilfen" p.employeeCompetitionRule [referenceSource],
  .deny (.fact "Die geprüfte Regelung nimmt auf das dem Gehilfen zustehende Entgelt Bezug"
    p.refersToPayForServices [referenceSource])]

end GermanLegalLean.HGB.CommercialTraineeCovenant
