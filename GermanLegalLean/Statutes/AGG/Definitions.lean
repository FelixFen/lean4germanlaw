import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.Definitions

open BGB (Branch Package PackageCase)

abbrev directSource := "agg.3.1.1.direct-disadvantage-definition"
abbrev pregnancySource := "agg.3.1.2.pregnancy-maternity-direct-disadvantage"
abbrev indirectSource := "agg.3.2.1.indirect-disadvantage-definition"
abbrev indirectJustificationSource := "agg.3.2.1.indirect-justification-exception"
abbrev harassmentSource := "agg.3.3.1.harassment-definition"
abbrev sexualHarassmentSource := "agg.3.4.1.sexual-harassment-definition"
abbrev instructionCountsSource := "agg.3.5.1.instruction-counts-as-disadvantage"
abbrev instructionFieldSource := "agg.3.5.2.instruction-in-nr1-to-4-context"
abbrev multipleGroundsSource := "agg.4.1.justification-must-cover-all-grounds"
abbrev positiveMeasuresSource := "agg.5.1.positive-measures-permissible"

/-! ## § 3 Abs. 1 Unmittelbare Benachteiligung, Schwangerschaft und Mutterschaft -/

structure DirectTreatment where
  person : String
  field : Nat := 0
  groundListed : Evidence := .unknown
  lessFavourable : Evidence := .unknown
  comparableSituation : Evidence := .unknown
  sexGround : Evidence := .unknown
  pregnancyOrMaternityLessFavourable : Evidence := .unknown
  deriving Repr

def DirectTreatment.directDisadvantage (d : DirectTreatment) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !d.person.isEmpty,
  .fact "Die Behandlung erfolgt wegen eines in § 1 genannten Grundes" d.groundListed [directSource],
  .fact "Die Person erfährt eine weniger günstige Behandlung" d.lessFavourable [directSource],
  .fact "Eine andere Person befindet sich in einer vergleichbaren Situation und erfährt, hat erfahren oder würde eine günstigere Behandlung erfahren"
    d.comparableSituation [directSource]]

def DirectTreatment.pregnancyDisadvantage (d : DirectTreatment) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !d.person.isEmpty,
  .fact "Die ungünstigere Behandlung einer Frau erfolgt wegen des Geschlechts" d.sexGround [pregnancySource],
  .check "Die Behandlung steht in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 (Feld 1 bis 4)" (1 ≤ d.field && d.field ≤ 4),
  .fact "Die Frau wird wegen Schwangerschaft oder Mutterschaft ungünstiger behandelt"
    d.pregnancyOrMaternityLessFavourable [pregnancySource]]

def DirectTreatment.findings (d : DirectTreatment) : List (Branch String) :=
  [⟨"agg-3-1-direct", [directSource], d.person, "Unmittelbare Benachteiligung", d.directDisadvantage, none⟩,
   ⟨"agg-3-1-pregnancy", [pregnancySource], d.person,
     "Unmittelbare Benachteiligung wegen Schwangerschaft oder Mutterschaft", d.pregnancyDisadvantage, none⟩]

/-! ## § 3 Abs. 2 Mittelbare Benachteiligung und ihre Rechtfertigung -/

structure IndirectRule where
  rule : String
  neutralRuleCanDisadvantage : Evidence := .unknown
  legitimateAim : Evidence := .unknown
  objectivelyJustified : Evidence := .unknown
  appropriateAndNecessary : Evidence := .unknown
  deriving Repr

/-- Zusammenfassung der drei Rechtfertigungselemente: Alle drei bejaht ergibt `.yes`,
    ein verneintes Element ergibt `.no`, sonst bleibt der Stand `.unknown`. -/
def IndirectRule.justificationEstablished (r : IndirectRule) : Evidence :=
  if r.legitimateAim == .yes && r.objectivelyJustified == .yes && r.appropriateAndNecessary == .yes then .yes
  else if r.legitimateAim == .no || r.objectivelyJustified == .no || r.appropriateAndNecessary == .no then .no
  else .unknown

def IndirectRule.neutralBase (r : IndirectRule) : Guard := .all [
  .check "Die Vorschrift, das Kriterium oder das Verfahren ist bezeichnet" !r.rule.isEmpty,
  .fact "Dem Anschein nach neutrale Vorschriften, Kriterien oder Verfahren können Personen wegen eines in § 1 genannten Grundes gegenüber anderen Personen in besonderer Weise benachteiligen"
    r.neutralRuleCanDisadvantage [indirectSource]]

def IndirectRule.justificationGuard (r : IndirectRule) : Guard :=
  .fact "Die betreffenden Vorschriften, Kriterien oder Verfahren sind durch ein rechtmäßiges Ziel sachlich gerechtfertigt und die Mittel sind zur Erreichung dieses Ziels angemessen und erforderlich"
    r.justificationEstablished [indirectJustificationSource]

def IndirectRule.indirectDisadvantage (r : IndirectRule) : Guard := .all [
  r.neutralBase,
  .deny r.justificationGuard]

def IndirectRule.noIndirectDisadvantage (r : IndirectRule) : Guard := .all [
  r.neutralBase,
  r.justificationGuard]

def IndirectRule.findings (r : IndirectRule) : List (Branch String) :=
  [⟨"agg-3-2-indirect", [indirectSource, indirectJustificationSource], r.rule,
     "Mittelbare Benachteiligung", r.indirectDisadvantage, none⟩,
   ⟨"agg-3-2-indirect-justified", [indirectSource, indirectJustificationSource], r.rule,
     "Keine mittelbare Benachteiligung (sachlich gerechtfertigt)", r.noIndirectDisadvantage, none⟩]

/-! ## § 3 Abs. 3 Belästigung -/

structure Harassment where
  person : String
  unwantedConduct : Evidence := .unknown
  relatedToGround : Evidence := .unknown
  purposeOrEffect : Evidence := .unknown
  dignityViolated : Evidence := .unknown
  hostileEnvironment : Evidence := .unknown
  deriving Repr

def Harassment.isDisadvantage (h : Harassment) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !h.person.isEmpty,
  .fact "Unerwünschte Verhaltensweisen liegen vor" h.unwantedConduct [harassmentSource],
  .fact "Die Verhaltensweisen stehen mit einem in § 1 genannten Grund in Zusammenhang" h.relatedToGround [harassmentSource],
  .fact "Die Verhaltensweisen bezwecken oder bewirken die Verletzung der Würde und die Schaffung eines gekennzeichneten Umfelds"
    h.purposeOrEffect [harassmentSource],
  .fact "Die Würde der betreffenden Person wird verletzt" h.dignityViolated [harassmentSource],
  .fact "Ein von Einschüchterungen, Anfeindungen, Erniedrigungen, Entwürdigungen oder Beleidigungen gekennzeichnetes Umfeld wird geschaffen"
    h.hostileEnvironment [harassmentSource]]

def Harassment.findings (h : Harassment) : List (Branch String) :=
  [⟨"agg-3-3-harassment", [harassmentSource], h.person,
     "Belästigung als Benachteiligung", h.isDisadvantage, none⟩]

/-! ## § 3 Abs. 4 Sexuelle Belästigung -/

structure SexualHarassment where
  person : String
  field : Nat := 0
  unwantedSexualConduct : Evidence := .unknown
  purposeOrEffect : Evidence := .unknown
  dignityViolated : Evidence := .unknown
  deriving Repr

def SexualHarassment.isDisadvantage (s : SexualHarassment) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !s.person.isEmpty,
  .check "Die sexuelle Belästigung steht in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 (Feld 1 bis 4)" (1 ≤ s.field && s.field ≤ 4),
  .fact "Ein unerwünschtes, sexuell bestimmtes Verhalten liegt vor" s.unwantedSexualConduct [sexualHarassmentSource],
  .fact "Das Verhalten bezweckt oder bewirkt die Verletzung der Würde der betreffenden Person" s.purposeOrEffect [sexualHarassmentSource],
  .fact "Die Würde der betreffenden Person wird verletzt" s.dignityViolated [sexualHarassmentSource]]

def SexualHarassment.findings (s : SexualHarassment) : List (Branch String) :=
  [⟨"agg-3-4-sexual-harassment", [sexualHarassmentSource], s.person,
     "Sexuelle Belästigung als Benachteiligung in Bezug auf § 2 Abs. 1 Nr. 1 bis 4", s.isDisadvantage, none⟩]

/-! ## § 3 Abs. 5 Anweisung zur Benachteiligung -/

structure Instruction where
  person : String
  field : Nat := 0
  instructionGiven : Evidence := .unknown
  employeeDisadvantage : Evidence := .unknown
  deriving Repr

def Instruction.countsAsDisadvantage (i : Instruction) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !i.person.isEmpty,
  .fact "Die Anweisung zur Benachteiligung einer Person aus einem in § 1 genannten Grund ist erteilt"
    i.instructionGiven [instructionCountsSource]]

def Instruction.inFieldInstruction (i : Instruction) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !i.person.isEmpty,
  .check "Die Anweisung steht in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 (Feld 1 bis 4)" (1 ≤ i.field && i.field ≤ 4),
  .fact "Die Anweisung zur Benachteiligung einer Person aus einem in § 1 genannten Grund ist erteilt"
    i.instructionGiven [instructionFieldSource],
  .fact "Jemand bestimmt eine Person zu einem Verhalten, das einen Beschäftigten oder eine Beschäftigte wegen eines in § 1 genannten Grundes benachteiligt oder benachteiligen kann"
    i.employeeDisadvantage [instructionFieldSource]]

def Instruction.findings (i : Instruction) : List (Branch String) :=
  [⟨"agg-3-5-instruction", [instructionCountsSource], i.person,
     "Anweisung zur Benachteiligung gilt als Benachteiligung", i.countsAsDisadvantage, none⟩,
   ⟨"agg-3-5-instruction-field", [instructionFieldSource], i.person,
     "Anweisung in Bezug auf § 2 Abs. 1 Nr. 1 bis 4 liegt insbesondere vor", i.inFieldInstruction, none⟩]

/-! ## § 4 Unterschiedliche Behandlung wegen mehrerer Gründe -/

structure MultipleGrounds where
  person : String
  grounds : Nat := 0
  justificationCoversAll : Evidence := .unknown
  deriving Repr

def MultipleGrounds.justificationPossible (m : MultipleGrounds) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !m.person.isEmpty,
  .check "Die unterschiedliche Behandlung erfolgt wegen mehrerer in § 1 genannter Gründe" (2 ≤ m.grounds),
  .fact "Die Rechtfertigung erstreckt sich auf alle Gründe, derentwegen die unterschiedliche Behandlung erfolgt"
    m.justificationCoversAll [multipleGroundsSource]]

def MultipleGrounds.notJustifiedOnThatRoute (m : MultipleGrounds) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !m.person.isEmpty,
  .check "Die unterschiedliche Behandlung erfolgt wegen mehrerer in § 1 genannter Gründe" (2 ≤ m.grounds),
  .deny (.fact "Die Rechtfertigung erstreckt sich auf alle Gründe, derentwegen die unterschiedliche Behandlung erfolgt"
    m.justificationCoversAll [multipleGroundsSource])]

def MultipleGrounds.findings (m : MultipleGrounds) : List (Branch String) :=
  [⟨"agg-4-covers-all", [multipleGroundsSource], m.person,
     "Rechtfertigung ist möglich, weil sie sich auf alle Gründe erstreckt", m.justificationPossible, none⟩,
   ⟨"agg-4-not-covers-all", [multipleGroundsSource], m.person,
     "Keine Rechtfertigung über diesen Weg, weil sich die Rechtfertigung nicht auf alle Gründe erstreckt",
     m.notJustifiedOnThatRoute, none⟩]

/-! ## § 5 Positive Maßnahmen -/

structure PositiveMeasures where
  label : String
  suitable : Evidence := .unknown
  appropriate : Evidence := .unknown
  aimPreventOrCompensate : Evidence := .unknown
  deriving Repr

def PositiveMeasures.permissible (p : PositiveMeasures) : Guard := .all [
  .check "Die Maßnahme ist bezeichnet" !p.label.isEmpty,
  .fact "Die Maßnahme ist geeignet" p.suitable [positiveMeasuresSource],
  .fact "Die Maßnahme ist angemessen" p.appropriate [positiveMeasuresSource],
  .fact "Durch die Maßnahme sollen bestehende Nachteile wegen eines in § 1 genannten Grundes verhindert oder ausgeglichen werden"
    p.aimPreventOrCompensate [positiveMeasuresSource]]

def PositiveMeasures.findings (p : PositiveMeasures) : List (Branch String) :=
  [⟨"agg-5-positive-measures", [positiveMeasuresSource], p.label,
     "Unterschiedliche Behandlung ist zulässig (positive Maßnahme)", p.permissible, none⟩]

namespace Examples

def directTreatment : DirectTreatment := {
  person := "Aylin R."
  groundListed := .yes
  lessFavourable := .yes
  comparableSituation := .yes
  sexGround := .no
  pregnancyOrMaternityLessFavourable := .no }

def pregnancyTreatment : DirectTreatment := {
  directTreatment with
  field := 2
  groundListed := .no
  lessFavourable := .no
  comparableSituation := .no
  sexGround := .yes
  pregnancyOrMaternityLessFavourable := .yes }

def neutralRule : IndirectRule := {
  rule := "Teilzeitregel V"
  neutralRuleCanDisadvantage := .yes
  legitimateAim := .no
  objectivelyJustified := .no
  appropriateAndNecessary := .no }

def justifiedNeutralRule : IndirectRule := {
  neutralRule with
  legitimateAim := .yes
  objectivelyJustified := .yes
  appropriateAndNecessary := .yes }

def harassment : Harassment := {
  person := "Ben K."
  unwantedConduct := .yes
  relatedToGround := .yes
  purposeOrEffect := .yes
  dignityViolated := .yes
  hostileEnvironment := .yes }

def sexualHarassment : SexualHarassment := {
  person := "Clara S."
  field := 2
  unwantedSexualConduct := .yes
  purposeOrEffect := .yes
  dignityViolated := .yes }

def instruction : Instruction := {
  person := "Deniz M."
  instructionGiven := .yes
  employeeDisadvantage := .no }

def employeeInstruction : Instruction := {
  instruction with
  field := 3
  employeeDisadvantage := .yes }

def multipleGrounds : MultipleGrounds := {
  person := "Elif P."
  grounds := 2
  justificationCoversAll := .yes }

def multipleGroundsUncovered : MultipleGrounds := {
  multipleGrounds with
  grounds := 3
  justificationCoversAll := .no }

def positiveMeasure : PositiveMeasures := {
  label := "Förderprogramm M"
  suitable := .yes
  appropriate := .yes
  aimPreventOrCompensate := .yes }

theorem direct_disadvantage_requires_ground_less_favourable_and_comparable :
    directTreatment.directDisadvantage.established ∧
    ({ directTreatment with groundListed := .no } : DirectTreatment).directDisadvantage.established false ∧
    ({ directTreatment with lessFavourable := .no } : DirectTreatment).directDisadvantage.established false ∧
    ({ directTreatment with comparableSituation := .no } : DirectTreatment).directDisadvantage.established false := by
  decide

theorem pregnancy_is_direct_disadvantage_in_field_1_to_4 :
    pregnancyTreatment.pregnancyDisadvantage.established ∧
    ({ pregnancyTreatment with field := 5 } : DirectTreatment).pregnancyDisadvantage.established false ∧
    ({ pregnancyTreatment with field := 0 } : DirectTreatment).pregnancyDisadvantage.established false ∧
    ({ pregnancyTreatment with sexGround := .no } : DirectTreatment).pregnancyDisadvantage.established false := by
  decide

theorem indirect_disadvantage_unless_justified :
    neutralRule.justificationEstablished = .no ∧
    neutralRule.indirectDisadvantage.established ∧
    justifiedNeutralRule.justificationEstablished = .yes ∧
    justifiedNeutralRule.noIndirectDisadvantage.established ∧
    justifiedNeutralRule.indirectDisadvantage.established false ∧
    ({ neutralRule with
       legitimateAim := .unknown
       objectivelyJustified := .unknown
       appropriateAndNecessary := .unknown } : IndirectRule).indirectDisadvantage.established = false := by
  decide

theorem harassment_is_disadvantage_if_dignity_and_environment_affected :
    harassment.isDisadvantage.established ∧
    ({ harassment with unwantedConduct := .no } : Harassment).isDisadvantage.established false ∧
    ({ harassment with dignityViolated := .no } : Harassment).isDisadvantage.established false ∧
    ({ harassment with hostileEnvironment := .no } : Harassment).isDisadvantage.established false := by
  decide

theorem sexual_harassment_only_in_field_1_to_4 :
    sexualHarassment.isDisadvantage.established ∧
    ({ sexualHarassment with field := 5 } : SexualHarassment).isDisadvantage.established false ∧
    ({ sexualHarassment with field := 0 } : SexualHarassment).isDisadvantage.established false ∧
    ({ sexualHarassment with dignityViolated := .no } : SexualHarassment).isDisadvantage.established false := by
  decide

theorem instruction_counts_as_disadvantage :
    instruction.countsAsDisadvantage.established ∧
    employeeInstruction.inFieldInstruction.established ∧
    employeeInstruction.countsAsDisadvantage.established ∧
    instruction.inFieldInstruction.established false ∧
    ({ employeeInstruction with field := 5 } : Instruction).inFieldInstruction.established false := by
  decide

theorem justification_for_multiple_grounds_must_cover_all :
    multipleGrounds.justificationPossible.established ∧
    multipleGroundsUncovered.notJustifiedOnThatRoute.established ∧
    multipleGroundsUncovered.justificationPossible.established false ∧
    ({ multipleGrounds with grounds := 1 } : MultipleGrounds).justificationPossible.established false := by
  decide

theorem positive_measures_make_different_treatment_permissible :
    positiveMeasure.permissible.established ∧
    ({ positiveMeasure with suitable := .no } : PositiveMeasures).permissible.established false ∧
    ({ positiveMeasure with appropriate := .no } : PositiveMeasures).permissible.established false ∧
    ({ positiveMeasure with aimPreventOrCompensate := .no } : PositiveMeasures).permissible.established false := by
  decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"agg-definitions-" ++ id, description, findings, none, [],
    ["Grund, Vergleichssituation, Würde und Umfeld, Rechtfertigung, Feld nach § 2 Abs. 1 Nr. 1 bis 4 und Maßnahmenziel sind als festgestellte Merkmale (Evidence) gesetzt; die Würdigung im Einzelfall ist nicht abgebildet."]⟩

def cases : List PackageCase := [
  demo "direct" "Weniger günstige Behandlung wegen eines §-1-Grunds gegenüber einer vergleichbaren Situation."
    directTreatment.findings,
  demo "pregnancy" "Ungünstigere Behandlung einer Frau wegen Schwangerschaft in Bezug auf § 2 Abs. 1 Nr. 2."
    pregnancyTreatment.findings,
  demo "indirect" "Neutrale Teilzeitregel kann Personen wegen eines §-1-Grunds besonders benachteiligen; eine Rechtfertigung ist verneint."
    neutralRule.findings,
  demo "indirect-justified" "Dieselbe neutrale Regel ist durch ein rechtmäßiges Ziel sachlich gerechtfertigt und die Mittel sind angemessen und erforderlich."
    justifiedNeutralRule.findings,
  demo "harassment" "Unerwünschte Verhaltensweisen mit Grundbezug verletzen die Würde und schaffen ein gekennzeichnetes Umfeld."
    harassment.findings,
  demo "sexual" "Unerwünschtes sexuell bestimmtes Verhalten in Bezug auf § 2 Abs. 1 Nr. 2 verletzt die Würde."
    sexualHarassment.findings,
  demo "sexual-field-5" "Gleiches sexuell bestimmtes Verhalten, aber außerhalb von § 2 Abs. 1 Nr. 1 bis 4 (Feld 5)."
    (SexualHarassment.findings { sexualHarassment with field := 5 }),
  demo "instruction" "Eine Anweisung zur Benachteiligung aus einem §-1-Grund ist erteilt."
    instruction.findings,
  demo "instruction-employee-nr1-to-4" "Anweisung in Bezug auf § 2 Abs. 1 Nr. 3, einen Beschäftigten zu benachteiligen."
    employeeInstruction.findings,
  demo "multiple-grounds-covers-all" "Behandlung wegen zweier Gründe; die Rechtfertigung erstreckt sich auf beide."
    multipleGrounds.findings,
  demo "multiple-grounds-not-covers-all" "Behandlung wegen dreier Gründe; die Rechtfertigung erstreckt sich nicht auf alle Gründe."
    multipleGroundsUncovered.findings,
  demo "positive-measures" "Geeignete und angemessene Maßnahme, um bestehende Nachteile wegen eines §-1-Grunds auszugleichen."
    positiveMeasure.findings
]

end Examples

def package : Package := ⟨"definitions",
  "Begriffsbestimmungen, mehrgründige Behandlung und positive Maßnahmen nach §§ 3–5 AGG", Examples.cases⟩

end GermanLegalLean.AGG.Definitions
