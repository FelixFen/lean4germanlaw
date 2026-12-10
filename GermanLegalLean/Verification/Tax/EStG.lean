import GermanLegalLean.Statutes.EStG.Package

namespace GermanLegalLean.EStG

-- Eine ungeklärte Alternative hindert den Schluss aus der belegten Alternative nicht.
example : (unlimitedLiability ⟨.yes, .unknown, .yes⟩).supported = true := by decide

-- Eine offene Feststellung zum gewöhnlichen Aufenthalt ist keine Widerlegung.
example : let finding := unlimitedLiability ⟨.yes, .no, .unknown⟩
    finding.supported = false ∧ finding.guard.established false = false := by decide

example : (unlimitedLiability ⟨.no, .yes, .yes⟩).guard.established false = true := by decide

private def dutyStay : LocalResidenceFacts := {
  day := 1, place := "Bonn", placeInEStGInland := .yes, naturalPerson := .yes
  hasDwelling := .no, retainsAndUses := .no, dayWithinStay := .yes, stayInEStGInland := .yes
  stay := {
    present := .yes, moreThanTemporary := .no, inTerritory := .yes
    continuity := .onlyShortBreaks, duration := some ⟨6, true⟩, exclusivelyPrivate := .no }
}

/-- Die rückwirkende Zuordnung nach § 9 Satz 2 AO gilt ab Beginn der Spanne.
    Ein früherer Stichtag erhält aus derselben Spanne keine Stütze. -/
theorem stay_qualifies_only_within_period :
    (liabilityFromAO dutyStay).supported = true ∧
    (liabilityFromAO {dutyStay with dayWithinStay := .no}).guard.established false = true := by decide

theorem uncertain_domestic_dwelling :
    let finding := liabilityFromAO {dutyStay with
      hasDwelling := .yes, retainsAndUses := .unknown, dayWithinStay := .no}
    finding.supported = false ∧ finding.guard.established false = false := by decide

-- Gleiche Einkunftsart und gleicher Auslandsbezug, unterschiedliche Steuerpflicht bei Erzielung.
example : (incomeScope ⟨.rental, .yes, .yes, .no, .no⟩).supported = true ∧
    (incomeScope ⟨.rental, .yes, .no, .yes, .no⟩).guard.established false = true := by decide

example : let finding := incomeScope ⟨.trade, .yes, .no, .yes, .unknown⟩
    finding.supported = false ∧ finding.guard.established false = false := by decide

-- Der Geldeingang allein belegt keine Einkunftsart nach § 22.
example : let facts : IncomeFacts := ⟨.otherUnder22, .unknown, .yes, .no, .yes⟩
    (incomeScope facts).supported = false ∧ (incomeMethod facts).supported = false := by decide

end GermanLegalLean.EStG

#print axioms GermanLegalLean.EStG.unlimited_supported_iff
#print axioms GermanLegalLean.EStG.unlimited_refuted_iff
#print axioms GermanLegalLean.EStG.liability_from_ao_supported_iff
#print axioms GermanLegalLean.EStG.stay_qualifies_only_within_period
#print axioms GermanLegalLean.EStG.uncertain_domestic_dwelling
#print axioms GermanLegalLean.EStG.income_scope_supported_iff
#print axioms GermanLegalLean.EStG.income_scope_citation
#print axioms GermanLegalLean.EStG.profit_iff
#print axioms GermanLegalLean.EStG.surplus_iff
#print axioms GermanLegalLean.EStG.method_supported_iff
#print axioms GermanLegalLean.EStG.capital_deduction_reference_iff
