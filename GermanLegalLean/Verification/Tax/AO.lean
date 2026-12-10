import GermanLegalLean.Statutes.AO.Package

namespace GermanLegalLean.AO

private def shortVisit : Stay :=
  { present := .yes, inTerritory := .yes, moreThanTemporary := .yes,
    continuity := .uninterrupted, duration := some ⟨12, false⟩, exclusivelyPrivate := .yes }

/-- Selbst bei einschlägiger Privatausnahme bleibt Satz 1 selbständig prüfbar. -/
theorem visitAtOneYear :
    (privateException shortVisit).established = true ∧
    (deemedFromStart shortVisit).established false = true ∧
    (ordinaryStay shortVisit.present shortVisit.moreThanTemporary).established = true := by decide

theorem visitBeyondOneYear :
    (deemedFromStart {shortVisit with duration := some ⟨12, true⟩}).established = true := by decide

theorem sixMonthBoundary :
    let nonPrivate := {shortVisit with exclusivelyPrivate := .no, continuity := .onlyShortBreaks}
    (deemedFromStart {nonPrivate with duration := some ⟨6, false⟩}).established false = true ∧
    (deemedFromStart {nonPrivate with duration := some ⟨6, true⟩}).established = true := by decide

theorem unresolvedPurpose :
    let s := {shortVisit with exclusivelyPrivate := .unknown}
    (deemedFromStart s).established = false ∧
    (deemedFromStart s).established false = false := by decide

theorem separateStays :
    let separated := {shortVisit with duration := some ⟨13, false⟩, continuity := .separateStays}
    (deemedFromStart separated).established false = true := by decide

#print axioms GermanLegalLean.AO.domicile_iff
#print axioms GermanLegalLean.AO.ordinaryStay_iff
#print axioms GermanLegalLean.AO.StayDuration.exceeds_iff
#print axioms GermanLegalLean.AO.privateException_iff
#print axioms GermanLegalLean.AO.deemedFromStart_iff
#print axioms GermanLegalLean.AO.shortBreaks_do_not_change_deeming
#print axioms GermanLegalLean.AO.visitAtOneYear
#print axioms GermanLegalLean.AO.visitBeyondOneYear
#print axioms GermanLegalLean.AO.sixMonthBoundary
#print axioms GermanLegalLean.AO.unresolvedPurpose
#print axioms GermanLegalLean.AO.separateStays

end GermanLegalLean.AO
