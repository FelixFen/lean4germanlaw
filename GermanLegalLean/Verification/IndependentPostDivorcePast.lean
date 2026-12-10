import GermanLegalLean.Statutes.BGB.PostDivorcePast

namespace GermanLegalLean.Verification.IndependentPostDivorcePast

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩


open PostDivorcePast

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)
private def disclosure : Trigger := ⟨claim,"Konkretes gesetzliches Auskunftsverlangen A33",.disclosure,.known 541,.yes,
  some ⟨525,559,.yes,.yes⟩⟩
private def delayed : Trigger := ⟨claim,"Verzug bezüglich dieser Leistung V88",.default,.known 522,.yes,none⟩
private def lawsuit : Trigger := ⟨claim,"Zugestellte Klage betreffend exakt denselben Anspruch K131",.pendency,.known 618,.yes,none⟩
private def trueHistory (xs : List Trigger) : TriggerHistory := ⟨claim,xs,.yes⟩
private def incomplete (xs : List Trigger) : TriggerHistory := ⟨claim,xs,.unknown⟩
private def pleaded : Assertion := ⟨claim,655,.yes⟩
private def already : PendencyHorizon := ⟨lawsuit,530,.yes,.no⟩
private def basis : Assessment := ⟨trueHistory [disclosure,delayed,lawsuit],pleaded,none,.yes,some already,.fulfillment,.yes⟩

theorem independent_trigger_kinds_keep_the_actual_effective_date_and_the_prior_monthly_entitlement :
    (delayed.fromEvent at530).established ∧
    (disclosure.fromEvent at530).established false ∧ (disclosure.fromMonth at530).established ∧
    ({disclosure with month := some ⟨525,559,.yes,.no⟩}.fromMonth at530).established false ∧
    disputed ({disclosure with month := some ⟨520,538,.yes,.yes⟩}.fromMonth at530) ∧
    pending ({disclosure with month := none}.fromMonth at530) ∧
    (basis.recover at530).established ∧
    ({basis with underlyingPastPerformanceOrDamageGround := .no, relief := .damagesForNonperformance}.recover at530).established false :=
  by decide

private def item : SpecialNeed := ⟨claim,"Außergewöhnlicher einmaliger Sonderbedarf G12",.known 530,.yes,.yes,some 630,.yes⟩
private def beforeExpiry := {pleaded with atTime := 625}
private def qualifyingDefault := {delayed with effective := .known 608}
private def tooLateDefault := {delayed with effective := .known 632}
private def justDisclosure := {disclosure with effective := .known 608}

theorem a_special_need_after_its_year_requires_timely_default_or_pendency_not_a_disclosure_request :
    (item.character at530).established ∧
    (item.withinFirstYear at530 beforeExpiry (trueHistory [])).established ∧
    (item.withinFirstYear at530 pleaded (trueHistory [qualifyingDefault])).established ∧
    (item.withinFirstYear at530 pleaded (trueHistory [lawsuit])).established ∧
    (item.withinFirstYear at530 pleaded (trueHistory [tooLateDefault,justDisclosure])).established false ∧
    pending (item.withinFirstYear at530 pleaded (incomplete [justDisclosure])) ∧
    ({item with irregular := .no}.character at530).established false ∧
    ({item with exceptionallyHighForThisClaim := .no}.character at530).established false :=
  by decide

private def outsideYear := {already with firstDateNotMoreThanYearBeforePendency := 531}
private def evasive := {outsideYear with deliberatelyEvadedThisPastPerformance := .yes}

theorem exact_annual_boundary_and_distinct_intent_evidence_change_the_temporal_permission :
    (already.permits at530).established ∧
    (outsideYear.permits at530).established false ∧
    (evasive.permits at530).established ∧
    pending ({outsideYear with deliberatelyEvadedThisPastPerformance := .unknown}.permits at530) ∧
    ({outsideYear with trigger := delayed}.permits at530).established false :=
  by decide

private def contradictingDefault := {delayed with legallyQualifiesForThisClaim := .no}
private def incompatiblePendency := {already with trigger.effective := .known 681, firstDateNotMoreThanYearBeforePendency := 540}
private def reversedHorizon := {basis with pendency := some incompatiblePendency}
private def contestedHistory := {basis with history := trueHistory [delayed,contradictingDefault,lawsuit]}

private def defaultFinding := "post-divorce-past-trigger-" ++ delayed.kind.code ++ "-" ++ delayed.reference
private def independentEarlier := {delayed with reference := "Unabhängiger gesicherter zweiter Verzug Z19", effective := .known 525}
private def withAnotherTrigger := {contestedHistory with history := trueHistory [delayed,contradictingDefault,lawsuit,independentEarlier]}

theorem conflicting_copies_cannot_replace_a_known_trigger_or_the_exact_pendency :
    disputed (contestedHistory.regularRoute at530) ∧
    ((contestedHistory.rules at530).filter (·.id == defaultFinding)).length = 1 ∧
    (contestedHistory.rules at530).any (fun branch => branch.id == defaultFinding && disputed branch.guard) ∧
    (withAnotherTrigger.regularRoute at530).established ∧
    (withAnotherTrigger.rules at530).any (fun branch => branch.id == defaultFinding && disputed branch.guard) ∧
    (basis.horizon at530).established ∧ disputed (reversedHorizon.horizon at530) ∧
    disputed (reversedHorizon.recover at530) ∧ (reversedHorizon.regularRoute at530).established :=
  by decide

#print axioms independent_trigger_kinds_keep_the_actual_effective_date_and_the_prior_monthly_entitlement
#print axioms a_special_need_after_its_year_requires_timely_default_or_pendency_not_a_disclosure_request
#print axioms exact_annual_boundary_and_distinct_intent_evidence_change_the_temporal_permission
#print axioms conflicting_copies_cannot_replace_a_known_trigger_or_the_exact_pendency

end GermanLegalLean.Verification.IndependentPostDivorcePast
