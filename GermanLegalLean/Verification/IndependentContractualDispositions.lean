import GermanLegalLean.Statutes.BGB.InheritanceContractDispositions

namespace GermanLegalLean.Verification.IndependentContractualDispositions

open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractDispositions
open InheritanceContractFormation (Contract Party)
open PerformanceBreach (Occurrence)

private def asParty (name : String) : Party := ⟨name,.testator,.personally name .yes,.yes,
  ⟨name,250,⟨some 49,.no,.no,.no,.no,.no⟩,.yes⟩,.yes,none⟩
private def a := asParty "Nadine Tews"
private def b := asParty "Robert Tews"
private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def writing : Contract :=
  ⟨"Erbvertrag LR-877","Vertragsakte LR-877",a,b,event "Abschluss V08" 250,960,.yes,.yes⟩
private def formed : ReviewedContract := .legallyAssessed writing .yes
private def legacy : InheritanceContractDispositions.Disposition := ⟨writing.id,"Klausel zur Musikbibliothek L61",.first,a.person,.legacy,.contractual .yes,.yes⟩
private def heir : InheritanceContractDispositions.Disposition := ⟨writing.id,"Vertragliche Erbeinsetzung W61",.second,b.person,.heirAppointment,.contractual .yes,.yes⟩
private def mapped : CorrespondingReview := ⟨formed,legacy,.legateePredeceases,.yes⟩
private def charge := {legacy with kind := .charge, clause := "Pflege des Instrumentenarchivs"}
private def chargeRelation : CorrespondingReview := ⟨formed,charge,.demandPerformanceOfCharge,.yes⟩
private def enforcement : ChargeEnforcement :=
  let review : TestamentaryDesignations.Evaluation := ⟨writing.caseId,"Vollziehung der Auflage",writing.asOf,.yes⟩
  let w : TestamentaryDesignations.Will := ⟨review,writing.id,a.person,InheritanceAcceptance.Observed.at 250⟩
  let subject : TestamentaryDesignations.Gift :=
    ⟨w,charge.clause,"Nachlass Nadine Tews",740,.yes,.yes,.unknown,.unknown⟩
  let i : TestamentaryLegacyAllocation.Scope := ⟨subject,charge.clause,"Archivpflege am Ort",.yes⟩
  ⟨⟨⟨i,.yes⟩,"Manuel Hinz","Gerd Luder",.yes⟩,⟨i.key,"Elin Reis",810,.coheir .yes⟩,.yes⟩
private def gift : ThirdPartyGift :=
  ⟨formed,legacy,"Marc Theesen","Ehe der Beteiligten S7",.spouses .yes,.yes⟩
private def erburst : Occurrence := event "Todesnachweis der Erblasserin T71" 740
private def predecease : Predecease :=
  ⟨writing.id,legacy.clause,gift.recipient,.yes,event "Todesnachweis des Bedachten T10" 600,
    a.person,erburst⟩
private def ending : Occurrence := event "Wirksame Auflösung der Beziehung R61" 500
private def relation : RelationEvidence :=
  ⟨gift.relationshipKey,a.person,b.person,erburst,.yes,.dissolved ending .yes⟩
private def refused : Retention :=
  ⟨writing.id,legacy.clause,gift.recipient,gift.relationshipKey,ending.name,ending.atTime,.no⟩
private def row (g : ThirdPartyGift) (s : RelationEvidence) (r : Option Retention)
    (branch : String) : Bool := (g.findings s r).any (fun f => f.id == branch && f.supported)
private def invalidId : String := "2279-third-party-clause-is-ineffective-for-the-verified-relationship-event"
private def retainsId : String := "2279-third-party-clause-is-retained-under-the-specific-counterfactual"
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 20000
set_option maxHeartbeats 52000000

theorem the_four_contractual_kinds_are_identified_by_author_and_the_currently_established_mode :
    (legacy.contractual formed permissionSource).established &&
    (heir.contractual formed permissionSource).established &&
    ({heir with kind := .charge}.contractual formed permissionSource).established &&
    ({heir with kind := .choiceOfSuccessionLaw}.contractual formed permissionSource).established &&
    ({heir with kind := .other}.contractual formed permissionSource).established false &&
    ({heir with mode := .unilateral}.contractual formed permissionSource).established false &&
    opened ({heir with mode := .unknown}.contractual formed permissionSource) &&
    ({heir with author := .first}.contractual formed permissionSource).established false &&
    ({heir with contract := "Andere notarielle Akte"}.contractual formed permissionSource).established false :=
  by decide +kernel

theorem the_predecease_rule_has_distinct_legatee_and_testator_inputs_and_does_not_apply_to_an_heir_appointment :
    (predecease.invalidates mapped).established &&
    ({predecease with legateesDeath.atTime := 770}.invalidates mapped).established false &&
    opened ({predecease with legateesDeath.atTime := 740}.invalidates mapped) &&
    disputed ({predecease with testatorsDeath.name := predecease.legateesDeath.name}.invalidates mapped) &&
    ({predecease with testator := b.person}.invalidates mapped).established false &&
    ({mapped with disposition := heir}.applies).established false :=
  by decide +kernel

theorem the_third_party_rule_preserves_only_the_exact_intended_clause_and_qualifies_the_actual_case :
    gift.applies2077.established &&
    ({gift with recipient := a.person}.applies2077).established false &&
    ({gift with relationship := .registeredLifePartners .yes}.applies2077).established &&
    ({gift with relationship := .engaged .yes}.applies2077).established &&
    ({relation with situation := .divorce (event "Eigener Antrag A1" 610) .yes .yes .yes}.ground gift).established &&
    ({relation with situation := .divorce (event "Nur fremder Antrag A2" 610) .no .yes .yes}.ground gift).established false &&
    row gift relation (some refused) invalidId &&
    row gift relation (some {refused with wouldStillMakeThisDispositionForThatSituation := .yes}) retainsId &&
    !(row gift relation (some {refused with event := "Fremde Auflösung"}) invalidId) :=
  by decide +kernel

theorem an_external_formation_assessment_cannot_overrule_explicit_incapacity_of_the_other_disposing_party :
    let incapacitated := {writing with second.actorCapacity.findings := ⟨some 49,.yes,.yes,.no,.no,.no⟩}
    let external : ReviewedContract := .legallyAssessed incapacitated .yes
    (incapacitated.second.eligibleTestator 250).established false &&
    disputed (external.qualifies permissionSource) &&
    opened (legacy.contractual external permissionSource) &&
    (legacy.contractual (.legallyAssessed writing .yes) permissionSource).established := by decide +kernel

theorem a_pure_choice_of_law_does_not_qualify_as_the_statutory_third_party_benefit :
    let choice := {gift with disposition.kind := .choiceOfSuccessionLaw}
    !choice.applies2077.established && !(row choice relation (some refused) invalidId) &&
    ({gift with disposition.kind := .heirAppointment}.applies2077).established :=
  by decide +kernel

theorem a_free_reference_does_not_expand_the_scoped_legatee_rule_to_an_heir :
    let byLabel := {mapped with disposition := heir,reference := .furtherReference "§ 2160 BGB"}
    opened byLabel.applies && ({mapped with disposition := heir}.applies).established false &&
    mapped.applies.established :=
  by decide +kernel

theorem shared_time_markers_are_open_and_two_opposed_relational_events_are_disputed :
    opened ({relation with situation := .dissolved {ending with atTime := 250} .yes}.ground gift) &&
    opened ({relation with death.atTime := 250}.bound gift) &&
    disputed ({relation with situation := .dissolved {ending with atTime := 220} .yes}.ground gift) :=
  by decide +kernel

theorem a_dissolution_is_disputed_with_the_same_event_id_as_the_earlier_contract_conclusion :
    let alias := {ending with name := writing.concluded.name}
    let lives := {relation with situation := .dissolved alias .yes}
    let revised := {refused with event := alias.name}
    writing.concluded.atTime < alias.atTime ∧
    disputed (lives.ground gift) = true ∧ row gift lives (some revised) invalidId = false := by decide +kernel

theorem contractual_charge_enforcement_reuses_the_statutory_roles_for_only_the_identified_clause :
    (enforcement.mayDemand chargeRelation).established &&
    (enforcement.mayDemand {chargeRelation with disposition.clause := "Anderer Teil des Erbvertrags"}).established false &&
    ({enforcement with applicant.role := .performanceBeneficiary}.mayDemand chargeRelation).established false &&
    ({enforcement with applicant.role := .competentAuthority .yes .yes}.mayDemand chargeRelation).established &&
    opened ({enforcement with applicant.role := .competentAuthority .yes .unknown}.mayDemand chargeRelation) := by decide +kernel

#print axioms contractual_charge_enforcement_reuses_the_statutory_roles_for_only_the_identified_clause
#print axioms the_four_contractual_kinds_are_identified_by_author_and_the_currently_established_mode
#print axioms the_predecease_rule_has_distinct_legatee_and_testator_inputs_and_does_not_apply_to_an_heir_appointment
#print axioms the_third_party_rule_preserves_only_the_exact_intended_clause_and_qualifies_the_actual_case
#print axioms an_external_formation_assessment_cannot_overrule_explicit_incapacity_of_the_other_disposing_party
#print axioms a_pure_choice_of_law_does_not_qualify_as_the_statutory_third_party_benefit
#print axioms a_free_reference_does_not_expand_the_scoped_legatee_rule_to_an_heir
#print axioms shared_time_markers_are_open_and_two_opposed_relational_events_are_disputed
#print axioms a_dissolution_is_disputed_with_the_same_event_id_as_the_earlier_contract_conclusion

end GermanLegalLean.Verification.IndependentContractualDispositions
