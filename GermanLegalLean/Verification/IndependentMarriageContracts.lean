import GermanLegalLean.Statutes.BGB.MarriageContractEffects
import GermanLegalLean.Statutes.BGB.MarriageContractPensions

namespace GermanLegalLean.Independent.MarriageContracts

open GermanLegalLean.BGB
open GermanLegalLean.BGB.MarriageContracts MarriageContractCare MarriageContractEffects MarriageContractPensions
open MarriageImpediments (Key)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 25000
set_option maxHeartbeats 38000000

private def spouses : Key := ⟨"Ehe Q87","Abel Voss","Mira Günther"⟩
private def couple : FamilySupport.Couple := ⟨spouses,219,580,.yes,.yes,.no⟩
private def agreement : Contract := ⟨spouses,"Ehevertrag B57",.known 219,580,.existing couple,.yes,.yes⟩
private def clause : Terms := ⟨agreement.id,"Aufhebung des bisherigen gesetzlichen Güterstands",.yes,[.endStatutory],.yes⟩
private def session := "Notarielle Sitzung L31"
private def appearance (side : String) (atTime : Tick := 219) : Appearance := ⟨side,side,session,.known atTime,.yes⟩
private def record : JointRecording :=
  ⟨agreement.id,session,"Notar Wendt","Urkunde J33",appearance spouses.first,appearance spouses.second,.yes⟩
private def form : FormRoute := .jointNotarial record
private def foreseen : Contract := {agreement with timing := .intended (.known 260) .yes}
private def foreign : Referral :=
  ⟨agreement.id,"Verweisung T84","Vergleichsrecht außerhalb des deutschen Gesetzesbestands",
    .foreign,.directlyDeterminesRegime,.yes⟩
private def content (kind : ArrangementKind := .fullyOrPartlyExcluded) : PensionArrangement := {
  contract := agreement.id
  clause := "Versorgung P56"
  item := "Beamtendienstliche Versorgung"
  kind
  concernsPensionEqualizationInThisAgreement := .yes
  legallyDefinedArrangementScope := .yes
  form
  contentControlSatisfied := .yes
  exerciseControlSatisfied := .yes
  rights := .noTransfersOrEstablishment .yes
  remainingValidityAndEnforceability := .yes}
private def provider (name : String) : ProviderApproval := ⟨(content .integratedIntoPropertyRules).clause,name,"Anrecht G4",.yes⟩
private def transfer : PensionArrangement := {content .integratedIntoPropertyRules with
  rights := .transferOrEstablish "Anrecht G4" [provider "Träger M6",provider "Träger H2"] .yes .yes}
private def capable : PersonFacts := ⟨some 46,.no,.no,.no,.no,.no⟩
private def personal (person : String) : SpouseParticipation := ⟨person,person,.personally,capable,.noneApplicable .yes⟩
private def guardian := "Freya Kohl"
private def order : Appointment := ⟨agreement.id,spouses.first,guardian,"Bestellung T43",.yes,.yes⟩
private def reserve : Reservation := .ordered agreement.id order.order "Vorbehalt G44" .yes
private def consent : Consent := ⟨agreement.id,spouses.first,guardian,"Bezeichnete Zustimmung S77",.known 240,.yes⟩
private def permit : CourtApproval := ⟨agreement.id,spouses.first,guardian,"Genehmigung N48",
  .guardianConsent consent.id,.known 250,.known 260,.yes⟩
private def afterConsent : SpouseParticipation :=
  {personal spouses.first with care := .appointed order reserve ⟨some consent,.yes⟩ ⟨some permit,.yes⟩}
private def acting : SpouseParticipation := {personal spouses.first with
  formActor := guardian
  participation := .byCaretaker guardian
  atConclusion := {capable with pathologicalDisorder := .yes,freeChoiceExcluded := .yes}
  care := .appointed order (.noApplicable .yes) ⟨none,.yes⟩
    ⟨some {permit with purpose := .representedConclusion},.yes⟩}
private def substantial := {clause with changes := [.excludeGainEqualization]}
private def productive := {clause with changes := [.modifyStatutory]}
private def alternativeTerms := {clause with changes := [.endStatutory,.chooseCommunity]}
private def model : OperativeAgreement := ⟨agreement,clause,form,personal spouses.first,personal spouses.second,
  .noRestrictiveReferrals .yes,.known 219,.yes,.yes,.yes⟩
private def shop := "Transportbedarf O. Waage"
private def sale : ProtectedSituation := .transaction "Geschäft R11" (.known 312) .yes
private def ruling : ProtectedSituation :=
  .judgment "Urteil U4" "Akte Z11" (.known 355) (.known 420) (.known 465) .yes
private def defense : ThirdPartyDefense :=
  ⟨agreement.id,spouses.second,shop,"Im Vertrag geänderte güterrechtliche Grenze",.yes,sale,
    ⟨agreement.id,sale.id,shop,312,.yes,.no⟩⟩
private def defendedJudgment : ThirdPartyDefense :=
  {defense with target := ruling,knowledge := ⟨agreement.id,ruling.id,shop,355,.no,.yes⟩}
private def date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d,0⟩
private def time (m : Moment) : Tick := m.tick?.getD 0
private def oldStart := time (date 2022 11 16)
private def oldView := time (date 2038 2 9)
private def oldContract : Contract :=
  {agreement with
    signed := .known oldStart
    asOf := oldView
    timing := .existing {couple with atTime := oldStart,asOf := oldView}}
private def old : OperativeAgreement := {model with
  contract := oldContract
  form := .jointNotarial {record with first := appearance spouses.first oldStart,second := appearance spouses.second oldStart}
  begins := .known oldStart}
private def archive (relevant invoked : Moment) : LegacyRegistration :=
  ⟨agreement.id,sale.id,"Altregister Blatt H41",.known (time (date 2022 12 15)),relevant,invoked,.yes,.yes⟩
private def pastDefense (m : Moment) : ThirdPartyDefense :=
  {defense with
    target := .transaction sale.id (.known (time m)) .yes
    knowledge := ⟨agreement.id,sale.id,shop,time m,.no,.no⟩}
private def management : ManagementTransfer := ⟨{couple with atTime := 480},"Überlassung L7","Wertpapierdepot D9",
  spouses.first,spouses.second,.known 370,.yes⟩
private def separation := "guetertrennung-bei-ausschluss-oder-aufhebung-des-gesetzlichen-gueterstands"
private def community := "vereinbarte-guetergemeinschaft-nach-den-nachfolgenden-vorschriften"
private def supported (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun r => r.id == id && r.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem existing_or_intended_marriage_and_joint_execution_are_separate_facts :
    (clause.bound agreement contractualFreedomSource).established ∧
    (clause.bound foreseen contractualFreedomSource).established ∧
    (foreseen.marriageInEffect contractualFreedomSource 259).established false ∧
    (foreseen.marriageInEffect contractualFreedomSource 260).established ∧
    (form.satisfied agreement).established ∧
    (FormRoute.satisfied (.jointNotarial {record with second.presentAt := .known 218}) agreement).established false ∧
    (FormRoute.satisfied (.jointNotarial {record with second.session := "Andere Sitzung"}) agreement).established false := by
  decide

theorem the_domestic_reference_rule_does_not_decide_the_independent_conflict_of_laws_question :
    let restrictions := fun r => Referral.restricts r agreement foreignSource (fun k =>
      match k with | .foreign => true | _ => false)
    (restrictions foreign).established ∧
    (restrictions {foreign with function := .incorporatedPartiesOwnTerm .yes}).established false ∧
    openGuard (restrictions {foreign with function := .seeksIndependentConflictOfLawsChoice}) ∧
    ({model with law := .individualReferral foreign .yes}.applies 385 foreignSource).established false := by
  decide

theorem pension_transfer_needs_each_specific_provider_and_both_material_controls :
    let withheld := RightsPlan.transferOrEstablish "Anrecht G4"
      [provider "Träger M6",{provider "Träger H2" with effectiveConsent := .no}] .yes .yes
    ((content .fullyOrPartlyExcluded).courtBound agreement).established ∧
    (transfer.courtBound agreement).established ∧
    ({transfer with rights := withheld}.courtBound agreement).established false ∧
    ({transfer with contentControlSatisfied := .no}.courtBound agreement).established false ∧
    openGuard ({transfer with exerciseControlSatisfied := .unknown}.courtBound agreement) ∧
    ({transfer with form := .clearlyMissing .yes}.courtBound agreement).established false := by
  decide

theorem personally_appointed_side_and_guardian_representation_require_the_appropriate_specific_authority :
    (afterConsent.reservationConsent agreement).established ∧
    (afterConsent.accepts agreement substantial 265).established ∧
    (afterConsent.accepts agreement substantial 259).established false ∧
    (afterConsent.accepts agreement productive 241).established ∧
    (acting.accepts agreement clause 266).established ∧
    ({acting with atConclusion := capable}.accepts agreement clause 266).established false ∧
    (acting.accepts agreement alternativeTerms 266).established false := by
  decide

theorem knowledge_and_gross_negligence_are_distinct_and_the_legal_judgment_must_be_final :
    (defense.allowed model).established ∧
    (defendedJudgment.allowed model).established ∧
    ({defendedJudgment with knowledge.grosslyNegligentlyUnawareOfExistence := .no}.allowed model).established false ∧
    openGuard ({defense with knowledge.knewExistenceOfAgreement := .unknown}.allowed model) ∧
    openGuard ({defense with knowledge.grosslyNegligentlyUnawareOfExistence := .yes}.allowed model) ∧
    openGuard ({defendedJudgment with target := .judgment ruling.id "Akte Z11" (.known 355) (.known 420) {} .yes}.allowed
      model) := by
  decide

theorem the_current_transition_cuts_off_new_events_and_late_invocation_separately_from_knowledge :
    let inTime := date 2027 12 31
    let tooLate := date 2028 1 1
    let valid := archive inTime (date 2037 12 31)
    (valid.supports (pastDefense inTime) old).established ∧
    ((pastDefense inTime).allowed old).established false ∧
    ((archive tooLate (date 2030 9 13)).supports (pastDefense tooLate) old).established false ∧
    ((archive inTime (date 2038 1 1)).supports (pastDefense inTime) old).established false ∧
    ({valid with legallyRetainsItsEffect := .no}.supports (pastDefense inTime) old).established false ∧
    ({pastDefense tooLate with knowledge.knewExistenceOfAgreement := .yes}.allowed old).established := by
  decide

theorem trust_withdrawal_for_good_reason_and_regime_fallback_are_effects_of_different_objects :
    let restriction := ManagementRestriction.byContract model management.id .yes
    supported (management.rules restriction .yes) "widerruf-der-verwaltung-aus-wichtigem-grund-zulaessig" ∧
    !supported (management.rules restriction .no) "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig" ∧
    supported (management.rules (.onlyInformal "Mündlicher Hinweis" .yes) .no)
      "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig" ∧
    supported (model.regimeRules (.noDifferent .yes)) separation ∧
    supported ({model with terms := alternativeTerms}.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)) community ∧
    !supported ({model with terms := alternativeTerms}.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)) separation := by
  decide

private def disputedGuard (g : Guard) : Bool := openGuard g && g.gaps.any (·.evidence == .disputed)

theorem operative_matrimonial_effect_is_never_reported_before_the_intended_marriage :
    let before := {model with contract := foreseen}
    let ready := {before with begins := .known 260}
    (before.applies 290 statutorySeparationSource).established false ∧
    !(before.regimeRules (.noDifferent .yes)).any (fun row => row.id == separation && row.supported) ∧
    (ready.applies 259 statutorySeparationSource).established false ∧
    (ready.applies 260 statutorySeparationSource).established ∧
    (ready.regimeRules (.noDifferent .yes)).any (fun row =>
      row.id == separation && row.eventAt == some 260 && row.supported) := by
  decide

theorem the_reservation_exists_independently_of_a_guardians_conflict :
    let conflicted := {personal spouses.first with
      care := .appointed {order with noRepresentativeConflictInThisMatter := .no} reserve ⟨none,.yes⟩ ⟨none,.yes⟩}
    let claimsConsent := {conflicted with
      care := .appointed {order with noRepresentativeConflictInThisMatter := .no} reserve
        ⟨some consent,.yes⟩ ⟨some permit,.yes⟩}
    (conflicted.reservationConsent agreement).established ∧
    (conflicted.accepts agreement substantial 270).established false ∧
    (claimsConsent.reservationConsent agreement).established ∧
    (claimsConsent.accepts agreement substantial 270).established false ∧
    (afterConsent.accepts agreement substantial 270).established := by
  decide

theorem late_or_unrelated_knowledge_evidence_does_not_exclude_prior_knowledge_by_itself :
    let laterMatter := {defendedJudgment with
      knowledge.atTime := 465
      knowledge.knewExistenceOfAgreement := .yes
      knowledge.grosslyNegligentlyUnawareOfExistence := .no}
    openGuard (laterMatter.allowed model) ∧
    openGuard ({defendedJudgment with knowledge.third := "Fremde Person"}.allowed model) ∧
    ({defendedJudgment with knowledge.grosslyNegligentlyUnawareOfExistence := .no}.allowed model).established false ∧
    (defendedJudgment.allowed model).established := by
  decide

theorem historic_registry_requires_a_pre_abolition_entry_of_its_own :
    let inTime := date 2027 4 9
    let row := archive inTime (date 2030 7 1)
    let afterAbolition := {row with recorded := .known (time (date 2024 6 10))}
    (row.supports (pastDefense inTime) old).established ∧
    ({row with recorded := .known (time (date 2022 12 31))}.supports (pastDefense inTime) old).established ∧
    ({row with recorded := .known (time (date 2023 1 1))}.supports (pastDefense inTime) old).established false ∧
    (afterAbolition.supports (pastDefense inTime) old).established false := by
  decide

theorem established_community_and_contradictory_fallback_evidence_do_not_activate_two_property_regimes :
    let chosen := {model with terms := alternativeTerms}
    let conflicting := chosen.regimeRules (.providesDifferent "Gütergemeinschaft" .no)
    let stable := chosen.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)
    conflicting.any (fun b => b.id == separation && disputedGuard b.guard) ∧
    !supported conflicting separation ∧
    supported stable community ∧ !supported stable separation := by
  decide

#print axioms existing_or_intended_marriage_and_joint_execution_are_separate_facts
#print axioms the_domestic_reference_rule_does_not_decide_the_independent_conflict_of_laws_question
#print axioms pension_transfer_needs_each_specific_provider_and_both_material_controls
#print axioms personally_appointed_side_and_guardian_representation_require_the_appropriate_specific_authority
#print axioms knowledge_and_gross_negligence_are_distinct_and_the_legal_judgment_must_be_final
#print axioms the_current_transition_cuts_off_new_events_and_late_invocation_separately_from_knowledge
#print axioms trust_withdrawal_for_good_reason_and_regime_fallback_are_effects_of_different_objects
#print axioms operative_matrimonial_effect_is_never_reported_before_the_intended_marriage
#print axioms the_reservation_exists_independently_of_a_guardians_conflict
#print axioms late_or_unrelated_knowledge_evidence_does_not_exclude_prior_knowledge_by_itself
#print axioms historic_registry_requires_a_pre_abolition_entry_of_its_own
#print axioms established_community_and_contradictory_fallback_evidence_do_not_activate_two_property_regimes

end GermanLegalLean.Independent.MarriageContracts
