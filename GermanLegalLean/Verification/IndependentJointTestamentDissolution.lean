import GermanLegalLean.Statutes.BGB.JointTestamentDissolution

namespace GermanLegalLean.Verification.IndependentJointTestamentDissolution

open GermanLegalLean.BGB
open GermanLegalLean.BGB.InheritanceAcceptance (Observed)
open GermanLegalLean.BGB.JointTestamentDissolution
open GermanLegalLean.BGB.JointTestamentForms (JointInstrument)
open GermanLegalLean.BGB.TestamentaryConditionsAndStatus
open GermanLegalLean.BGB.TestamentaryDesignations (Gift Will)
open GermanLegalLean.BGB.TestamentaryDesignations.Execution (Facts)

private def first : Will :=
  ⟨⟨"Akte N31 gemeinsamer Wille","Auflösung vor Erbfall und unabhängige Einzelverfügungen",910,.yes⟩,
    "Gemeinschaftliches Testament N31","Milena Jessen",Observed.at 240⟩
private def second : Will := {first with testator := "Frank Jessen",executed := Observed.at 275}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def couple : JointInstrument :=
  ⟨personal first,personal second,"Wirksam geschlossene Ehe N31",.spouses .yes,.yes⟩
private def opening : Gift :=
  ⟨first,"Vermächtnis N31-2 an die Waldgemeinde","Nachlass Milena Jessen",650,.yes,.yes,.no,.no⟩
private def dissolution : Relationship.Dissolution :=
  ⟨couple.relation,first.testator,second.testator,Observed.at 490,.yes⟩
private def settled : JointTestamentDissolution.Review :=
  ⟨.separatelyChecked couple .yes,.first,opening,.dissolved dissolution,.yes⟩

private def library : DispositionRef := ⟨first.id,opening.clause,first.testator,.yes⟩
private def art : DispositionRef := ⟨first.id,"Zuwendung an das Archiv in Heidehof",second.testator,.yes⟩
private def intent (d : DispositionRef) (value : Evidence) : IntentionEvidence :=
  ⟨couple.relation,first.id,d.author,d.disposition,.dissolvedMarriage,.dissolutionAt 490,value⟩
private def clauses : ContentReview := ⟨settled,[library,art],.yes,[intent library .no,intent art .yes]⟩
private def proceduralStep (kind : Relationship.FilingKind) (person : String := first.testator) : Relationship.CourtStep :=
  ⟨couple.relation,"Verfahren beim Familiengericht N31",person,kind,Observed.at 590,.yes⟩
private def track : Relationship.Track :=
  ⟨couple.relation,first.testator,second.testator,"Verfahren beim Familiengericht N31",some opening.deathAt,.yes,
    some (proceduralStep .divorceApplication),none,.yes⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 23500
set_option maxHeartbeats 43000000

theorem actual_dissolution_and_qualifying_proceedings_before_the_first_death_are_separate :
    let onlyPartner := {track with ownApplication := some (proceduralStep .divorceApplication second.testator)}
    let consenting := {track with ownApplication := none,consent := some (proceduralStep .divorceConsent)}
    let annul := {track with ownApplication := some (proceduralStep .annulmentApplication)}
    let later := {dissolution with effective := Observed.at 752}
    let unresolved := {track with substantiveRequirementsAtDeath := .unknown}
    settled.generalEffect.established ∧
    ({settled with breakdown := .dissolved later}.generalEffect).established false ∧
    ({settled with breakdown := .divorce track}.generalEffect).established ∧
    ({settled with breakdown := .divorce onlyPartner}.generalEffect).established false ∧
    ({settled with breakdown := .divorce consenting}.generalEffect).established ∧
    ({settled with breakdown := .annulment consenting}.generalEffect).established false ∧
    ({settled with breakdown := .annulment annul}.generalEffect).established ∧
    opened ({settled with breakdown := .divorce unresolved}.generalEffect) :=
  by decide +kernel

theorem the_preservation_of_a_precisely_bound_disposition_does_not_spread_to_another_one :
    let mismatched := {intent art .yes with situation := .dissolutionAt 480}
    let uncertain := {clauses with intention := [intent library .no,mismatched]}
    let opposed := {clauses with intention := [intent library .no,intent art .yes,intent art .no]}
    (clauses.retained art).established ∧
    (clauses.retained library).established false ∧
    (clauses.ineffectivePart library).established ∧
    clauses.ineffectiveInEntirety.established false ∧
    opened (uncertain.retained art) ∧ disputed (opposed.retained art) ∧
    opened ({clauses with entireDispositionInventoryExamined := .unknown,intention := [intent library .no,intent art .no]}.ineffectiveInEntirety) :=
  by decide +kernel

theorem a_first_death_with_no_arbitrarily_selected_legacy_still_supports_the_general_effect :
    let withoutSingleClause := {settled with opening.clauseIdentified := .no}
    let report := {clauses with case := withoutSingleClause}
    settled.generalEffect.established ∧ (clauses.retained art).established ∧
    withoutSingleClause.opening.deathEstablished == .yes ∧
    withoutSingleClause.generalEffect.established ∧ (report.retained art).established ∧
    ({withoutSingleClause with opening.deathEstablished := .no}.generalEffect).established false :=
  by decide +kernel

theorem a_known_omitted_disposition_disputes_the_total_review_but_individual_retention_still_holds :
    let incompleteClaimedComplete := {clauses with dispositions := [library]}
    disputed incompleteClaimedComplete.ineffectiveInEntirety ∧
    opened incompleteClaimedComplete.ineffectiveInEntirety ∧
    ({incompleteClaimedComplete with
      intention := [intent library .no,{intent art .yes with testament := "Andere Urkunde"}]}).ineffectiveInEntirety.established ∧
    (incompleteClaimedComplete.retained art).established ∧
    !(incompleteClaimedComplete.findings.any (fun row => row.id == "2268-identified-disposition-retained-despite-marital-breakdown" &&
      row.guard.established)) :=
  by decide +kernel

theorem a_real_dissolution_record_is_accepted_in_either_order_of_the_two_parties :
    let reverse := {dissolution with testator := second.testator,partner := first.testator}
    settled.generalEffect.established ∧
    ({settled with breakdown := .dissolved reverse}.generalEffect).established ∧
    ({settled with breakdown := .dissolved {reverse with testator := "Eine dritte Person"}}.generalEffect).established false :=
  by decide +kernel

theorem a_qualified_registered_partnership_has_an_explicit_open_dissolution_regime_in_this_package :
    let registered := {couple with couple := .registeredPartners .yes}
    let convertedCase := {settled with original := .separatelyChecked registered .yes}
    (registered.qualified entireSource).established ∧ opened convertedCase.generalEffect :=
  by decide +kernel

#print axioms actual_dissolution_and_qualifying_proceedings_before_the_first_death_are_separate
#print axioms the_preservation_of_a_precisely_bound_disposition_does_not_spread_to_another_one
#print axioms a_first_death_with_no_arbitrarily_selected_legacy_still_supports_the_general_effect
#print axioms a_known_omitted_disposition_disputes_the_total_review_but_individual_retention_still_holds
#print axioms a_real_dissolution_record_is_accepted_in_either_order_of_the_two_parties
#print axioms a_qualified_registered_partnership_has_an_explicit_open_dissolution_regime_in_this_package

end GermanLegalLean.Verification.IndependentJointTestamentDissolution
