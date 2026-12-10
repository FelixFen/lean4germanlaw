import GermanLegalLean.Statutes.BGB.PartnershipDerivativeAction

namespace GermanLegalLean.Verification.IndependentPartnershipDerivativeAction

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipDerivativeAction
open PartnershipManagement PartnershipMemberContributions
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 15000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Regenholz Handels-GbR","Tatsächlich wirksamer Grundvertrag R1"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Wirksamer Gesellschaftsvertrag" 90,["Mara","Boris","Teo"],"Gemeinsame Holzwerkstatt",340,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Belegter gemeinsamer Außenwille" 103,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def inward := {will with participationAsSociety := .no, servesOnlyRelationsAmongMembers := .yes}
private def internalCompany := {c with actual := .found (some inward)}
private def roster : Members := ⟨r,200,built.founders,.yes⟩
private def claim : UnderlyingClaim := ⟨r,"Noch konkret zugewiesene Gesellschaftsforderung C42",.member "Teo" .yes,.yes⟩
private def managersAtOmission : ManagementAt :=
  ⟨⟨r,150,built.founders,.yes⟩,150,.statutoryAll (.noOperativeDeviation r (.chapter .section715) 150 .yes)⟩
private def omission : Omission :=
  ⟨r,claim.claimId,"Boris",e "Rechtlich festgestelltes pflichtwidriges Unterlassen" 150,managersAtOmission,.yes,.yes,.yes⟩
private def power : ActionPower := ⟨200,"Mara",claim,roster,omission,.yes,.unknown⟩
private def withheld := {power with failure := {omission with failedToPursueInBreachOfDuty := .unknown}}
private def permittedOmission := {power with failure := {omission with failedToPursueInBreachOfDuty := .no}}
private def noOwnRequest := {power with privateEnforcementOnBehalfOfSociety := .no}

theorem enforcement_in_ones_own_name_requires_an_actual_corporate_claim_and_breach_by_the_responsible_member :
    (power.mayPursue c).established ∧ unresolved (withheld.mayPursue c) ∧
    (permittedOmission.mayPursue c).established false ∧ (noOwnRequest.mayPursue c).established false ∧
    (power.mayPursue internalCompany).established false ∧
    ({power with claim := {claim with defendant := .member "Teo" .no}}.mayPursue c).established false :=
  by decide +kernel

private def plainThird (knowledge : Datum (Evidence × Evidence)) : ActionPower :=
  {power with claim := {claim with defendant := .thirdParty "Lieferant Krüger" knowledge}}

theorem the_third_party_must_have_either_knowingly_learned_of_or_participated_in_the_specific_managers_omission :
    ((plainThird (.found (.yes,.no))).mayPursue c).established ∧
    ((plainThird (.found (.no,.yes))).mayPursue c).established ∧
    ((plainThird (.found (.no,.no))).mayPursue c).established false ∧
    unresolved ((plainThird (.found (.no,.unknown))).mayPursue c) ∧
    ({plainThird (.found (.yes,.no)) with failure := {omission with attributableOmissionAffectsKnownDefendantPosition := .no}}.mayPursue c).established false :=
  by decide +kernel

private def beforeFormation := {power with failure := {omission with
  remainsRecognizableIn := e "Behauptete Nichtverfolgung einer eigenen Gesellschaftsforderung vor ihrem Gesellschaftsvertrag" 71}}
private def outsiderManager := {power with failure := {omission with managingMember := "Externer beauftragter Betriebsleiter"}}

private def formerResponsible := {power with members := {roster with people := ["Mara","Leonie","Teo"]}}

theorem legally_recognizable_omission_requires_real_existence_and_the_responsible_members_role_at_that_time :
    disputed (beforeFormation.mayPursue c) ∧
    (outsiderManager.mayPursue c).established false ∧
    (formerResponsible.mayPursue c).established :=
  by decide +kernel

private def filed : FiledSuit := ⟨power,"Landgericht Berg","Az 77 C42",e "Tatsächlicher Klageeingang" 200,.yes⟩
private def doubtfulSuit := {filed with power := withheld}
private def givenStatus : ProceduralStatus := ⟨filed.file,claim.claimId,e "Gericht hat in dieser Klage Termin bestimmt" 210,.yes,.unknown⟩
private def forOpening : SocietyNotice :=
  ⟨filed.file,claim.claimId,power.wouldActAsPlaintiff,r.company,e "Gesellschaft tatsächlich über die Klage unterrichtet" 206,.filed,.yes,.yes,.unknown⟩
private def forStatus := {forOpening with topic := .status givenStatus, received := e "Mitglied informiert die Gesellschaft über den feststehenden Termin" 214}
private def toCourt : CourtNotice :=
  ⟨filed.file,power.wouldActAsPlaintiff,filed.court,e "Mitteilung an das Gericht nach der Unterrichtung" 218,.yes,.unknown⟩
private def courtTooSoon := {toCourt with received := e "Dem Gericht genannte spätere Gesellschaftsmitteilung" 212}
private def courtWithAliasedStatusKey := {toCourt with received := e givenStatus.identifiedUpdate.name 218}

theorem notices_to_the_company_and_court_are_timed_distinctly_and_survive_uncertainty_about_the_merits_of_the_filed_suit :
    (filed.mayBePursued c).established ∧
    unresolved (doubtfulSuit.mayBePursued c) ∧
    (doubtfulSuit.owesFilingNotice c).established ∧
    (doubtfulSuit.owesStatusNotice c givenStatus).established ∧
    (doubtfulSuit.courtMustEncourageNotice c).established ∧
    (forOpening.fulfilledPromptly filed c).established ∧
    (forStatus.fulfilledPromptly filed c).established ∧
    unresolved ({forStatus with legallyPromptForThisTopic := .unknown}.fulfilledPromptly filed c) ∧
    (toCourt.fulfilled filed forStatus c).established ∧
    (courtTooSoon.fulfilled filed forStatus c).established false :=
  by decide +kernel

theorem inconsistent_dates_for_one_jointly_relevant_procedural_event_are_disputed :
    disputed (courtWithAliasedStatusKey.fulfilled filed forStatus c) :=
  by decide +kernel

private def restriction : ContractRestriction :=
  ⟨r,e "Spätere tatsächlich vereinbarte ausschließende Klausel" 125,"Verzicht auf jede gesetzliche Gesellschafterklage",.yes,.yes⟩
private def finding : Judgment :=
  ⟨filed.file,filed.court,claim.claimId,e "Rechtskraft setzt für diesen Betrag ein" 280,"Primärforderung EUR 4.200",.yes,.unknown⟩

theorem an_unlawful_clause_and_a_final_judgment_on_a_specific_part_have_precisely_different_effects :
    (restriction.invalid c 200).established ∧
    (restriction.invalid internalCompany 200).established false ∧
    (finding.bindsSociety filed c "Primärforderung EUR 4.200").established ∧
    (finding.bindsSociety filed c "Eine in derselben Klage nicht entschiedene Zinsposition").established false ∧
    ({finding with finalAt := {finding.finalAt with established := .no}}.bindsSociety filed c "Primärforderung EUR 4.200").established false :=
  by decide +kernel

#print axioms enforcement_in_ones_own_name_requires_an_actual_corporate_claim_and_breach_by_the_responsible_member
#print axioms the_third_party_must_have_either_knowingly_learned_of_or_participated_in_the_specific_managers_omission
#print axioms legally_recognizable_omission_requires_real_existence_and_the_responsible_members_role_at_that_time
#print axioms notices_to_the_company_and_court_are_timed_distinctly_and_survive_uncertainty_about_the_merits_of_the_filed_suit
#print axioms inconsistent_dates_for_one_jointly_relevant_procedural_event_are_disputed
#print axioms an_unlawful_clause_and_a_final_judgment_on_a_specific_part_have_precisely_different_effects

end GermanLegalLean.Verification.IndependentPartnershipDerivativeAction
