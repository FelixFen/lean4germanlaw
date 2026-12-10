import GermanLegalLean.Statutes.BGB.PartnershipHeirOptionCases
import GermanLegalLean.Statutes.BGB.PartnershipSubsequentLiabilityCases

namespace GermanLegalLean.Verification.IndependentPartnershipExitTransitionsRetest

open BGB
open BGB.PartnershipMembershipTermination
open BGB.PartnershipHeirOption
open BGB.PartnershipSubsequentLiability
open BGB.PartnershipMembershipTerminationCases.Fixtures
open BGB.PartnershipMembershipTerminationCases (ordinaryNotice modifiedPurpose majorityNotice privateCreditor)
open BGB.PartnershipHeirOptionCases (heirCase originalWindow request refusal successionTime oldDebt)
open BGB.PartnershipSubsequentLiabilityCases (amountReview noRegister formerClaim partialAck)

set_option maxRecDepth 19000
set_option maxHeartbeats 2300000

private def disputed (g : Guard) : Bool := g.premises.any (fun p => p.evidence == Evidence.disputed)

theorem heir_option_checks_separate_application_exit_devolution_and_debt_events :
    let incompatibleNotice := {refusal with exitNotice.received.name := request.issued.name}
    let incompatibleDebt := {oldDebt with debt.createdPosition.recognized.name := successionTime.name}
    (refusal.authorized heirCase originalWindow matter).established = true ∧
    (oldDebt.limited heirCase originalWindow matter).established = true ∧
    disputed (incompatibleNotice.authorized heirCase originalWindow matter) = true ∧
    (incompatibleNotice.authorized heirCase originalWindow matter).established = false ∧
    disputed (incompatibleDebt.limited heirCase originalWindow matter) = true ∧
    (incompatibleDebt.limited heirCase originalWindow matter).established = false := by decide +kernel

theorem modified_ordinary_right_needs_a_concrete_valid_rule_and_minor_cannot_exercise_the_adult_option :
    let unsupportedModification := {ordinaryNotice with terms := .statutoryAfterReview .no}
    let beforeAge := {majorityNotice with notice.issued.atTime := majorityNotice.attainedMajority.atTime - 1}
    (unsupportedModification.modifiedRoute matter).established = false ∧
    (unsupportedModification.modifiedRoute matter).established false = false ∧
    (modifiedPurpose.modifiedRoute matter).established = true ∧
    (ordinaryNotice.statutoryRoute matter).established = true ∧
    (majorityNotice.allowed matter).established = true ∧
    (beforeAge.allowed matter).established false = true := by decide +kernel

theorem equal_age_and_declaration_markers_need_a_specific_ordering_record :
    let equalMark := {majorityNotice with notice.issued.atTime := majorityNotice.attainedMajority.atTime}
    (equalMark.allowed matter).established = false ∧ (equalMark.allowed matter).established false = false ∧
    ({equalMark with alreadyOfAgeAtIssuanceAtSharedMarker := .yes}.allowed matter).established = true := by decide +kernel

theorem claimant_notice_cannot_use_the_earlier_enforcement_attempts_identity :
    let inconsistent := {privateCreditor with notice.issued.name := privateCreditor.tried.act.name}
    (privateCreditor.canGiveNotice matter).established = true ∧
    disputed (inconsistent.canGiveNotice matter) = true ∧
    (inconsistent.canGiveNotice matter).established = false := by decide +kernel

theorem precisely_conflicting_acknowledgement_cannot_decide_entitlement_but_separate_act_can :
    let a := amountReview "Anerkannter Teilabschnitt A" 350
    let opposing := {partialAck with correctEffectAgainstThisPersonForThisClaimAndExtent := .no}
    let challenged := {a with preservation := [partialAck,opposing]}
    let additional := {partialAck with act := event "Anderes zugeordnetes fortbestehendes schriftliches Anerkenntnis" 575}
    (a.continues matter).established = true ∧
    disputed (challenged.continues matter) = true ∧
    (challenged.continues matter).established = false ∧
    (challenged.continues matter).established false = false ∧
    ({challenged with preservation := additional :: challenged.preservation}.continues matter).established = true := by decide +kernel

theorem insufficient_negative_register_history_leaves_the_clock_open :
    let shortHistory := match noRegister.passage with
      | .ordinary ex p _ subject => {noRegister with passage := .ordinary ex p (.absentThrough formerClaim 370 .yes) subject}
      | _ => noRegister
    (noRegister.continues matter).established = true ∧
    (shortHistory.continues matter).established = false ∧
    (shortHistory.continues matter).established false = false := by decide +kernel

#print axioms heir_option_checks_separate_application_exit_devolution_and_debt_events
#print axioms modified_ordinary_right_needs_a_concrete_valid_rule_and_minor_cannot_exercise_the_adult_option
#print axioms equal_age_and_declaration_markers_need_a_specific_ordering_record
#print axioms claimant_notice_cannot_use_the_earlier_enforcement_attempts_identity
#print axioms precisely_conflicting_acknowledgement_cannot_decide_entitlement_but_separate_act_can
#print axioms insufficient_negative_register_history_leaves_the_clock_open

end GermanLegalLean.Verification.IndependentPartnershipExitTransitionsRetest
