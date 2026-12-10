import GermanLegalLean.Statutes.BGB.DeathConditionalGifts
import GermanLegalLean.Statutes.BGB.TestamentaryFreedom

namespace GermanLegalLean.Verification.IndependentTestamentaryGiftsAndFreedom

open GermanLegalLean GermanLegalLean.BGB
open DeathConditionalGifts TestamentaryFreedom
open GiftAgreementAndForm (GiftRef GiftPromise)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open InheritanceContractChallenge.Examples (syntheticAttempt)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def stamp (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,0⟩
private def time (d : Std.Time.Day.Ordinal) : Tick := (stamp d).tick?.getD 0
private def atDate (label : String) (d : Std.Time.Day.Ordinal) : Occurrence := ⟨label,time d,.yes⟩
private def ref : GiftRef := ⟨"Besondere Schenkung G101","Schenkerin V103","Beschenkter P104","Konkret erwähnte zusammengehörige Manuskripte G105"⟩
private def declaration := atDate "Persönliche Abgabe und Bindung der schenkweisen Erklärung G106" 6
private def promise : GiftPromise :=
  ⟨ref,"Schenkungsversprechen G107","Übertragung des vollständig bezeichneten Bestands",.giftPromise,.occurred (stamp 6),.yes,.yes⟩
private def key : GiftIdentity := ⟨ref,promise.declaration,declaration.name⟩
private def granted : ConditionalGift := ⟨promise,⟨ref,stamp 20,.yes⟩,declaration,⟨key,ref.donee,ref.donor,.yes⟩⟩
private def noPerformance : CompleteAbsence := ⟨key,time 20,.yes⟩
private def absent : CompletionFile := {noDelivery := some noPerformance}
private def conveyance := atDate "Vollständige Übertragung dieser Manuskripte G119" 12
private def delivery : CompletedGift := ⟨key,ref.subject,conveyance,
  ⟨ref,promise.declaration,promise.promisedPerformance,.occurred (stamp 12),.yes⟩,.providedByDonorDuringLife ref.donor .yes .yes⟩
private def supplied : CompletionFile := {delivery := some delivery}
private def reviewOfPerformance : InterVivosReview := ⟨key,conveyance.name,⟨ref,.occurred (stamp 12),.yes,.yes,.yes,.no⟩,
  ⟨ref,.occurred (stamp 6),.yes⟩,
  some ⟨ref,promise.declaration,.occurred (stamp 6),.yes,{jointNotarialRecording := .no,judicialSettlement := .no}⟩⟩
private def separateDeath := atDate "Nachgewiesener späterer Tod der Schenkerin G121" 10
private def surviving : SurvivalEvidence := ⟨key,ref.donor,ref.donee,separateDeath,
  some (atDate "Späterer Tod des Bedachten G125" 14),.unknown⟩
private def lateAttribution (documented : Evidence) : Attribution :=
  .laterCompletion ref.donor separateDeath (atDate "Rechtlich ausreichender persönlicher Vollzugsakt der Geberin G127" 8) documented
private def earlyDeath := atDate "Belegter Tod vor persönlich aufgenommenem Versprechen G129" 4
private def sourceMismatch (c : CompletedGift) : CompletionFile :=
  let acts := atDate "Behauptete vorbereitende Vorkehrung G130" 2
  {delivery := some {c with attribution := .laterCompletion ref.donor earlyDeath acts .yes}}

private def deed := (syntheticAttempt 155 177 184 700).matter
private def document := deed.agreement.document
private def instrument : AgreementInstrument := ⟨⟨document.caseId,"Unabhängiger Test einer Mischurkunde",document.asOf,.yes⟩,
  document.id,"Konkrete notarielle Urschrift T103",document.first.person,document.second.person,document.concluded,.yes⟩
private def pledge : Part := ⟨instrument.review.caseId,instrument.agreement,instrument.original,instrument.formation.name,
  "Versprechensklausel G137","Bindung zu einem separaten künftigen Testierakt über das bezeichnete Haus"⟩
private def obligation (a : Action) : Undertaking := ⟨pledge,instrument.second,instrument.first,"Bestimmtes Grundstück G138",a,.yes,.yes⟩
private def present : ActualDisposition := ⟨{pledge with
  clause := deed.disposition.clause
  legalScope := "Echte vertragsmäßig getroffene Verfügung neben der Verpflichtungsklausel"},deed.agreement,deed.disposition,.yes⟩

set_option maxRecDepth 28000
set_option maxHeartbeats 95000000

theorem the_correctly_attributed_survival_condition_selects_the_regime_for_all_three_gratuitous_types :
    (granted.inheritanceRules absent).established ∧
    ( {granted with promise.kind := .independentDebtPromise}.inheritanceRules absent).established ∧
    ( {granted with promise.kind := .debtAcknowledgment}.inheritanceRules absent).established ∧
    ( {granted with condition.thisSurvivalIsALegalConditionForTheGratuitousPromise := .no}.inheritanceRules absent).established false ∧
    ( {granted with promise.classEstablished := .no}.inheritanceRules absent).established false ∧
    ( {granted with condition.survivalOf := "Nur eine andere dritte Person"}.inheritanceRules absent).established false ∧
    unresolved (granted.inheritanceRules {}) := by decide +kernel

theorem actual_performance_needs_the_subject_and_donor_and_can_be_analysed_under_gift_law :
    (granted.interVivosRules supplied).established ∧
    (granted.inheritanceRules supplied).established false ∧
    (reviewOfPerformance.giftEstablished granted supplied).established ∧
    (reviewOfPerformance.healed granted supplied).established ∧
    unresolved (granted.interVivosRules {supplied with noDelivery := some noPerformance}) ∧
    disputed (granted.interVivosRules {supplied with noDelivery := some noPerformance}) ∧
    unresolved (granted.interVivosRules {delivery := some {delivery with assetTransferred := "Verwechslungsfähiger anderer Bestand"}}) ∧
    unresolved (granted.interVivosRules {delivery := some {delivery with attribution := .providedByDonorDuringLife "Dritte" .yes .yes}}) :=
  by decide +kernel

theorem completion_after_death_needs_a_legally_sufficient_attributable_act :
    (granted.interVivosRules {delivery := some {delivery with attribution := lateAttribution .yes}}).established ∧
    unresolved (granted.interVivosRules {delivery := some {delivery with attribution := lateAttribution .unknown}}) ∧
    (surviving.conditionSatisfied granted).established ∧
    ( {surviving with doneeDeath := some (atDate "Empfänger stirbt früher" 9)}.conditionSatisfied granted).established false ∧
    unresolved ({surviving with doneeDeath := some (atDate "Zeitlicher Unterschied zum Tod der Schenkerin unklar" 10)}.conditionSatisfied granted) :=
  by decide +kernel

theorem confirmed_donor_death_before_the_declared_promise_disputes_the_later_completion_rule :
    earlyDeath.atTime < declaration.atTime ∧
    unresolved (granted.interVivosRules (sourceMismatch delivery)) ∧
    disputed (granted.interVivosRules (sourceMismatch delivery)) := by decide +kernel

theorem a_contradictory_death_disputes_the_inheritance_regime_even_without_actual_performance :
    let contradiction := {surviving with donorDeath := atDate declaration.name 4}
    let findings := granted.findings absent (some contradiction)
    findings.any (fun row => row.id == "2301-law-for-dispositions-on-death-applies-to-the-unperformed-survival-conditioned-promise" && unresolved row.guard && disputed row.guard) ∧
    findings.any (fun row => row.id == "2301-the-survival-condition-is-factually-satisfied" && disputed row.guard) := by decide +kernel

theorem each_contractually_required_testamentary_act_is_separate_from_the_current_disposition :
    (obligation .make |>.voidAgreement instrument).established ∧
    (obligation .refrainFromMaking |>.voidAgreement instrument).established ∧
    (obligation .revoke |>.voidAgreement instrument).established ∧
    (obligation .refrainFromRevoking |>.voidAgreement instrument).established ∧
    (present.alreadyMade instrument).established ∧
    (ClassifiedContent.voidForThisClause (.alreadyMade present) instrument).established false ∧
    (ClassifiedContent.voidForThisClause (.promised (obligation .make)) instrument).established ∧
    (ClassifiedContent.voidForThisClause (.nonbinding pledge .yes) instrument).established false := by decide +kernel

theorem another_original_and_merely_hypothetical_duties_do_not_supply_the_result :
    ( {obligation .make with part.original := "Fremde notarielle Urschrift"}.voidAgreement instrument).established false ∧
    ( {obligation .revoke with promisingParty := "Dritte künftig bedachte Person"}.voidAgreement instrument).established false ∧
    ( {obligation .make with concernsADispositionOnDeath := .no}.voidAgreement instrument).established false ∧
    unresolved ({obligation .make with thereIsAPositiveContractualDutyToActOrRefrain := .unknown}.voidAgreement instrument) ∧
    unresolved (ClassifiedContent.voidForThisClause (.unknown pledge) instrument) := by decide +kernel

theorem a_foreign_death_is_irrelevant_and_shared_marks_leave_the_proven_gift_act_open :
    let foreign : DonorDeath := ⟨key,"Unbeteiligte andere Person",earlyDeath⟩
    let unknownOrder : DonorDeath := ⟨key,ref.donor,⟨"Gemeinsame Zeitmarke in der echten Urkunde",declaration.atTime,.yes⟩⟩
    (granted.inheritanceRules {absent with additionalDeathReports := [foreign]}).established ∧
    unresolved (granted.inheritanceRules {absent with additionalDeathReports := [unknownOrder]}) ∧
    !(disputed (granted.inheritanceRules {absent with additionalDeathReports := [unknownOrder]})) := by decide +kernel

#print axioms a_foreign_death_is_irrelevant_and_shared_marks_leave_the_proven_gift_act_open
#print axioms the_correctly_attributed_survival_condition_selects_the_regime_for_all_three_gratuitous_types
#print axioms actual_performance_needs_the_subject_and_donor_and_can_be_analysed_under_gift_law
#print axioms completion_after_death_needs_a_legally_sufficient_attributable_act
#print axioms confirmed_donor_death_before_the_declared_promise_disputes_the_later_completion_rule
#print axioms a_contradictory_death_disputes_the_inheritance_regime_even_without_actual_performance
#print axioms each_contractually_required_testamentary_act_is_separate_from_the_current_disposition
#print axioms another_original_and_merely_hypothetical_duties_do_not_supply_the_result

end GermanLegalLean.Verification.IndependentTestamentaryGiftsAndFreedom
