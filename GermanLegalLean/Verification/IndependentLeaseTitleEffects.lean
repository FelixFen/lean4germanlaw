import GermanLegalLean.Statutes.BGB.LeaseSecurityAndTransferNotice
import GermanLegalLean.Statutes.BGB.LeaseRentAfterTransfer
import GermanLegalLean.Statutes.BGB.LeaseEncumbrances

namespace GermanLegalLean.BGB.IndependentLeaseTitleEffects

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open LeaseTermEndAndRenewal (LeaseEnding CivilOccurrence)
open PerformanceBreach (Occurrence)
open ResidentialLeaseTransfer (Review Tenancy Acquisition ChangeRef Nonperformance LiabilityRelease KnowledgeNotice FirstOpportunity Termination)
open LeaseSecurityAndTransferNotice LeaseRentAfterTransfer LeaseEncumbrances
open Std.Time

private def day := PlainDate.ofYearMonthDayClip
private def date (m : Month.Ordinal) (d : Day.Ordinal) := day 2028 m d
private def civil (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨date m d, 0⟩
private def atDate (m : Month.Ordinal) (d : Day.Ordinal) : Tick := (civil m d).tick?.getD 0
private def ev (id : String) (month : Month.Ordinal) (d : Day.Ordinal) : Occurrence :=
  ⟨id, atDate month d, .yes⟩
private def occurred (id : String) (month : Month.Ordinal) (d : Day.Ordinal) : CivilOccurrence :=
  ⟨ev id month d, civil month d⟩

private def asOf := atDate 12 20
private def originalKey : LeaseRef := ⟨"Miete R3", "Wiesenweg 17", "Aylin", "Caro"⟩
private def initialLease : LeaseContext :=
  ⟨originalKey, ev "Vertrag" 1 4, ⟨atDate 2 10, some (atDate 12 1), asOf, .yes⟩,
    asOf, .residential, .yes, .yes, .yes⟩
private def initial : Tenancy :=
  ⟨initialLease, ⟨originalKey, originalKey.thing, ev "Besitz vom ersten Vermieter" 2 10, .yes⟩, asOf⟩
private def acquisition (t : Tenancy) (who id : String) (m : Month.Ordinal) (d : Day.Ordinal) : Acquisition :=
  ⟨⟨t.lease.key, who, id, atDate m d⟩, "Parzelle S/34 I", occurred id m d, .yes, .assessed .yes⟩
private def first (d : Day.Ordinal := 16) : Review :=
  let change := acquisition initial "Deniz" "Grundbuchumschreibung B42" 6 d
  ⟨initial, change, ⟨change.change.atTime, some (atDate 9 20), asOf, .yes⟩⟩
private def r := first 16
private def following (a : Acquisition) (t : Tenancy) : Tenancy :=
  let key := a.change.followingLease
  {t with lease := {t.lease with key := key}, handover := {t.handover with lease := key}}
private def good (g : Guard) := g.established
private def bad (g : Guard) := g.established false
private def openGuard (g : Guard) := !good g && !bad g

private def kaution : Security := ⟨r.acquisition.change,"Kaution K56",ev "Sicherheit nachweislich erbracht" 1 21,.yes,.yes⟩
private def endOfRent : LeaseEnding :=
  ⟨⟨r.acquisition.change.followingLease, initialLease.formation.atTime, "Ende Nr.8"⟩,
    occurred "Beendigung" 12 1,"Wirksame Frist",.yes,.yes⟩
private def refund : ReturnReview := ⟨r.acquisition.change,kaution.id,endOfRent,.no,.yes⟩

private def notice : Announcement :=
  ⟨originalKey,"Mitteilung M1",originalKey.landlord,originalKey.tenant,"Deniz",
    ev "Abgabe der Mitteilung" 6 16,ev "Zugang beim Mieter" 6 17,.yes,.yes⟩
private def consent : WithdrawalConsent := ⟨notice.id,"Widerruf W6","Deniz",ev "Zustimmung" 7 3,.yes⟩
private def withdrawal : Withdrawal :=
  ⟨originalKey,notice.id,consent.withdrawal,notice.landlord,notice.addressedTenant,
    ev "Zugang des Widerrufs" 7 4,.yes,⟨some consent,.yes⟩⟩

private def rent (q : Review) (m : Month.Ordinal) (due : Tick := atDate 7 2) : RentPortion :=
  ⟨q.acquisition.change,"Miete P9",date m 1,.found due,.yes⟩
private def disposition (q : Review) (m : Month.Ordinal) : PriorDisposition :=
  ⟨rent q m,"Vorausabtretung E14",originalKey.landlord,ev "Abtretung vollendet" 6 1,.yes⟩
private def buyerKnowledge : DispositionKnowledge :=
  ⟨r.acquisition.change,"Vorausabtretung E14",r.acquisition.change.acquirer,r.acquisition.change.atTime,.yes⟩

private def tenantLearned (d : Day.Ordinal) : TenantKnowledge :=
  ⟨r.acquisition.change,originalKey.tenant,.learned (occurred "Verlässliche Kenntnis der Umschreibung" 6 d) .yes⟩
private def beforeLearning (m : Month.Ordinal := 7) : RentTransaction :=
  ⟨rent r m,"Zahlung Z4",originalKey.tenant,originalKey.landlord,ev "Zahlung empfangen" 6 17,.yes⟩
private def setoff : SetoffReview :=
  ⟨⟨rent r 7,"Rückforderung Z15",originalKey.tenant,originalKey.landlord,
    ev "Forderung erworben" 6 5,.found (atDate 6 17),.yes⟩,atDate 6 17,.yes,.yes⟩

private def burden : Encumbrance :=
  ⟨originalKey,"Nießbrauch N7","Emre",ev "Eintragung des dinglichen Rechts" 5 18,.yes⟩
private def exercised : Exercise :=
  ⟨originalKey,burden.right,burden.beneficiary,ev "Rechtsausübung" 5 22,"Nutzung der Wohnung",.deprivation,.yes⟩
private def early := acquisition initial "Deniz" "Erste Übertragung vor Schlüsselübergabe" 1 27
private def promise (t : Tenancy) (a : Acquisition) (m : Month.Ordinal := 1) (d : Day.Ordinal := 18) : Assumption :=
  ⟨t.lease.key,a.change.acquirer,t.lease.key.landlord,a.change.id,ev "Erfüllungsübernahme" m d,.yes⟩
private def earlySale : BeforeDelivery := ⟨initial,.sale early,promise initial early,.yes⟩

private def intermediateTenant := following r.acquisition initial
private def nextTitle := acquisition intermediateTenant "Gül" "Weitere Übertragung" 9 20
private def next : Review :=
  ⟨intermediateTenant,nextTitle,⟨nextTitle.change.atTime,none,asOf,.yes⟩⟩
private def onward : FurtherReview := ⟨r,[],.sale next⟩
private def defaulted : Nonperformance :=
  ⟨⟨nextTitle.change,"Reparatur S",ev "Vertragliche Instandsetzung fällig" 10 2,.yes⟩,
    ev "Reparatur blieb aus" 10 21,.yes,.found 15000,.yes⟩

set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

theorem security_passes_on_qualified_transfer_and_refund_is_secondary_after_lease_end :
    good (kaution.passes r) ∧ good (refund.secondaryDuty kaution r) ∧
    bad ({refund with tenantCanRecoverFromAcquirer := .yes}.secondaryDuty kaution r) ∧
    openGuard ({refund with tenantCanRecoverFromAcquirer := .unknown}.secondaryDuty kaution r) ∧
    bad ({refund with endOfLease.definitiveAfterConsideringContinuation := .no}.secondaryDuty kaution r) ∧
    bad ({kaution with actuallyProvidedToPreviousLandlord := .no}.passes r) ∧
    bad (kaution.passes {r with acquisition.proof := .assessed .no}) := by decide

theorem notice_binds_for_rent_even_without_transfer_and_withdrawal_needs_the_named_party :
    let noTransfer := {r with acquisition.proof := .assessed .no}
    let wrongTenant := {notice with addressedTenant := "Andere Mieterin"}
    let wrongConsent := {withdrawal with consent := ⟨some {consent with consenting := "Andere Person"},.yes⟩}
    let noConsent := {withdrawal with consent := ⟨none,.yes⟩}
    bad noTransfer.enters ∧ good (notice.binds noTransfer.tenancy) ∧ bad (wrongTenant.binds initial) ∧
    good (withdrawal.effective notice initial) ∧ bad (wrongConsent.effective notice initial) ∧
    good (notice.continuesToBind initial ⟨some noConsent,.yes⟩) ∧
    bad (notice.continuesToBind initial ⟨some withdrawal,.yes⟩) := by decide

theorem prior_disposition_depends_on_the_fifteenth_and_the_buyers_actual_knowledge :
    let day15 := first 15
    good ((disposition r 6).sameMonth r) ∧
    good ((disposition r 7).nextMonth r) ∧
    bad ((disposition day15 7).nextMonth day15) ∧
    good ((disposition r 8).laterWithKnowledge r buyerKnowledge) ∧
    bad ((disposition r 8).laterWithKnowledge r {buyerKnowledge with actualKnowledge := .no}) ∧
    openGuard ((disposition r 8).laterWithKnowledge r {buyerKnowledge with actualKnowledge := .unknown}) := by decide

theorem knowledge_proved_only_a_day_later_leaves_knowledge_at_transfer_open :
    let later := {buyerKnowledge with verifiedAt := atDate 6 17}
    openGuard ((disposition r 8).laterWithKnowledge r later) := by decide

theorem tenant_transactions_use_the_knowledge_month_the_actual_counterparty_and_the_bar :
    let known := tenantLearned 18
    let monthTooLate := beforeLearning 8
    let knowingly := {beforeLearning 7 with tookPlace := ev "Erst danach gezahlt" 6 19}
    let wrongPayee := {beforeLearning 7 with counterpart := "Unbeteiligte Person"}
    good ((beforeLearning 7).extension r known) ∧ good ((beforeLearning 7).effective r known) ∧
    bad (monthTooLate.effective r known) ∧ good (knowingly.excluded r known) ∧
    bad (knowingly.effective r known) ∧ bad (wrongPayee.effective r known) := by decide

theorem both_setoff_exclusions_operate_independently_and_rent_maturity_equality_is_allowed :
    let knew := tenantLearned 18
    let tooLate := {setoff with counterclaim.acquired := ev "Zession nach Kenntnis" 6 19}
    let dueLate := {setoff with counterclaim.dueAt := .found (atDate 7 3)}
    let equalRent := {setoff with counterclaim.dueAt := .found (atDate 7 2)}
    good (setoff.permitted r knew) ∧
    good (tooLate.afterKnowledgeAcquisition r knew) ∧ bad (tooLate.lateMaturity r knew) ∧
    bad (tooLate.permitted r knew) ∧
    bad (dueLate.afterKnowledgeAcquisition r knew) ∧ good (dueLate.lateMaturity r knew) ∧
    bad (dueLate.permitted r knew) ∧
    bad (equalRent.lateMaturity r knew) ∧ good (equalRent.permitted r knew) := by decide

theorem unresolved_same_time_order_keeps_the_knowledge_exclusions_open :
    let knows := tenantLearned 16
    let simultaneous := {beforeLearning 6 with tookPlace := ev "Gleiche Zeitmarke wie Umschreibung und Kenntnis" 6 16}
    let laterAcquisitionSameMark := {setoff with
      counterclaim.acquired := ev "Gleiche Zeitmarke wie erste Kenntnis" 6 16
      paymentAssessmentAt := atDate 6 15}
    openGuard (simultaneous.effective r knows) ∧ openGuard (laterAcquisitionSameMark.permitted r knows) := by decide

theorem actual_exercise_and_binding_disposition_are_distinct_from_promises_and_partial_use :
    let restriction := {exercised with impact := .restriction}
    let noExercise := {exercised with occurs.established := .no}
    let onlyPromise := {burden with legallyEncumbersThisDwelling := .no}
    let salePromise := {early with proof := .assessed .no}
    let wrongAssumption := {earlySale with assumed.promisedTo := originalKey.tenant}
    good (exercised.deprivesAfterHandover burden initial) ∧
    good (restriction.restrictsAfterHandover burden initial) ∧
    bad (restriction.deprivesAfterHandover burden initial) ∧
    bad (noExercise.deprivesAfterHandover burden initial) ∧
    bad (exercised.deprivesAfterHandover onlyPromise initial) ∧
    good earlySale.saleApplies ∧ bad ({earlySale with disposition := .sale salePromise}.saleApplies) ∧
    bad wrongAssumption.saleApplies := by decide

theorem expired_lease_without_handover_does_not_enter_on_title_transfer :
    let expired := {initial with
      lease.period := ⟨atDate 1 5, some (atDate 1 20), asOf, .yes⟩
      handover.event.established := .no}
    let candidates := {earlySale with tenancy := expired}
    bad (expired.overlaps early.change.atTime assumptionSource) ∧ bad candidates.saleApplies := by decide

theorem ordinary_further_alienation_connects_the_chain_and_only_damages_owed_by_successor :
    let noNotice : LiabilityRelease := {notified := ⟨none,.yes⟩}
    let wrongful := {defaulted with lossOwedByAcquirerForThisNonperformance := .no}
    let furtherRight := {burden with lease := intermediateTenant.lease.key, created := ev "Neue Belastung" 8 11}
    good onward.correspondence ∧ good (onward.backstop defaulted) ∧
    good (onward.liabilityAfterNotice defaulted noNotice) ∧
    bad (onward.backstop wrongful) ∧
    good ({onward with disposition := .burden intermediateTenant furtherRight}.correspondence) := by decide

theorem early_sale_with_two_assumptions_enters_on_further_transfer :
    let initialReview : Review := ⟨initial,early,⟨early.change.atTime,some (atDate 1 30),asOf,.yes⟩⟩
    let middle := following early initial
    let terminal := acquisition middle "Gül" "Weitere Umschreibung vor Schlüsselübergabe" 1 30
    let terminalReview : Review := ⟨middle,terminal,⟨terminal.change.atTime,none,asOf,.yes⟩⟩
    let terminalAssumed : BeforeDelivery := ⟨middle,.sale terminal,promise middle terminal 1 29,.yes⟩
    let chain : FurtherReview := ⟨initialReview,[],.sale terminalReview⟩
    good earlySale.saleApplies ∧ good terminalAssumed.saleApplies ∧
    good (chain.correspondence [earlySale,terminalAssumed]) ∧ openGuard (chain.correspondence [earlySale]) := by decide

theorem incompatible_previous_ownership_end_leaves_further_transfer_disputed :
    let extended := {r with ownership.endsBefore := some (atDate 10 13)}
    let contradictory := {onward with firstTransfer := extended}
    openGuard contradictory.correspondence ∧
    (extended.landlordAt (atDate 9 21) [next]).isNone := by decide

theorem liability_and_termination_follow_the_current_landlord_even_after_two_early_transfers :
    let initialReview : Review := ⟨initial,early,⟨early.change.atTime,some (atDate 1 30),asOf,.yes⟩⟩
    let middle := following early initial
    let terminal := acquisition middle "Gül" "Weitere Umschreibung vor Schlüsselübergabe" 1 30
    let terminalReview : Review := ⟨middle,terminal,⟨terminal.change.atTime,none,asOf,.yes⟩⟩
    let terminalAssumed : BeforeDelivery := ⟨middle,.sale terminal,promise middle terminal 1 29,.yes⟩
    let chain : FurtherReview := ⟨initialReview,[],.sale terminalReview⟩
    let proofs := [earlySale,terminalAssumed]
    let loss : Nonperformance := ⟨⟨terminal.change,"Reparatur S",ev "Instandsetzung fällig" 3 2,.yes⟩,
      ev "Reparatur blieb aus" 3 21,.yes,.found 15000,.yes⟩
    let communicated : KnowledgeNotice := ⟨early.change,originalKey.landlord,originalKey.tenant,
      ev "Mitteilung des ursprünglich Eigentümers" 2 20,ev "Erst dadurch tatsächliche Kenntnis" 2 20,.yes,.yes⟩
    let window : FirstOpportunity := ⟨early.change,atDate 2 20,atDate 3 4,atDate 6 1,.yes⟩
    let noTermination : LiabilityRelease := ⟨⟨some communicated,.yes⟩,some window,⟨none,.yes⟩⟩
    let correctExit : Termination := ⟨early.change,originalKey.tenant,terminal.change.acquirer,
      ev "Kündigung rechtzeitig empfangen" 3 2,window.earliestLegalEnd,.yes⟩
    let maintained := {noTermination with termination := ⟨some correctExit,.yes⟩}
    let wrongExit := {correctExit with legalRecipient := early.change.acquirer}
    let wrongRecipient := {noTermination with termination := ⟨some wrongExit,.yes⟩}
    good (chain.backstop loss proofs) ∧
    bad (chain.liabilityAfterNotice loss noTermination [] proofs) ∧
    good (chain.liabilityAfterNotice loss maintained [] proofs) ∧
    bad (chain.liabilityAfterNotice loss wrongRecipient [] proofs) := by decide

#print axioms security_passes_on_qualified_transfer_and_refund_is_secondary_after_lease_end
#print axioms notice_binds_for_rent_even_without_transfer_and_withdrawal_needs_the_named_party
#print axioms prior_disposition_depends_on_the_fifteenth_and_the_buyers_actual_knowledge
#print axioms knowledge_proved_only_a_day_later_leaves_knowledge_at_transfer_open
#print axioms tenant_transactions_use_the_knowledge_month_the_actual_counterparty_and_the_bar
#print axioms both_setoff_exclusions_operate_independently_and_rent_maturity_equality_is_allowed
#print axioms unresolved_same_time_order_keeps_the_knowledge_exclusions_open
#print axioms actual_exercise_and_binding_disposition_are_distinct_from_promises_and_partial_use
#print axioms expired_lease_without_handover_does_not_enter_on_title_transfer
#print axioms ordinary_further_alienation_connects_the_chain_and_only_damages_owed_by_successor
#print axioms early_sale_with_two_assumptions_enters_on_further_transfer
#print axioms incompatible_previous_ownership_end_leaves_further_transfer_disputed

#print axioms liability_and_termination_follow_the_current_landlord_even_after_two_early_transfers

end GermanLegalLean.BGB.IndependentLeaseTitleEffects
