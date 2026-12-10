import GermanLegalLean.Statutes.BGB.HolidayWithdrawalConsequences

namespace GermanLegalLean.Verification.IndependentHolidayWithdrawalConsequences

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.HolidayRightsContracts (Accommodation TimeshareTerms)
open GermanLegalLean.BGB.HolidayWithdrawalAndPayments
open GermanLegalLean.BGB.HolidayWithdrawalConsequences
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time

private def on (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2038 8 day,0⟩
private def tick (day : Day.Ordinal) : Tick := (on day).tick?.getD 0
private def event (day : Day.Ordinal) (name : String) : DatedOccurrence :=
  ⟨⟨name,tick day,.yes⟩,on day,.yes⟩

private def guest := "Jannis Voss"
private def business := "Zeiten am Meer GmbH"
private def deal := "Ferienwohnrecht Rackwitz 71"
private def ref : ContractRef := ⟨deal,guest,business⟩
private def cabin : Accommodation := .partOfMovable "Urlaubsfloß M4" "Einheit U71" .yes

private def contractContext : HolidayRightsContracts.ContractContext :=
  ⟨⟨deal,guest,business,tick 6,.yes,.yes,.given .yes,.given .yes,.yes⟩,tick 29,
    some (event 6 "Ferienrecht abgeschlossen")⟩

private def terms : TimeshareTerms := {
  price := ⟨deal,guest,.yes⟩
  grant := .promised .yes
  duration := ⟨.legalMonths 28 .yes,[],.yes⟩
  dwelling := .direct cabin
  title := .otherRight
  conveyedThisLegalUseRight := .yes
  repeatedlyUsable := .yes
  useForOvernightStays := .yes
  period := .specified }

private def subject (config : TimeshareTerms) : HolidayWithdrawalAndPayments.Subject :=
  ⟨⟨contractContext,"Übernachtungsrecht Wochenendfloß",.timeshare config⟩,.timeshare⟩

private def document (kind : ReadingPacket) (d : DatedOccurrence) : DeliveryHistory :=
  .firstProven (.external ⟨ref,guest,d.occurrence.name,kind,d,.yes,.yes,.yes,.unknown,none⟩)
private def clock : WithdrawalClock := {
  main := {
    subject := subject terms
    formation := .mainAgreementOnly .yes
    contractDocument := ⟨some ⟨ref,"Abschrift Rackwitz",guest,event 6 "Vertragsabschrift übernommen",.yes,none⟩,.yes⟩
    priorInformation := document .priorInformation (event 3 "Merkblatt vollständig übergeben")
    advisory := document .withdrawalAdvisory (event 4 "Widerrufsinformation vollständig übergeben") }
  pairing := .independent .yes
  calendar := ⟨.other,.other,[]⟩ }

private def received := event 14 "Brief mit dem Widerruf eingegangen"
private def act : WithdrawalAct := {
  contract := ref
  id := "Widerrufsbrief U71-W"
  consumer := guest
  trader := business
  dispatched := event 13 "Brief mit dem Widerruf versandt"
  form := {
    readable := .yes
    declarantNamed := .yes
    declarationOnMedium := .yes
    personallyAddressed := .yes
    sufficientlyAccessibleRetention := .yes
    unchangedReproduction := .yes }
  clearlyWithdrawsThisContract := .yes
  receipt := ⟨some ⟨ref,"Widerrufsbrief U71-W",business,received,.yes⟩,.yes⟩
  channel := .ordinary }

private def authenticated : BoundExercise := ⟨ref,act.id,received.occurrence,.yes⟩
private def reviewed : HolidayWithdrawalConsequences.Review := ⟨subject terms,.reviewed clock act⟩
private def bound : HolidayWithdrawalConsequences.Review := ⟨subject terms,.bound authenticated⟩
private def expense : Expense :=
  ⟨ref,"Tatsächlich verauslagte Rücksendekosten",(event 17 "Einschreiben bezahlt").occurrence,
    .unwinding,.yes,.yes,.found 615⟩
private def unpaid := {expense with paidByThisConsumer := .no}
private def remuneration : Remuneration :=
  ⟨ref,"Entgelt für Überlassung auch ohne Belegung",.lodging,(event 10 "Unterkunft für den Gast bereitgestellt").occurrence,.yes⟩
private def loss : LodgingLoss :=
  ⟨ref,cabin,(event 10 "Nicht bestimmungsgemäße Nutzung der versprochenen Kabine").occurrence,
    .yes,.yes,.yes,.yes,.yes,.found 48000,.found 19000⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 25000
set_option maxHeartbeats 44000000

theorem the_scoped_withdrawal_releases_unpaid_costs_and_refunds_solely_a_paid_eligible_expense :
    (act.effective clock).established ∧ (expense.consumerExempt reviewed).established ∧
    (expense.refundAmount reviewed).2 = some 615 ∧
    (unpaid.consumerExempt reviewed).established ∧ (unpaid.refundable reviewed).established false ∧
    ({expense with paidCents := .unknown}.refundable bound).established ∧
    opened ({expense with paidCents := .unknown}.refundAmount bound).1 ∧
    ({expense with basis := .independent}.refundable bound).established false :=
  by decide +kernel

theorem a_bound_exercise_and_the_character_of_payment_are_necessary_separately :
    let unproved := {bound with exercise := .unknown}
    let foreign := {authenticated with contract.consumer := "Eine andere Person"}
    (remuneration.excluded bound).established ∧
    ({remuneration with kind := .service}.excluded bound).established ∧
    ({remuneration with kind := .outside}.excluded bound).established false ∧
    opened (remuneration.excluded unproved) ∧
    (remuneration.excluded {bound with exercise := .bound foreign}).established false :=
  by decide +kernel

theorem only_the_causally_proved_part_of_loss_of_the_covered_accommodation_is_compensable :
    let regularUse := {loss with improperUse := .no}
    let weather := {loss with causalLinkForThisPart := .no}
    let unknownCause := {loss with causalLinkForThisPart := .unknown}
    let wrongCabin := {loss with accommodation := .movable "Anderes Schlafschiff" .yes}
    (loss.compensation bound).2 = some 19000 ∧
    (remuneration.excluded bound).established ∧
    (regularUse.compensable bound).established false ∧
    (weather.compensable bound).established false ∧
    opened (unknownCause.compensable bound) ∧
    (wrongCabin.compensable bound).established false ∧
    ({loss with qualifyingPortionCents := .found 50000}.compensation bound).2 = none :=
  by decide +kernel

theorem the_choice_pool_cannot_mask_an_incompatible_identity_of_the_used_accommodation :
    let mistaken := Accommodation.building "Einheit U71" .yes
    let inconsistentSubject := subject {terms with dwelling := .choice ⟨deal,"Wahlbestand Rackwitz",[mistaken,cabin],.yes⟩}
    let r := {bound with subject := inconsistentSubject}
    let other := Accommodation.building "Separates Ferienhaus" .yes
    let coherent := subject {terms with dwelling := .choice ⟨deal,"Wahlbestand Rackwitz",[other,cabin],.yes⟩}
    opened (loss.compensable r) ∧ disputed (loss.compensable r) ∧
    (loss.compensation r).2 = none ∧
    (loss.compensation {bound with subject := coherent}).2 = some 19000 :=
  by decide +kernel

theorem known_dispatch_or_actual_access_cannot_share_an_event_key_with_a_different_use :
    let reusedWithDispatch := {loss with useEvent.name := act.dispatched.occurrence.name}
    let reusedWithReceipt := {loss with useEvent.name := received.occurrence.name}
    (act.receiptGuard clock).established ∧ disputed (reusedWithDispatch.compensable reviewed) ∧
    disputed (reusedWithReceipt.compensable reviewed) ∧
    (reusedWithReceipt.compensation reviewed).2 = none ∧
    (loss.compensation reviewed).2 = some 19000 :=
  by decide +kernel

theorem absence_of_attribution_to_the_consumer_remains_distinct_from_proven_improper_use :
    let solelyOperator := {loss with useAttributedToThisConsumer := .no}
    let notDetermined := {loss with useAttributedToThisConsumer := .unknown}
    (loss.compensation bound).2 = some 19000 ∧
    (solelyOperator.compensable bound).established false ∧
    opened (notDetermined.compensable bound) ∧
    (remuneration.excluded bound).established :=
  by decide +kernel

#print axioms the_scoped_withdrawal_releases_unpaid_costs_and_refunds_solely_a_paid_eligible_expense
#print axioms a_bound_exercise_and_the_character_of_payment_are_necessary_separately
#print axioms only_the_causally_proved_part_of_loss_of_the_covered_accommodation_is_compensable
#print axioms the_choice_pool_cannot_mask_an_incompatible_identity_of_the_used_accommodation
#print axioms known_dispatch_or_actual_access_cannot_share_an_event_key_with_a_different_use

#print axioms absence_of_attribution_to_the_consumer_remains_distinct_from_proven_improper_use

end GermanLegalLean.Verification.IndependentHolidayWithdrawalConsequences
