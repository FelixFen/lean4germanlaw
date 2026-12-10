import GermanLegalLean.Statutes.BGB.AdultCareTreasuryRecovery

namespace GermanLegalLean.BGB.IndependentCare18791881

open AdultCareAppointment
open AdultCareRemuneration (Category Classification PaymentReview)
open AdultCareTermination (CareReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareTreasuryRecovery
open KinshipAndParentage (Event)
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

private def fileRef : CaseRef := ⟨"17 XVII 41","Nele Esen",900⟩
private def appointingCourt := "Amtsgericht Hohenheim"
private def volunteer := "Jochen Baum"
private def cashier := "Landeskasse Berg"
private def care : CareReview := ⟨fileRef,appointingCourt,"Aufgabenkreis E-S",.yes⟩

private def occurrence (name who recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨fileRef.docket,fileRef.person,name,who,recipient,subject,Event.known time,.yes⟩

private def office : Scope.Facts :=
  let start := {fileRef with asOf := 55}
  let decision := "Beschluss 17-AC"
  let order : CourtOrder := {
    context := start
    court := appointingCourt
    reference := decision
    holder := volunteer
    issued := occurrence "Beschluss erlassen" appointingCourt "Betreuungsregister" decision 11
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (occurrence "Beschluss zugestellt" appointingCourt volunteer decision 19) }
  ⟨order,[⟨.ordinary "Vermögen und Vermögensfürsorge",.yes,.no⟩],.yes,
    .ordinary ⟨{start with asOf := 11},appointingCourt,decision,order.issued.eventId,some 35,.yes⟩,.yes⟩

private def legalReview : PaymentReview :=
  let classification : Classification := ⟨care.key,OfficeKey.of office,55,.volunteer,.yes⟩
  ⟨care,office,"Umzug schutzbedürftiger Unterlagen K13",.documented classification .yes⟩

private def balance (kind : ExpenseKind := .actualExpenses) : ExpenseClaim :=
  ⟨legalReview,⟨legalReview.key,"Ausgabe K13",kind⟩,116,.atAssessment,.found 137900,.yes⟩

private def request (kind : ExpenseKind := .actualExpenses) : TreasuryDemand :=
  let claim := balance kind
  ⟨claim,⟨claim.key,claim.checkedAt,.yes,.found 64000,.totalAvailable 64000⟩,⟨cashier,claim.key,.yes⟩⟩

private def payout : Payout :=
  let previous := balance
  let receipt := occurrence "Überwiesene Teilzahlung K15" cashier volunteer previous.key.name 154
  ⟨{previous with checkedAt := 154,snapshot := .immediatelyBefore receipt.eventId},
    ⟨cashier,previous.key,.yes⟩,receipt,.found 60000,.found 58050,.yes⟩

private def day (year : Year.Offset) (month : Month.Ordinal) (ordinal : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month ordinal

private def estate := "Nachlass Nele Esen"

private def succession : Succession :=
  ⟨payout,estate,occurrence "Tod E41" fileRef.person "Standesamt Kalden" estate 250,
    ⟨day 2027 2 28,.yes⟩,"Lea Esen",.yes⟩

private def highEstate : EstateProtection :=
  ⟨⟨succession.key,.found 1575000,.yes⟩,.found 120500,.yes,.relative,.yes,.yes,.found 10000,.yes⟩

private def after : ExpiryReview :=
  ⟨⟨succession.key,payout.event.eventId,58050⟩,810,⟨day 2030 3 1,.yes⟩,.ordinary .yes⟩

private def openResult (g : Guard) : Bool := !g.established && !g.established false

private def disputed (g : Guard) : Bool := g.gaps.any (fun atom => atom.evidence == .disputed)

theorem the_finance_modes_are_alternatives_to_proven_full_funding :
    let standard := request
    let empty := {standard with assets.lumpSumCents := .found 0,assets.further := .totalAvailable 0}
    let installment := {standard with assets.further := .byInstallments 137900 .yes}
    let ample := {standard with assets.lumpSumCents := .found 137900,assets.further := .totalAvailable 137900}
    (empty.assets.noneAvailable empty.claim).established ∧
    (standard.assets.partAvailable standard.claim).established ∧
    (installment.assets.onlyByInstallments installment.claim).established ∧
    (ample.owed).established false ∧
    (request .advance).amountCents = some 137900 ∧ (request .flatAllowance).amountCents = some 137900 ∧
    openResult ({standard with assets.evaluatedUnderSgbXii90 := .unknown}.owed) := by decide

theorem existing_debt_payment_and_disjoint_legal_remainder :
    payout.transferredCents = some 58050 ∧ payout.remainingWithOriginalCreditor = some 79850 ∧
    ({payout with event.event.occurred := .no}.transfer).established false ∧
    openResult ({payout with event.event.occurred := .unknown}.transfer) ∧
    ({payout with event.recipient := "Falscher Kontoinhaber"}.transfer).established false ∧
    ({payout with balance.establishedUnderClaimBasis := .no}.transfer).established false ∧
    openResult ({payout with balance.snapshot := .atAssessment}.transfer) ∧
    disputed ({payout with satisfiedFromPaymentCents := .found 60001}.transfer) ∧
    disputed ({payout with balance.outstandingCents := .found 58049}.transfer) := by decide

private theorem exactCombinedCap : highEstate.combinedCap succession = some 31000 := by
  have ordinary : highEstate.ordinaryCap succession = some 58050 := by decide
  have carer : highEstate.carerCap succession = some 41000 := by decide
  have cap : highEstate.valuation.capCents succession = some 58050 := by decide
  have allowance : highEstate.standardAllowance succession = some 1534000 := by decide
  have hardship : (highEstate.hardshipReady succession).established = true := by decide
  have transferred : succession.paid.transferredCents = some 58050 := by decide
  have additional : highEstate.hardshipBeyondThresholdsCents.value? = some 10000 := rfl
  have value : highEstate.valuation.valueCents.value? = some 1575000 := rfl
  simp [EstateProtection.combinedCap, ordinary, carer, cap, allowance,
    hardship, transferred, additional, value] <;> decide

theorem legal_protection_and_estate_cap_are_assessed_for_the_transferred_claim :
    highEstate.valuation.capCents succession = some 58050 ∧ highEstate.ordinaryCap succession = some 58050 ∧
    highEstate.carerCap succession = some 41000 ∧ highEstate.combinedCap succession = some 31000 ∧
    ({highEstate with caredUntilDeath := .unknown}.combinedCap succession) = none ∧
    ({highEstate with householdUntilDeathNonTransient := .no}.carerCap succession) = none ∧
    ({highEstate with valuation.valueCents := .found 360000}.ordinaryCap succession) = some 0 ∧
    (succession.heirAssetsExcluded).established ∧
    ({succession with death.event := Event.known 153}.recourseAgainstHeir estateId).established := by
  exact ⟨by decide, by decide, by decide, exactCombinedCap, by decide, by decide, by decide, by decide, by decide⟩

theorem exact_satisfaction_partition_and_last_civil_day_control_extinction :
    succession.ordinaryEnd = some (day 2030 2 28) ∧
    (after.elapsed succession).established ∧
    ({after with assessedDate.day := day 2030 2 28}.elapsed succession).established false ∧
    ({after with history := .adjusted (day 2030 3 4) .yes}.elapsed succession).established false ∧
    openResult ({after with history := .unknown}.elapsed succession) ∧
    openResult ({after with recourse.transferredCents := 58049}.elapsed succession) ∧
    openResult ({after with recourse.satisfactionEvent := "Zahlung K22"}.elapsed succession) ∧
    disputed ({after with assessedDate.day := day 2027 2 27}.elapsed succession) := by decide

theorem different_civil_days_for_a_single_tick_remain_a_disputed_input :
    let contradictory := {after with assessedAt := 250}
    let sameDay := {after with assessedAt := 250,assessedDate := succession.deathDate}
    succession.start = some 250 ∧
    openResult (contradictory.elapsed succession) ∧ disputed (contradictory.elapsed succession) ∧
    (sameDay.elapsed succession).established false := by decide

theorem the_same_event_identifier_cannot_stand_for_both_payment_and_death :
    let contradictory := {succession with death.eventId := payout.event.eventId}
    openResult (contradictory.recourseAgainstHeir estateId) ∧ disputed (contradictory.recourseAgainstHeir estateId) ∧
    (succession.recourseAgainstHeir estateId).established := by decide

#print axioms the_finance_modes_are_alternatives_to_proven_full_funding
#print axioms existing_debt_payment_and_disjoint_legal_remainder
#print axioms legal_protection_and_estate_cap_are_assessed_for_the_transferred_claim
#print axioms exact_satisfaction_partition_and_last_civil_day_control_extinction
#print axioms different_civil_days_for_a_single_tick_remain_a_disputed_input
#print axioms the_same_event_identifier_cannot_stand_for_both_payment_and_death

end GermanLegalLean.BGB.IndependentCare18791881
