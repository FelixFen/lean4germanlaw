import GermanLegalLean.Statutes.BGB.Engagement

open GermanLegalLean GermanLegalLean.BGB
open Engagement Std.Time
open AvoidanceGrounds (Moment)

namespace GermanLegalLean.Verification.EngagementCases

private def time (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,11700⟩

private def engagement : Facts :=
  ⟨⟨"Ehevorhaben C5","Svenja","Kimo"⟩,time 2032 3 12,.occurred (time 2031 12 15),.yes,.yes⟩

private def ended : Dissolution :=
  ⟨engagement.key,"Ereignis X5",.withdrawal "Kimo",.occurred (time 2032 2 29),.yes⟩

private def reason : ReasonReview := ⟨engagement.key,ended.id,.no⟩

private def creditor : Beneficiary := ⟨"Svenja","Svenja",.fiance⟩

private def expense : Loss :=
  ⟨engagement.key,ended.id,"Messerental Y3",creditor,.occurred (time 2032 1 5),.commitment,
    ⟨97000,"Cent"⟩,⟨31400,"Cent"⟩,.yes,.yes,.yes⟩

private def payer : Beneficiary := ⟨"Nachbarin","Svenja",.substituteParent .yes⟩

private def fault : CulpableCause :=
  ⟨engagement.key,ended.id,"Svenja",.occurred (time 2032 1 15),"Zugeordnetes schuldhaftes Verhalten",.yes,.yes,.yes⟩

private def gift : GiftTransfer :=
  ⟨engagement.key,"Übergabe W5","Halskette","Svenja","Kimo",.occurred (time 2032 2 1),.tokenOfEngagement,.yes⟩

private def goodReturn : GiftReturn := ⟨engagement,ended,gift,.yes,.doubtAfterReview,.yes⟩

private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

set_option maxHeartbeats 12000000

theorem engagement_and_independent_penalty_conditions :
    (marriageRule engagement).supported = true ∧
    (penaltyRule engagement ⟨engagement.key,"Gesonderte Vertragsklausel","Kimo","Svenja",
      .occurred (time 2032 1 15),.no⟩).guard.established false = true ∧
    (penaltyRule engagement ⟨engagement.key,"Eheabschlussklausel","Kimo","Svenja",
      .occurred (time 2032 1 15),.yes⟩).supported = true := by decide

theorem reasonable_reliance_bounds_and_third_person :
    (withdrawalCompensation engagement ended reason {expense with beneficiary := payer}).supported = true ∧
    (withdrawalCompensation engagement ended reason {expense with
      beneficiary := {payer with kind := .substituteParent .no}}).guard.established false = true ∧
    (withdrawalCompensation engagement ended reason {expense with
      beneficiary := payer, kind := .otherEconomicMeasure}).guard.established false = true ∧
    (withdrawalCompensation engagement ended reason {expense with
      reasonableDamage := ⟨98000,"Cent"⟩}).guard.established false = true ∧
    isOpen (withdrawalCompensation engagement ended {reason with importantReasonForThisWithdrawal := .unknown} expense).guard = true := by decide

theorem opposing_fault_uses_matching_side_and_earlier_conduct :
    (withdrawalCompensation engagement ended {reason with importantReasonForThisWithdrawal := .yes} expense).guard.established false = true ∧
    (inducedWithdrawalCompensation engagement ended fault {expense with beneficiary := ⟨"Kimo","Kimo",.fiance⟩}).supported = true ∧
    (inducedWithdrawalCompensation engagement ended {fault with act := .occurred (time 2032 3 3)}
      {expense with beneficiary := ⟨"Kimo","Kimo",.fiance⟩}).guard.established false = true ∧
    (inducedWithdrawalCompensation engagement ended {fault with actor := "Kimo"}
      {expense with beneficiary := ⟨"Kimo","Kimo",.fiance⟩}).guard.established false = true := by decide

theorem death_presumption_and_specific_testified_departure :
    goodReturn.right.established = true ∧
    ({goodReturn with dissolution := {ended with kind := .death "Kimo"}}.presumedExclusion).established = true ∧
    ({goodReturn with dissolution := {ended with kind := .death "Kimo"}, dispositionOnReturn := .permits}.right).established = true ∧
    ({goodReturn with dissolution := {ended with kind := .marriage}}.right).established false = true := by decide

theorem leap_day_dissolution_sets_different_clock_from_regular_year_end :
    (limitationStartRule (.byGiftReturn goodReturn)).eventAt = (time 2032 2 29).tick? ∧
    (firstCalendarPeriodEnd (.byGiftReturn goodReturn) .yes).value? = some (time 2035 2 28).day := by decide

theorem unknown_cause_of_dissolution_keeps_both_exceptions_open :
    isOpen (importantReasonRule engagement {ended with kind := .unknown}
      {reason with importantReasonForThisWithdrawal := .yes}).guard = true ∧
    isOpen {goodReturn with dissolution := {ended with kind := .unknown}}.presumedExclusion = true ∧
    (importantReasonRule engagement ended {reason with importantReasonForThisWithdrawal := .yes}).supported = true ∧
    ({goodReturn with dissolution := {ended with kind := .death "Kimo"}}.presumedExclusion).established = true := by decide

end GermanLegalLean.Verification.EngagementCases
