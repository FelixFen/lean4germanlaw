import GermanLegalLean.Statutes.BGB.ChildMinimumMaintenance
import GermanLegalLean.Statutes.BGB.ChildMaintenanceCredits

namespace GermanLegalLean.Verification.IndependentMaintenancePerformance

open GermanLegalLean GermanLegalLean.BGB
open RelativeSupport MaintenancePerformance ChildMinimumMaintenance ChildMaintenanceCredits
open Deadlines (Date)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)
open Std.Time (PlainDate)

set_option maxRecDepth 20000
set_option maxHeartbeats 160000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def child := "Nina Mai"
private def father := "Jorge Berg"
private def mother := "Leila Mai"
private def review : Review := ⟨⟨"Unterhaltssache R16",child,father,"Konkret zugeordneter monatlicher Kindesunterhalt"⟩,65,101,.yes⟩
private def kinship (r : Review) : Kinship := ⟨r.context,
  ⟨child,r.key.debtor,⟨child,[⟨r.key.debtor,.yes⟩]⟩,{}, {}, .no,.yes⟩⟩
private def grounds : MaintenancePerformance.Basis :=
  .determined review.context "Rechtlich feststehende Grundpflicht genau dieses Elternteils" .yes
private def month (d : Date) : ClaimMonth := ⟨review.context,d,.yes⟩
private def dated (e : Occurrence) (d : Date) : DatedClaimEvent := ⟨review.context,e,d,.yes⟩
private def feb : ClaimMonth := month (PlainDate.ofYearMonthDayClip 2026 2 18)
private def march : ClaimMonth := month (PlainDate.ofYearMonthDayClip 2026 3 15)
private def prescribedMethod := PerformanceMethod.other "Konkret bezeichnete Naturalunterhaltsart im Haushalt"
private def choice : ParentDetermination := ⟨review.context,kinship review,father,
  dated (event "Tatsächliche Bestimmung der Art und Dauer" 48) (PlainDate.ofYearMonthDayClip 2026 1 15),
  prescribedMethod,PlainDate.ofYearMonthDayClip 2026 2 1,PlainDate.ofYearMonthDayClip 2026 2 28,.yes,.yes,5,.yes,
  .noPersonalCustody .yes .yes,.yes⟩
private def narrowChoice : ParentDetermination := {choice with
  firstDay := PlainDate.ofYearMonthDayClip 2026 2 10
  lastDay := PlainDate.ofYearMonthDayClip 2026 2 24}

theorem the_noncustodial_parent_can_choose_the_appropriate_proven_subperiod :
    (choice.mayChoose review grounds).established ∧
    (choice.authorized review grounds feb).established ∧
    (choice.authorized review grounds march).established false ∧
    (narrowChoice.mayChoose review grounds).established ∧
    (narrowChoice.authorized review grounds feb).established false ∧
    (ParentDetermination.mayChoose {choice with lastDay := PlainDate.ofYearMonthDayClip 2026 3 31,custody := .noPersonalCustody .yes .no}
      review grounds).established false ∧
    unresolved ({choice with custody := .noPersonalCustody .yes .unknown}.mayChoose review grounds) ∧
    ({choice with childsInterestsProperlyConsidered := .no}.mayChoose review grounds).established false ∧
    ({choice with ageAtDetermination := 18,custody := .unknown}.mayChoose review grounds).established ∧
    ({choice with childWasUnmarriedAtDetermination := .no}.mayChoose review grounds).established false := by decide +kernel

private def otherMode : AlternativeRequest := ⟨review.context,father,prescribedMethod,
  "Der Fall enthält einen besonderen rechtlich festgestellten Grund",.yes⟩
private def grant : MonthlyGrant := ⟨review.context,feb,grounds,.ordinary .yes,.found ⟨review.context,56000,.yes⟩⟩
private def death : RecipientDeath := ⟨child,dated (event "Gebundener Tod des konkret berechtigten Kindes" 88)
  (PlainDate.ofYearMonthDayClip 2026 2 18),.yes⟩
private def dateOfBeginning := PlainDate.ofYearMonthDayClip 2026 2 1
private def lawfulDueDay := PlainDate.ofYearMonthDayClip 2026 2 2
private def payable : MonthlyDueDate := ⟨review.context,dateOfBeginning,lawfulDueDay,.yes⟩

theorem permission_and_the_actual_cash_rent_and_its_death_month_result_are_distinct :
    (otherMode.mayDemandPermission review grounds).established ∧
    unresolved ({otherMode with specialGroundsJustifyExactlyThisDeviation := .unknown}.mayDemandPermission review grounds) ∧
    (grant.rentInAdvance review).established ∧
    (grant.firstDueDay review payable (fun d => .check "Genau der rechtlich festgestellte Fälligkeitstag" (d == lawfulDueDay))).established ∧
    (grant.fullAmountDespiteDeath review death (fun cents => .check "Bezeichneter voller Geldbetrag" (cents == 56000))).established ∧
    ({grant with month := march}.fullMonthDespiteDeath review death).established false ∧
    (grant.fullMonthDespiteDeath review {death with affected := father}).established false := by decide +kernel

private def lateDueDay := PlainDate.ofYearMonthDayClip 2026 6 1

theorem the_monthly_advance_route_rejects_a_due_day_many_months_after_the_period :
    (grant.firstDueDay review {payable with effectiveDueDay := lateDueDay}
      (fun d => .check "Behauptete Fälligkeit Monate nach dem Vorauszahlungsmonat" (d == lateDueDay))).established false := by decide +kernel

private def minimumFor (birthdate paymentDay : Date) : MinimumRequest := ⟨review.context,
  ⟨month paymentDay,birthdate,.yes⟩,kinship review,⟨review.context,.yes⟩⟩
private def changesInSeptember (paymentDay : Date) : MinimumRequest := minimumFor (PlainDate.ofYearMonthDayClip 2020 9 29) paymentDay
private def beforeSix : MinimumRequest := changesInSeptember (PlainDate.ofYearMonthDayClip 2026 8 31)
private def september : MinimumRequest := changesInSeptember (PlainDate.ofYearMonthDayClip 2026 9 1)
private def ordinance : OrdinanceVersion := ⟨review.context,.yes⟩
private def matchesMinimum (band : Band) (euros : Nat) : Band → Nat → Guard := fun actual amount =>
  .check "Genau die Altersstufe und der verordnete Eurobetrag" (actual == band && amount == euros)
private def withRate (n d : Nat) : RatioInput := ⟨review.context,n,d,.yes⟩
private def exactly (target found : Nat) : Guard := .check "Genau der gesetzlich berechnete ganze Eurobetrag" (target == found)

theorem beginning_of_birthday_month_changes_the_band_but_eighteen_ends_the_minor_route :
    (ordinance.withMinimum beforeSix review (matchesMinimum .first 486)).established ∧
    (ordinance.withMinimum september review (matchesMinimum .second 558)).established ∧
    (ordinance.withMinimum (minimumFor (PlainDate.ofYearMonthDayClip 2014 9 29) (PlainDate.ofYearMonthDayClip 2026 9 1))
      review (matchesMinimum .third 653)).established ∧
    (ordinance.withMinimum (minimumFor (PlainDate.ofYearMonthDayClip 2008 9 29) (PlainDate.ofYearMonthDayClip 2026 9 28))
      review (matchesMinimum .third 653)).established ∧
    (ordinance.withMinimum (minimumFor (PlainDate.ofYearMonthDayClip 2008 9 29) (PlainDate.ofYearMonthDayClip 2026 9 29))
      review (matchesMinimum .third 653)).established false ∧
    unresolved (ordinance.withMinimum {september with residence.separatelyConfirmedNoCommonHouseholdWithThisParent := .unknown}
      review (matchesMinimum .second 558)) := by decide +kernel

theorem the_february_leap_day_transitions_after_its_fallback_date_in_a_nonleap_year :
    (ordinance.withMinimum (minimumFor (PlainDate.ofYearMonthDayClip 2020 2 29) (PlainDate.ofYearMonthDayClip 2026 2 28))
      review (matchesMinimum .first 486)).established ∧
    (ordinance.withMinimum (minimumFor (PlainDate.ofYearMonthDayClip 2020 2 29) (PlainDate.ofYearMonthDayClip 2026 3 1))
      review (matchesMinimum .second 558)).established := by decide +kernel

theorem the_percentage_is_truncated_before_the_result_is_rounded_up :
    (september.withPledgedAmount ordinance (withRate 10179 100) review (exactly 568)).established ∧
    (september.withPledgedAmount ordinance (withRate 1018 10) review (exactly 569)).established ∧
    (september.withPledgedAmount ordinance (withRate 10000 100) review (exactly 558)).established ∧
    (september.withPledgedAmount ordinance (withRate 10179 100) review (exactly 569)).established false ∧
    unresolved (september.withPledgedAmount ordinance (withRate 10179 0) review (exactly 568)) := by decide +kernel

private def motherReview : Review := {review with key.debtor := mother}
private def care : CareCase := ⟨review.context,mother,kinship motherReview,⟨review.context,5,.yes,.yes,.yes,.unknown⟩,.yes⟩
private def siblingIncrease (cents : Nat) : NonJointChildIncrease :=
  .identified "Ausdrücklich bezeichnetes nicht gemeinschaftliches Kind" "Betragsaufteilung im konkreten Bescheid" cents .yes
private def payment : BenefitPosition := ⟨review.context,"Rechtlich erfasstes Kindergeld in der synthetischen Fallakte",child,.yes,28000,
  siblingIncrease 2000,.statutoryKindergeld⟩
private def credit (base : CreditBasis) (a : Allocation) : CashNeedReview := ⟨review.context,⟨review.context,55800,.yes⟩,base,a⟩
private def balance (applied due actualApplied actualDue : Rat) : Guard :=
  .check "Genau der berücksichtigte Teil und nach der Anrechnung verbleibende Barbedarf" (applied == actualApplied && due == actualDue)
private def withCare := credit (.kindergeld payment) (.byCare care)
private def withoutCare := credit (.kindergeld payment) (.allOtherCases .yes)

theorem the_nonjoint_increase_is_removed_before_care_or_otherwise_full_credit_is_computed :
    (withCare.withResidual review (balance 13000 42800)).established ∧
    (withoutCare.withResidual review (balance 26000 29800)).established ∧
    (withCare.withResidual review (balance 14000 41800)).established false ∧
    unresolved (CashNeedReview.withResidual
      (credit (.kindergeld payment) (.byCare {care with actuallyFulfilsThisParentsDutyThroughCareUnder1606 := .unknown}))
      review (balance 13000 42800)) ∧
    disputed ((credit (.kindergeld payment) .disputed).withResidual review (balance 13000 42800)) ∧
    disputed ((credit (.kindergeld {payment with increase := siblingIncrease 28001}) (.byCare care)).withResidual review (balance 13000 42800)) ∧
    unresolved ((credit (.kindergeld {payment with increase := .unknown}) (.byCare care)).withResidual review (balance 13000 42800)) :=
  by decide +kernel

private def replacement : ReplacementCase := ⟨{payment with legalCategory := .otherChildBenefit "Andere konkret bezeichnete monatliche Kinderleistung"},
  "Rechtlich geprüfter teilweiser Ausschluss des Kindergeldanspruchs",.yes,.yes,15000,.yes⟩

theorem another_recurring_benefit_counts_for_the_exact_exclusion_and_only_its_cleared_share :
    ((credit (.replacesKindergeld replacement) (.byCare care)).withResidual review (balance 7500 48300)).established ∧
    ((credit (.replacesKindergeld replacement) (.allOtherCases .yes)).withResidual review (balance 15000 40800)).established ∧
    (CashNeedReview.withResidual (credit (.replacesKindergeld {replacement with recurringAndRelatedToThisChild := .no}) (.byCare care))
      review (balance 7500 48300)).established false ∧
    (CashNeedReview.withResidual (credit (.replacesKindergeld {replacement with exactlyThisPartOfPaymentLegallyExcludesKindergeld := .no})
      (.byCare care)) review (balance 7500 48300)).established false ∧
    unresolved (CashNeedReview.withResidual
      (credit (.replacesKindergeld {replacement with clearingAlreadyExcludesNonJointIncreaseInThisExactPart := .unknown}) (.byCare care))
      review (balance 7500 48300)) ∧
    disputed (CashNeedReview.withResidual (credit (.replacesKindergeld {replacement with qualifiedPartCents := 27000}) (.byCare care))
      review (balance 13500 42300)) := by decide +kernel

#print axioms the_noncustodial_parent_can_choose_the_appropriate_proven_subperiod
#print axioms permission_and_the_actual_cash_rent_and_its_death_month_result_are_distinct
#print axioms the_monthly_advance_route_rejects_a_due_day_many_months_after_the_period
#print axioms beginning_of_birthday_month_changes_the_band_but_eighteen_ends_the_minor_route
#print axioms the_february_leap_day_transitions_after_its_fallback_date_in_a_nonleap_year
#print axioms the_percentage_is_truncated_before_the_result_is_rounded_up
#print axioms the_nonjoint_increase_is_removed_before_care_or_otherwise_full_credit_is_computed
#print axioms another_recurring_benefit_counts_for_the_exact_exclusion_and_only_its_cleared_share

end GermanLegalLean.Verification.IndependentMaintenancePerformance
