import GermanLegalLean.Statutes.BGB.MissingCouponClaims

namespace GermanLegalLean.Verification.IndependentMissingCoupons

open GermanLegalLean.BGB

open BearerDebtInstruments BearerDebtPerformance

set_option maxRecDepth 70000
set_option maxHeartbeats 100000000

private def key : BearerDebtInstruments.Key := ⟨"Inhaberpapier LH29","Wiebke Hoffrichter","Auszahlung aus LH29"⟩
private def bearer := "Bastian Leonhardt"
private def paper : Instrument :=
  ⟨key,⟨"Ausfertigung A9",92,.yes⟩,.mechanicalName .yes,.ordinary .yes,.money "EUR",.found 111,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,⟨"In den Umlauf gelangt H2",105,.yes⟩,.withWill .yes,.yes,.unknown⟩
private def voluntaryClassificationPending : Circulation := {issued with route := .unknown}
private def stolen : Circulation := {
  issued with
  route := .withoutWill .theft ⟨"Entziehung F19",99,.yes⟩ .yes .unknown
}
private def death : IssuerEvent :=
  ⟨key,key.issuer,.death,⟨"Tod nach Unterzeichnung",101,.yes⟩,.yes,.unknown,.unknown⟩
private def holdings (asOf : Tick) : Holding := ⟨key,bearer,asOf,.yes,.yes⟩
private def unauthorized (asOf : Tick) : Holding := {holdings asOf with authorizedToDispose := .no}
private def preparedPayment : Redemption :=
  ⟨key,key.issuer,unauthorized 118,⟨"Kontozahlung 771",118,.yes⟩,.money "EUR",.found 42000,.found 75000,.yes,.yes,.unknown⟩
private def handoff : Redelivery :=
  ⟨key,holdings 116,key.issuer,⟨"Angebot U63",116,.yes⟩,.tender,.yes,.yes,.yes,.unknown⟩
private def exactPhysical : Redelivery := {
  handoff with
  kind := .actual
  act := ⟨"Original tatsächlich überreicht",118,.yes⟩
  deliveredFrom := unauthorized 118
}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

open BearerPaperCancellation BearerPresentationPeriods BearerPaymentStay InterestCouponRights MissingCouponClaims
open Deadlines (Date)

private def day (year : Int) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date
private def couponDocument : Key := ⟨"Zinskupon L29-Q4",key.issuer,"Recht aus dem Zinsschein LH-29-Q4"⟩
private def couponPaper : Instrument := {paper with key := couponDocument}
private def couponIssue : Circulation := {issued with key := couponDocument}
private def coupon : Coupon := ⟨couponPaper,couponIssue,.interestCoupon,.yes⟩
private def preceding : Holding := ⟨couponDocument,bearer,118,.yes,.yes⟩
private def missing : Loss := ⟨couponDocument,preceding,⟨"Verloren laut Polizeimeldung M501",122,.yes⟩,.missing,
  .yes,.yes,.unknown,.missingThrough 800 .yes⟩
private def notice : LossNotice :=
  ⟨couponDocument,bearer,key.issuer,⟨"Wirksam zugeordnete Verlustanzeige LY",127,.yes⟩,
    ⟨"Wirksam zugeordnete Verlustanzeige LY",127,day 2030 11 5,.yes⟩,.yes,.yes,.unknown⟩
private def terms : DeadlineTerms := ⟨⟨couponDocument,⟨day 2026 1 3,.event⟩,.yes⟩,.interestCoupon,.yes,.standard .yes⟩
private def blankHistory : PeriodHistory := ⟨couponDocument,bearer,[],.yes,.yes,16000⟩
private def presentation : Review :=
  ⟨terms,couponIssue,bearer,800,.yes,⟨none,.yes⟩,blankHistory,blankHistory,day 2031 1 1⟩
private def lateDelivery : Submission :=
  ⟨couponDocument,"Charlotte Neumann","Nach vorbezeichnetem Verlust vorgelegtes Original",day 2031 1 1,.toIssuer key.issuer,.yes,.yes⟩
private def earlyDelivery : Submission := {lateDelivery with date := day 2030 12 31}
private def earlyCourt : Submission := {earlyDelivery with kind := .judicial "Landgericht R14" "9 O 15/30"}
private def withPresentment (r : Review) (p : Submission) : Review := {r with presentations.candidate := some p}
private def clock : SpecialClaimClock := ⟨⟨couponDocument,bearer,"Eigener Verlustanspruch zu LH29-Q4"⟩,[],.yes,.yes,.yes,5000⟩
private def recovery : RecoveryReview := ⟨coupon,missing,notice,presentation,.statutory .yes,clock,none,.unknown⟩
private def substitute (p : Submission) : RecoveryReview := {recovery with presentation := withPresentment presentation p}
private def exactly (actual : Option Date) (expected : Date) : Bool := actual.any (fun d => compare d expected == .eq)

private def alteredPaper (kind : PaperKind) : RecoveryReview :=
  {recovery with coupon.kind := kind,presentation.terms.kind := kind}

theorem all_three_coupon_categories_accept_a_timely_effective_notice_before_expiry_and_only_allow_later_recovery :
    ([PaperKind.interestCoupon,.annuityCoupon,.profitShareCoupon].all (fun kind =>
      exactly (alteredPaper kind).entitledSince.2 (day 2031 1 1))) ∧
    ({recovery with presentation.asOf := day 2030 12 31}.entitledSince).1.established false ∧
    openIssue ({recovery with notice.fromFormerHolder := "Fremde Antragstellerin"}.entitledSince).1 ∧
    ({recovery with notice.wasEffectivelyReportedToIssuer := .no}.entitledSince).1.established false ∧
    ({recovery with notice.legallyRelevantDate.day := day 2031 1 1}.entitledSince).1.established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem late_assertion_does_not_cut_off_but_timely_matching_proof_does :
    (substitute earlyDelivery).barred.established ∧ (substitute earlyDelivery).entitledSince.1.established false ∧
    (substitute earlyCourt).barred.established ∧ (substitute earlyCourt).entitledSince.1.established false ∧
    (substitute lateDelivery).lateAssertionDoesNotBar.established ∧ (substitute lateDelivery).entitledSince.1.established ∧
    openIssue (substitute {earlyDelivery with key.document := "Anderer Zinsschein"}).barred ∧
    openIssue ({recovery with presentation.presentations.noOtherTimelyAssertionAtAssessment := .unknown}.entitledSince).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_special_claim_and_its_own_four_year_clock_have_independent_provenance :
    recovery.entitledSince.1.established ∧ exactly recovery.limit.2 (day 2035 1 1) ∧ recovery.limit.1.established false ∧
    ({recovery with presentation.asOf := day 2035 1 1}.limit).1.established ∧
    ({recovery with terms := .excludedByCoupon couponDocument "Verlustanspruch ausgeschlossen" .yes}.entitledSince).1.established false ∧
    openIssue ({recovery with terms := .excludedByCoupon key "Nur Hauptpapier" .yes}.entitledSince).1 ∧
    openIssue ({recovery with limitation.key.claim := couponDocument.promise}.limit).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem conflicting_classifications_are_disputed_and_the_actual_schein_keeps_its_own_four_year_clock :
    let conflict := {recovery with presentation.terms.kind := .bearerDebt .no .no}
    openIssue conflict.examines ∧ conflict.examines.gaps.any (·.evidence == .disputed) ∧
    exactly (conflict.periodForCoupon.presentationEnd conflict.coupon.paper).2 (day 2031 1 1) ∧
    openIssue conflict.entitledSince.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem an_asserted_actual_original_after_known_destruction_is_disputed_but_a_court_claim_does_not_show_original_possession :
    let conflict := {(substitute earlyDelivery) with
      loss.kind := .destroyed
      loss.laterLocation := .unknown
      lossCalendar := some ⟨missing.act.name,missing.act.atTime,day 2030 10 30,.yes⟩}
    openIssue conflict.examines ∧ openIssue conflict.barred ∧ openIssue conflict.entitledSince.1 ∧
    conflict.barred.gaps.any (·.evidence == .disputed) ∧
    ({conflict with presentation := withPresentment presentation earlyCourt}.barred).established := by decide

theorem the_clock_does_not_treat_an_unresolved_restart_as_a_confirmed_date :
    openIssue ({recovery with limitation.noEffectiveRestartAtAssessment := .unknown}.limit).1 ∧
    ({recovery with limitation.noEffectiveRestartAtAssessment := .no}.limit).2.isNone := by decide

theorem a_calendar_earlier_notice_is_disputed_even_though_the_factual_ticks_are_in_order :
    let conflict := {recovery with lossCalendar := some ⟨missing.act.name,missing.act.atTime,day 2030 11 30,.yes⟩}
    conflict.examines.established ∧ openIssue conflict.entitledSince.1 ∧
    conflict.entitledSince.1.gaps.any (·.evidence == .disputed) ∧
    (let compatible := {conflict with lossCalendar := some ⟨missing.act.name,missing.act.atTime,day 2030 10 30,.yes⟩};
      compatible.entitledSince.1.established ∧ exactly compatible.entitledSince.2 (day 2031 1 1)) := by decide

#print axioms all_three_coupon_categories_accept_a_timely_effective_notice_before_expiry_and_only_allow_later_recovery
#print axioms late_assertion_does_not_cut_off_but_timely_matching_proof_does
#print axioms the_special_claim_and_its_own_four_year_clock_have_independent_provenance
#print axioms conflicting_classifications_are_disputed_and_the_actual_schein_keeps_its_own_four_year_clock
#print axioms an_asserted_actual_original_after_known_destruction_is_disputed_but_a_court_claim_does_not_show_original_possession

#print axioms the_clock_does_not_treat_an_unresolved_restart_as_a_confirmed_date

#print axioms a_calendar_earlier_notice_is_disputed_even_though_the_factual_ticks_are_in_order

end GermanLegalLean.Verification.IndependentMissingCoupons
