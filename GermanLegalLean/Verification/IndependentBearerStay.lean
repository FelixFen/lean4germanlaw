import GermanLegalLean.Statutes.BGB.BearerPresentationPeriods

namespace GermanLegalLean.Verification.IndependentBearerStay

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

open BearerPaperCancellation BearerPresentationPeriods BearerPaymentStay
open Deadlines (Date)

private def day (year : Int) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date
private def ordinaryDue : DueDate := ⟨key,⟨day 2026 1 3,.event⟩,.yes⟩
private def terms30 : DeadlineTerms := ⟨ordinaryDue,.bearerDebt .no .no,.yes,.standard .yes⟩
private def variant : Alteration := ⟨key,"Andere Dauer und Beginn in dieser Urkunde",some ⟨day 2026 2 1,.dayStart⟩,some (.days 5),.yes⟩
private def termsShort : DeadlineTerms := {terms30 with variation := .altered variant}
private def history : PeriodHistory := ⟨key,bearer,[],.yes,.yes,16000⟩
private def whole : Review := ⟨terms30,issued,bearer,125,.yes,⟨none,.yes⟩,history,history,day 2056 1 4⟩
private def action : Submission :=
  ⟨key,bearer,"Tatsächliches Verfahren T8",day 2056 1 3,.judicial "Amtsgericht M" "Akte T8",.yes,.yes⟩
private def saved : Review := {whole with presentations.candidate := some action}
private def exclusive (r : Review) : Option Date := (r.presentationEnd paper).2
private def exactly (actual : Option Date) (expected : Date) : Bool :=
  actual.any (fun date => compare date expected == .eq)
private def procedurallyDifferent : LimitationSuspension.Episode :=
  LimitationSuspension.agreedRefusal ⟨key.promise,key.promise,.yes,.yes⟩ (.known (day 2026 2 2)) (.known (day 2026 2 4)) .yes
private def shortRun : Review := {whole with terms := termsShort,asOf := day 2026 2 6}
private def foreignHemmung : Review :=
  {shortRun with presentationHistory.episodes := [.limitationOnly key bearer procedurallyDifferent]}

theorem presentation_expiry_then_two_year_limitation_use_different_legal_requirements_and_dates :
    exactly (exclusive whole) (day 2056 1 4) ∧
    (whole.extinguished paper).established ∧
    ({whole with asOf := day 2056 1 3}.extinguished paper).established false ∧
    openIssue ({whole with presentations.noOtherTimelyAssertionAtAssessment := .unknown}.extinguished paper) ∧
    (saved.extinguished paper).established false ∧
    exactly ((saved.expiredLimitation paper).2) (day 2058 1 4) ∧
    (saved.expiredLimitation paper).1.established false ∧
    ({saved with asOf := day 2058 1 4}.expiredLimitation paper).1.established ∧
    ({saved with presentations.candidate := some {action with date := day 2056 1 4}}.extinguished paper).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem issue_kind_and_one_modified_component_do_not_change_unrelated_rules :
    exactly (exclusive {whole with terms.kind := .annuityCoupon}) (day 2031 1 1) ∧
    exactly (exclusive {whole with terms.kind := .interestCoupon}) (day 2031 1 1) ∧
    exactly (exclusive {whole with terms.kind := .profitShareCoupon}) (day 2031 1 1) ∧
    exactly (exclusive shortRun) (day 2026 2 6) ∧
    exactly (exclusive {shortRun with terms.variation := .altered {variant with duration := none}}) (day 2056 2 1) ∧
    exactly (exclusive {shortRun with terms.variation := .altered {variant with start := none}}) (day 2026 1 9) ∧
    openIssue ({shortRun with terms.variation := .unknown}.extinguished paper) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem foreign_evidence_leaves_the_pending_assertion_open_and_ordinary_timing_is_still_scoped :
    openIssue ({saved with presentations.candidate := some {action with key.document := "Andere Urkunde"}}.extinguished paper) ∧
    (saved.extinguished paper).established false ∧
    ({saved with presentations.candidate := some {action with kind := .toIssuer key.issuer}}.extinguished paper).established false ∧
    ({saved with presentations.candidate := some {action with kind := .toIssuer "Fremde Empfangsstelle"}}.extinguished paper).established := by decide


private def application : Application :=
  ⟨key,"Aufgebot Q2","Bastian Leonhardt","Gericht G14",⟨"Aufgebotsantrag Z2",130,.yes⟩,
    .yes,.yes,.yes,.yes,.yes,.unknown⟩
private def ban : PaymentBan :=
  ⟨key,application.proceeding,application.court,bearer,⟨"Zahlungssperrantrag D3",126,.yes⟩,
    ⟨"Gerichtliche Sperre A4",135,.yes⟩,key.issuer,.yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def closure : ProceduralConclusion :=
  ⟨key,application.proceeding,⟨"Erledigung gerichtlich festgestellt R2",144,.yes⟩,
    ⟨"Erledigung gerichtlich festgestellt R2",144,day 2026 2 4,.yes⟩,.yes⟩
private def stay : StayReview := {
  key, applicant := bearer, application, ban,
  requestedDate := ⟨ban.requested.name,126,day 2026 1 30,.yes⟩,
  relevantOrderReviewAt := 139, asOfTick := 800, asOf := day 2026 2 10, courtConclusion := some closure
}
private def premature : Application := {application with submitted := ⟨"Einleitungsantrag",800,.no⟩}
private def prematureBan : PaymentBan := {ban with timing := .priorToProceeding .yes .unknown}
private def possibleExpiry : PreliminaryWindow := {
  key, proceeding := premature.proceeding,
  hindranceRemoved := ⟨"Wegfall des Hindernisses",400,.yes⟩,
  normalizedRemoval := ⟨"Wegfall des Hindernisses",400,day 2026 2 12,.yes⟩,
  actuallyRemovedTheLegalHindrance := .yes,
  correspondingRulesResolved := .yes,
  fullFilingRecordThrough := some (day 2026 8 13)
}
private def beforeProceeding : StayReview :=
  {stay with
    application := premature
    ban := prematureBan
    asOf := day 2026 8 13
    courtConclusion := none
    preliminaryWindow := some possibleExpiry
    noEarlierEndingBeforeDay := some (day 2026 8 13)}
private def withActualFiling (when : Date) : StayReview :=
  let filing : PerformanceBreach.Occurrence := ⟨"Erster tatsächlich eingereichter Antrag",550,.yes⟩
  {beforeProceeding with
    application.submitted := filing
    preliminaryWindow := some {possibleExpiry with firstFiling := some ⟨filing.name,filing.atTime,when,.yes⟩}}
private def withStayForPresentation (s : StayReview) : Review :=
  {shortRun with
    presentationHistory.episodes := [.paymentBan s]
    ticksAtAssessment := 800
    asOf := day 2026 2 10}
private def stayEnd (r : StayReview) : Option Date := (r.asEpisode paper).closing.boundary.value?

theorem independent_clause_needs_no_overridden_facts_and_ordinary_limitation_does_not_affect_expiry :
    (termsShort.variation.departure paper).established ∧
    (termsShort.base paper).2.isSome ∧
    (let unknownDue := {termsShort with due.theActualPromisedPerformanceBecameDueOnThisDate := .unknown};
      exactly ((unknownDue.base paper).2.map (·.afterLast)) (day 2026 2 6)) ∧
    (let unknownKind := {termsShort with kind := .unknown};
      exactly ((unknownKind.base paper).2.map (·.afterLast)) (day 2026 2 6)) ∧
    exactly (exclusive foreignHemmung) (day 2026 2 6) ∧ (foreignHemmung.extinguished paper).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem an_actual_order_preserves_a_specific_clock_from_the_request_including_before_ordinary_frists_start :
    (stay.start paper).established ∧
    exactly (stay.asEpisode paper).start.outcome.value? (day 2026 1 30) ∧
    exactly (stayEnd stay) (day 2026 2 4) ∧
    exactly (exclusive (withStayForPresentation stay)) (day 2026 2 9) ∧
    (exclusive (withStayForPresentation {stay with applicant := "Fremde Person"})).isNone ∧
    !({stay with ban.actualOrderForThisBearerPaper := .no}.start paper).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem preliminary_order_needs_real_removal_time_complete_history_and_actual_later_filing :
    (beforeProceeding.start paper).established ∧
    exactly (beforeProceeding.preliminaryEnded paper).2 (day 2026 8 13) ∧
    exactly (stayEnd beforeProceeding) (day 2026 8 13) ∧
    ({beforeProceeding with asOf := day 2026 8 12}.preliminaryEnded paper).1.established false ∧
    openIssue ({beforeProceeding with preliminaryWindow := some {possibleExpiry with fullFilingRecordThrough := some (day 2026 8 12)}}.preliminaryEnded paper).1 ∧
    openIssue ({beforeProceeding with preliminaryWindow := some {possibleExpiry with correspondingRulesResolved := .unknown}}.preliminaryEnded paper).1 ∧
    (((withActualFiling (day 2026 8 12)).preliminaryEnded paper).1).established false ∧
    exactly (((withActualFiling (day 2026 8 13)).preliminaryEnded paper).2) (day 2026 8 13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def disorderedClosure : ProceduralConclusion := {
  closure with
  disposition := ⟨"Spätere Verfahrensbeendigung A13",560,.yes⟩
  calendar := ⟨"Spätere Verfahrensbeendigung A13",560,day 2026 8 10,.yes⟩
}

theorem a_payment_stay_needs_an_actual_order_and_an_ordinary_episode_does_not_move_extinction :
    (let noBan := {stay with ban.actualOrderForThisBearerPaper := .no};
      exactly (exclusive (withStayForPresentation noBan)) (day 2026 2 6)) ∧
    (let futureReview := {stay with asOfTick := 900};
      (exclusive (withStayForPresentation futureReview)).isNone) ∧
    (let regular := {shortRun with presentationHistory.episodes := [.limitationOnly key bearer procedurallyDifferent]};
      exactly (exclusive regular) (day 2026 2 6)) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem an_inconsistent_closing_calendar_below_the_request_is_open_with_a_dispute :
    (let conflict := {stay with courtConclusion := some {closure with calendar.day := day 2026 1 29}};
      (conflict.start paper).established ∧ openIssue (conflict.procedureEnded paper).1 ∧
      (conflict.procedureEnded paper).1.gaps.any (·.evidence == .disputed) ∧ (stayEnd conflict).isNone) := by decide

theorem a_court_closure_before_the_actual_calendar_filing_is_disputed_even_with_confirmed_preliminary_expiry :
    (let conflict := {withActualFiling (day 2026 8 13) with courtConclusion := some disorderedClosure};
      (conflict.start paper).established ∧
      exactly (conflict.preliminaryEnded paper).2 (day 2026 8 13) ∧
      openIssue (conflict.procedureEnded paper).1 ∧
      (conflict.procedureEnded paper).1.gaps.any (·.evidence == .disputed) ∧ (stayEnd conflict).isNone) := by decide

theorem two_different_confirmed_normalizations_of_the_same_filing_leave_both_possible_closings_open :
    (let tail := withActualFiling (day 2026 8 13);
     let right := {disorderedClosure with calendar.day := day 2026 8 15};
     let r := {tail with
       asOf := day 2026 8 20
       courtConclusion := some right
       proceedingOpening := some ⟨tail.application.submitted.name,tail.application.submitted.atTime,day 2026 8 14,.yes⟩};
     (r.start paper).established ∧ openIssue (r.procedureEnded paper).1 ∧
     (r.preliminaryEnded paper).1.gaps.any (·.evidence == .disputed) ∧ (stayEnd r).isNone) := by decide

#print axioms presentation_expiry_then_two_year_limitation_use_different_legal_requirements_and_dates
#print axioms issue_kind_and_one_modified_component_do_not_change_unrelated_rules
#print axioms foreign_evidence_leaves_the_pending_assertion_open_and_ordinary_timing_is_still_scoped
#print axioms independent_clause_needs_no_overridden_facts_and_ordinary_limitation_does_not_affect_expiry
#print axioms an_actual_order_preserves_a_specific_clock_from_the_request_including_before_ordinary_frists_start
#print axioms preliminary_order_needs_real_removal_time_complete_history_and_actual_later_filing
#print axioms a_payment_stay_needs_an_actual_order_and_an_ordinary_episode_does_not_move_extinction
#print axioms an_inconsistent_closing_calendar_below_the_request_is_open_with_a_dispute
#print axioms a_court_closure_before_the_actual_calendar_filing_is_disputed_even_with_confirmed_preliminary_expiry
#print axioms two_different_confirmed_normalizations_of_the_same_filing_leave_both_possible_closings_open

end GermanLegalLean.Verification.IndependentBearerStay
