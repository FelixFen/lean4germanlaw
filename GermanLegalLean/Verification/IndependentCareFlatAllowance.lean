import GermanLegalLean.Statutes.BGB.AdultCareFlatAllowance
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.Independent.FlatAllowance2026

open GermanLegalLean
open GermanLegalLean.BGB
open AdultCareFlatAllowance AdultCareAppointment
open AdultCareExpenseDeadlines (CalendarEvent FilingCalendar JudicialFiling)
open AdultCareTermination (CareReview)
open AdultCareRemuneration (PaymentReview)
open AdultCareJudicialOversight (OfficeKey)
open KinshipAndParentage (Event)
open AvoidanceGrounds (Moment)
open Std.Time

set_option maxRecDepth 48000
set_option maxHeartbeats 40000000

private def dayTime (year : Int) (month : Month.Ordinal) (day : Day.Ordinal)
    (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day, seconds⟩

private def stamp (m : Moment) : Tick := m.tick?.getD 0

private def docket := "Betreuungsakte M819"
private def resident := "Rebekka Mohr"
private def court := "Betreuungsgericht Ried"
private def holder := "Pavel Unger"
private def orderId := "Beschluss A32"
private def item := "Pauschale Y17"
private def appointed := dayTime 2027 3 12 61200
private def issue := dayTime 2027 3 10 28700
private def area : Area := .ordinary "Gesundheitsangelegenheiten für diese Betreuung"

private def event (id who recipient object : String) (when : Moment) : CaseEvent :=
  ⟨docket, resident, id, who, recipient, object, .known (stamp when), .yes⟩

private def calEvent (id who recipient object : String) (when : Moment) : CalendarEvent :=
  ⟨event id who recipient object when, when.day, .yes⟩

private def payment (evaluation : Moment) (caretaker : String := holder) (orderRef : String := orderId) :
    PaymentReview :=
  let c : CaseRef := ⟨docket, resident, stamp evaluation⟩
  let earlier := {c with asOf := stamp appointed}
  let first := event ("Erlass von " ++ orderRef) court "Akte" orderRef issue
  let served := event ("Bekanntgabe von " ++ orderRef) court caretaker orderRef appointed
  let care : CareReview := ⟨c, court, "Betreuung M30", .yes⟩
  let order : CourtOrder := ⟨earlier, court, orderRef, caretaker, first, .yes, .ordinary served⟩
  let office : Scope.Facts := ⟨order, [⟨area, .yes, .no⟩], .yes,
    .ordinary ⟨{earlier with asOf := stamp issue}, court, order.reference, first.eventId, some 63, .yes⟩, .yes⟩
  ⟨care, office, "Nicht vergütete Betreuung M30",
    .documented ⟨care.key, OfficeKey.of office, earlier.asOf, .volunteer, .yes⟩ .yes⟩

private def year (valuation : Moment) (cycle : Nat) (ending : YearEnding := .completed .yes)
    (caretaker : String := holder) (orderRef : String := orderId) : CareYear :=
  let legalAppointment := calEvent ("Bekanntgabe von " ++ orderRef) court caretaker orderRef appointed
  ⟨payment valuation caretaker orderRef, legalAppointment, cycle, ending, valuation.day, .yes, .yes, .unknown, .unknown⟩

private def allowance (valuation : Moment) (cycle : Nat := 0) (ending : YearEnding := .completed .yes) :
    AllowanceReview :=
  ⟨year valuation cycle ending, item, .regular, .yes⟩

private def earlyEnd (date : Moment) : YearEnding :=
  .earlyOfficeEnd (calEvent "Entlassung E31" court holder orderId date)

private def withClosing (r : AllowanceReview) (boundary : Moment) (followingDay : Bool := false) : AllowanceReview :=
  let y := r.year
  let cutoff : AnniversaryBoundary := ⟨OfficeKey.of y.payment.office,y.appointment.event.eventId,
    y.afterCompletedYears + 1,stamp boundary,followingDay⟩
  {r with year.closingBoundary := .documented cutoff .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem the_payment_of_the_first_full_year_is_tied_to_this_effective_appointment :
    let before := allowance (dayTime 2028 3 11)
    let after := allowance (dayTime 2028 3 13)
    let wrongDay := {after with year.appointment.event.event := Event.known (stamp issue)}
    before.due.established false &&
    after.due.established && after.grossCents == some 45000 &&
    openGuard wrongDay.due &&
    {after with noRemunerationForThisCare := .no}.due.established false := by decide

theorem an_ordinary_annual_payment_is_open_or_refuted_before_the_legal_boundary :
    let tooEarly := dayTime 2028 3 12 25200
    let sameHour := dayTime 2028 3 12 61200
    let r := allowance tooEarly
    stamp tooEarly < stamp sameHour ∧ openGuard r.due ∧ r.grossCents = none ∧
    (withClosing r sameHour).due.established false ∧
    (withClosing (allowance sameHour) sameHour).due.established := by decide

theorem early_end_counts_completed_and_started_months_of_the_same_office_year :
    let afterDay := dayTime 2027 5 2
    let dayOne := allowance afterDay 0 (earlyEnd (dayTime 2027 3 12 68000))
    let nextCalendarMonth := allowance afterDay 0 (earlyEnd (dayTime 2027 4 3))
    let newOfficeMonth := allowance afterDay 0 (earlyEnd (dayTime 2027 4 13))
    let tied := allowance afterDay 0 (earlyEnd appointed)
    dayOne.grossCents == some 3750 &&
    nextCalendarMonth.grossCents == some 3750 &&
    newOfficeMonth.grossCents == some 7500 &&
    openGuard tied.due := by decide

private def paid (r : AllowanceReview) (n : Nat) (which : String) (when : Moment)
    (type : ReceiptType := .advance) : PriorReceipt :=
  ⟨r.key, n, calEvent which resident r.year.payment.office.order.holder r.claim when, type, .yes,
    r.year.afterCompletedYears⟩

theorem each_caretakers_allowance_has_its_own_offsets_and_duplicate_payments_are_unresolved :
    let r := allowance (dayTime 2028 3 15)
    let borrower : AllowanceReview := ⟨year (dayTime 2028 3 15) 0 (.completed .yes) "Tim Bukow" "Beschluss B33",
      item, .regular, .yes⟩
    let deposit := paid r 3500 "Vorschuss K9" (dayTime 2027 5 12)
    let refund := paid r 2000 "Erstattung P18" (dayTime 2028 3 13) .reimbursement
    r.key != borrower.key &&
    r.grossCents == some 45000 && borrower.grossCents == some 45000 &&
    r.netCents ⟨[deposit,refund],.yes⟩ == some 39500 &&
    borrower.netCents ⟨[],.yes⟩ == some 45000 &&
    borrower.netCents ⟨[deposit],.yes⟩ == none &&
    r.netCents ⟨[deposit,deposit],.yes⟩ == none &&
    r.netCents ⟨[deposit],.unknown⟩ == none &&
    r.netCents ⟨[{deposit with checkedForCycle := 1}],.yes⟩ == none := by decide

theorem a_substitute_without_actual_work_has_no_billable_period :
    let basic := allowance (dayTime 2028 3 15)
    let work : PartOfYear := ⟨basic.key, 0, calEvent "Vertretung V31" holder "Betreuungsakte" item
      (dayTime 2027 12 1), 1, 4, .yes⟩
    let someone := {basic with role := .preventionCaretaker .yes (.documented work .yes)}
    let someoneNotWorking := {basic with role := .preventionCaretaker .yes .absentAfterReview}
    let unknownActivity := {basic with role := .preventionCaretaker .yes .unknown}
    someone.grossCents == some 11250 && someoneNotWorking.due.established false &&
    openGuard unknownActivity.due &&
    {basic with role := .preventionCaretaker .yes (.documented {work with checkedForCycle := 1} .yes)}.grossCents == none := by decide

private def due : AllowanceReview := allowance (dayTime 2030 7 3) 1
private def courthousePlace := "Ried, Gerichtsstand in der Sache"
private def officialCalendar : FilingCalendar :=
  ⟨courthousePlace, [⟨(dayTime 2030 7 1).day, courthousePlace, .no⟩], .yes⟩

private def billing : ClaimReview :=
  ⟨due, officialCalendar, [], [], .yes, ⟨[], .yes⟩⟩

private def file (r : AllowanceReview) (name position : String) (day : Moment) : JudicialFiling :=
  ⟨⟨r.key.payment,position⟩,calEvent name r.year.payment.office.order.holder court position day,
    .careCourt,.yes,.amount 45000,.yes⟩

private def previous : JudicialFiling :=
  file due "Ausdrücklicher Antrag E25" "Erstes Betreuungsjahr Y16" (dayTime 2028 4 2)

private def reportApplication (start : JudicialFiling := previous) (when : Moment := dayTime 2029 3 15) : ReportApplication :=
  ⟨start, 0, .yes, calEvent "Jahresbericht J61" holder court item when, .yes, .absentAfterReview⟩

theorem six_months_follow_the_accrual_year_rather_than_the_ordinary_expense_calendar :
    let before := file due "Antrag vor Anspruchsentstehung A8" item (dayTime 2029 3 1)
    let adjusted := file due "Gerichtseingang zum Werktag M14" item (dayTime 2030 7 1)
    let late := file due "Verspäteter Eingang M15" item (dayTime 2030 7 2)
    billing.rawDeadline == some (dayTime 2030 6 30).day &&
    (billing.wholeClaimFiled before).established false &&
    (billing.wholeClaimFiled adjusted).established &&
    (billing.wholeClaimFiled late).established false &&
    {billing with explicit := [late]}.lapsed.established := by decide +kernel

theorem a_later_report_requires_the_first_express_claim_and_excludes_an_express_preceding_waiver :
    let annual := reportApplication
    let waiver1 := calEvent "Verzicht X91" holder court item (dayTime 2029 3 14)
    let waiver2 := calEvent "Verzicht X92" holder court item (dayTime 2029 3 16)
    let waived := {annual with expressWaiver := .documented waiver1 .yes}
    let laterWaiver := {annual with expressWaiver := .documented waiver2 .yes}
    let reverse := reportApplication (file due "Anderer späterer Antrag" "Erstes Betreuungsjahr Y16" (dayTime 2029 3 16))
    (annual.deemed due).established &&
    {billing with reports := [annual]}.preserved.established &&
    (waived.deemed due).established false && (laterWaiver.deemed due).established &&
    (reverse.deemed due).established false &&
    openGuard ({annual with expressWaiver := .unknown}.deemed due) := by decide

theorem the_report_fiction_rejects_an_express_claim_before_the_first_appointment :
    let earlierDate := dayTime 2027 1 12
    let impossible := file due "Verfrühter angeblicher Erstantrag A4" "Erstes Betreuungsjahr Y16" earlierDate
    let later := reportApplication impossible
    stamp earlierDate < stamp appointed ∧
    (later.deemed due).established false ∧
    {billing with reports := [later]}.preserved.established false := by decide

#print axioms the_payment_of_the_first_full_year_is_tied_to_this_effective_appointment
#print axioms an_ordinary_annual_payment_is_open_or_refuted_before_the_legal_boundary
#print axioms early_end_counts_completed_and_started_months_of_the_same_office_year
#print axioms each_caretakers_allowance_has_its_own_offsets_and_duplicate_payments_are_unresolved
#print axioms a_substitute_without_actual_work_has_no_billable_period
#print axioms six_months_follow_the_accrual_year_rather_than_the_ordinary_expense_calendar
#print axioms a_later_report_requires_the_first_express_claim_and_excludes_an_express_preceding_waiver
#print axioms the_report_fiction_rejects_an_express_claim_before_the_first_appointment

theorem an_office_ending_before_a_proven_annual_boundary_can_have_twelve_started_months :
    let cutoff := dayTime 2028 3 12 25200
    let later := dayTime 2028 3 13
    let originalHour := dayTime 2028 3 12 61200
    let done := allowance later 0 (earlyEnd cutoff)
    stamp cutoff < stamp originalHour ∧
    done.year.countBegunMonths cutoff.day = 12 ∧
    openGuard done.due ∧ done.grossCents = none ∧
    (withClosing done later true).due.established ∧ (withClosing done later true).grossCents = some 45000 := by decide

#print axioms an_office_ending_before_a_proven_annual_boundary_can_have_twelve_started_months

theorem the_explicit_filing_must_already_have_reached_the_mapped_annual_boundary :
    let cutoff := dayTime 2029 3 12 61200
    let tooEarly := file due "Morgens eingegangener Antrag U1" item (dayTime 2029 3 12 25200)
    let atCutoff := file due "Rechtzeitig eingegangener Antrag U2" item cutoff
    let scheduled := {billing with allowance := withClosing due cutoff}
    (scheduled.wholeClaimFiled tooEarly).established false ∧
    (scheduled.wholeClaimFiled atCutoff).established ∧
    openGuard (billing.wholeClaimFiled tooEarly) := by decide +kernel

#print axioms the_explicit_filing_must_already_have_reached_the_mapped_annual_boundary

end GermanLegalLean.Independent.FlatAllowance2026
