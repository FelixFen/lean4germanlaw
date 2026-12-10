import GermanLegalLean.Statutes.BGB.AdultCareExpenseDeadlines

namespace GermanLegalLean.Independent.Expense2026

open GermanLegalLean
open GermanLegalLean.BGB
open AdultCareExpenseBasis AdultCareExpenseDeadlines AdultCareAppointment
open AdultCareTermination (CareReview)
open AdultCareRemuneration (PaymentReview Category)
open AdultCareJudicialOversight (OfficeKey)
open KinshipAndParentage (Event)
open Std.Time

set_option maxRecDepth 16000
set_option maxHeartbeats 42000000

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month day

private def portfolio : CaseRef := ⟨"Betreuungsakte D614", "Selma Jahn", 440⟩
private def courthouse := "Betreuungsgericht Kiesfurth"
private def trustee := "Hilmar Lange"
private def item := "Aufwand Dokumentenlager D67"
private def administrativeArea : Area := .ordinary "Wirtschaftliche Verwaltung der dokumentierten Sachen"
private def review : CareReview := ⟨portfolio, courthouse, "Betreuung T22", .yes⟩

private def event (id who recipient object : String) (when : Tick) : CaseEvent :=
  ⟨portfolio.docket, portfolio.person, id, who, recipient, object, .known when, .yes⟩

private def office : Scope.Facts :=
  let c := {portfolio with asOf := 95}
  let first := event "Bestellungsentscheidung E51" courthouse "Gerichtsakte" "Bestellung X91" 38
  let assigned := event "Bekanntgabe A15" courthouse trustee "Bestellung X91" 55
  let court : CourtOrder := ⟨c, courthouse, "Bestellung X91", trustee, first, .yes, .ordinary assigned⟩
  ⟨court, [⟨administrativeArea, .yes, .no⟩], .yes,
    .ordinary ⟨{c with asOf := 38}, courthouse, court.reference, first.eventId, some 62, .yes⟩, .yes⟩

private def payment (category : Category := .volunteer) : PaymentReview :=
  ⟨review, office, "Aufwendungen im gerichtlich zugewiesenen Bereich",
    .documented ⟨review.key, OfficeKey.of office, 95, category, .yes⟩ .yes⟩

private def accrued : CaseEvent := event "Auslagenbeleg H32" trustee "Aktenservice M51" item 95

private def expense : ExpenseReview :=
  ⟨payment, item, administrativeArea, .itemsOrThirdPartyServices,
    .yes, accrued, .yes, .yes, .found 4600⟩

private def demand (when : Tick) (prospective : Evidence := .yes) : AdvanceDemand :=
  ⟨expense.key, event "Vorschussverlangen P14" trustee portfolio.person item when,
    4900, .found 4600, .yes, prospective⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def found (rows : List (Branch String)) (id : String) (answer : Bool := true) : Bool :=
  rows.any fun row => row.id == id && row.guard.established answer

theorem advance_precedes_the_same_outlay_and_does_not_replace_its_later_reimbursement :
    let inAdvance := demand 92
    let tooLate := demand 102
    let ambiguous := demand 95
    let duplicated := {inAdvance with communicated.eventId := accrued.eventId}
    expense.recoverable.established && expense.cents == some 4600 &&
    (inAdvance.owed expense).established && inAdvance.cents expense == some 4600 &&
    openGuard (tooLate.owed expense) &&
    (tooLate.owed expense).premises.any (fun p => p.evidence == .disputed) &&
    (demand 102 .no |>.owed expense).established false &&
    openGuard (ambiguous.owed expense) && openGuard (duplicated.owed expense) &&
    (duplicated.owed expense).premises.any (fun p => p.evidence == .disputed) &&
    (demand 45 |>.owed expense).established false := by decide

theorem volunteer_status_and_the_legally_recognized_insurance_branches_remain_distinct :
    let i : InsuranceReview := ⟨expense.key, "Sachbezogene Police S59", .yes, .no, .yes, .no⟩
    let professional := {expense with payment := payment .independentProfessional}
    let eligible := {expense with kind := .insurance i}
    let carOwnersLiability := {eligible with kind := .insurance {i with premiumIsVehicleOwnersLiabilityInsurance := .yes}}
    let uncertain := {eligible with kind := .insurance {i with coversCaretakersThirdPartyLiabilityFromThisCare := .unknown}}
    let lawFirmWork := {expense with kind := .ownOccupationalService "Anwaltsberuf" .yes, legallyOwnOutlay := .no}
    eligible.recoverable.established && carOwnersLiability.recoverable.established false &&
    openGuard uncertain.recoverable && professional.recoverable.established false &&
    lawFirmWork.recoverable.established := by decide

theorem the_travel_rate_separates_kilometre_allowance_from_own_documented_cash_costs :
    let vehicle := fun e => VehicleRate.ownOrFreeCar 17 240 e
    let travel := fun e => TravelReview.mk expense.key "Fahrt D62" .yes (.ordinary (vehicle e) .yes)
    (travel .yes).cents expense.key == some 954 &&
    (travel .no).cents expense.key == some 240 &&
    (travel .unknown).cents expense.key == none &&
    (TravelReview.cents ⟨expense.key, "Zugfahrt Z81", .yes, .ordinary (.scheduledService 7600 6800) .yes⟩ expense.key) ==
      some 6800 := by decide

private def place := "Kiesfurth, rechtlicher Ort des Verfahrens"
private def shortDay := date 2027 2 15
private def longDay := date 2027 4 15
private def nominalDay := date 2027 11 30
private def laterThanAll := date 2027 12 9

private def localCalendar : FilingCalendar :=
  ⟨place, [⟨shortDay, place, .no⟩, ⟨longDay, place, .no⟩, ⟨nominalDay, place, .no⟩], .yes⟩

private def context : ReviewContext :=
  ⟨expense, ⟨accrued, date 2026 8 31, .yes⟩, laterThanAll, .yes, localCalendar⟩

private def ordinary : ClaimHistory := ⟨context, .absentAfterReview, [], .yes⟩

private def limit (id : String) (issue serve : Tick) (published lastDay : PlainDate) : CourtLimit :=
  ⟨expense.key, id, event ("Entscheidung " ++ id) courthouse "Gerichtsakte" id issue,
    ⟨event ("Bekanntgabe " ++ id) courthouse trustee id serve, published, .yes⟩, lastDay, .yes, .yes, .no⟩

private def original : CourtLimit := limit "Frist D98" 120 129 (date 2027 1 15) shortDay

private def prolonged : CourtLimit := limit "Verlängerte Frist F17" 140 145 (date 2027 2 10) longDay

private def extension (motionAt : Tick) (motionDay : PlainDate) : Extension :=
  ⟨original.reference, ⟨event "Verlängerungsantrag W55" trustee courthouse original.reference motionAt, motionDay, .yes⟩,
    prolonged, .yes⟩

private def extended (episodes : List Extension := [extension 135 (date 2027 2 5)]) : ClaimHistory :=
  ⟨context, .documented ⟨original, episodes, .yes⟩ .yes, [], .yes⟩

private def filing (name : String) (stamp : Tick) (day : PlainDate) (quantification : Quantification)
    (claimsWhole : Evidence) : JudicialFiling :=
  ⟨expense.key, ⟨event name trustee courthouse item stamp, day, .yes⟩, .careCourt, .yes,
    quantification, claimsWhole⟩

private def regular := filing "Erklärung D74" 290 nominalDay (.amount 4600) .yes

theorem fifteen_months_clip_at_the_calendar_boundary_and_do_not_accept_a_later_filing :
    let after := filing "Erklärung L18" 303 (date 2027 12 1) (.amount 4600) .yes
    context.statutoryRawLastDay == nominalDay &&
    ordinary.lastDay == some nominalDay &&
    (ordinary.filedInTime regular).established &&
    (ordinary.filedInTime after).established false &&
    (regular.countsAgainstResident expense.payment item).established &&
    (regular.countsAgainstTreasury expense.payment item).established &&
    {ordinary with filings := [after]}.lapsed.established := by decide

theorem a_later_application_cannot_support_an_earlier_judicial_extension :
    let proper := extension 135 (date 2027 2 5)
    let later := extension 142 (date 2027 2 8)
    let tied := extension 140 (date 2027 2 6)
    let wrongStart := {proper with priorOrder := "Nicht derselbe Fristbeschluss"}
    (proper.authorized original context).established &&
    (later.authorized original context).established false &&
    openGuard (tied.authorized original context) &&
    openGuard (wrongStart.authorized original context) &&
    (extended [proper]).lastDay == some longDay &&
    (extended [later]).lastDay == some shortDay &&
    (extended [tied]).lastDay == none := by decide

theorem a_timely_partial_claim_does_not_keep_the_entire_amount_or_prove_its_full_expiry :
    let amount := filing "Teilforderung P40" 162 (date 2027 4 11) (.amount 2000) .no
    let unquantified := {amount with quantification := .unknown}
    let numericallyWhole := filing "Vollforderung E67" 178 (date 2027 4 12) (.amount 4600) .yes
    let h := {extended with filings := [amount]}
    (h.filedPartInTime amount).established &&
    (h.filedInTime amount).established false && h.preserved.established false && h.lapsed.established false &&
    openGuard (h.filedPartInTime unquantified) &&
    {extended with filings := [numericallyWhole]}.preserved.established &&
    found h.findings "adult-care-expense-deadlines-specified-part-in-time" &&
    found h.findings "adult-care-expense-deadlines-specified-in-court-set-time" false := by decide

theorem neither_filing_fiction_supports_the_whole_amount_when_the_reported_amount_is_a_part :
    let inconsistent := filing "Anmeldung T10" 160 (date 2027 4 10) (.amount 2000) .yes
    let full := filing "Voller Antrag M12" 162 (date 2027 4 11) (.amount 4600) .yes
    let h := {extended with filings := [inconsistent]}
    let satisfied := {extended with filings := [full]}
    let resident := "adult-care-expense-deadlines-opposes-resident"
    let treasury := "adult-care-expense-deadlines-opposes-treasury"
    openGuard h.preserved &&
    !found h.findings resident && !found h.findings treasury &&
    found satisfied.findings resident && found satisfied.findings treasury &&
    (h.filedInTime inconsistent).premises.any (fun p => p.evidence == Evidence.disputed) := by decide

theorem a_part_has_exact_recipient_effect_even_when_the_filing_is_late :
    let part := filing "Teilbetrag nach Frist" 213 (date 2027 4 16) (.amount 2000) .no
    let forResident := {extended with filings := [part]}
    let court := "Gericht des direkten Staatskassenwegs"
    let direct := {part with received.event.recipient := court, route := .judicialAgainstTreasury court .yes}
    let directly := {extended with filings := [direct]}
    let partResident := "adult-care-expense-deadlines-part-opposes-resident"
    let partTreasury := "adult-care-expense-deadlines-part-opposes-treasury"
    (forResident.filedPartInTime part).established false &&
    found forResident.findings partResident &&
    found forResident.findings partTreasury &&
    found directly.findings partResident false &&
    found directly.findings partTreasury := by decide

#print axioms advance_precedes_the_same_outlay_and_does_not_replace_its_later_reimbursement
#print axioms volunteer_status_and_the_legally_recognized_insurance_branches_remain_distinct
#print axioms the_travel_rate_separates_kilometre_allowance_from_own_documented_cash_costs
#print axioms fifteen_months_clip_at_the_calendar_boundary_and_do_not_accept_a_later_filing
#print axioms a_later_application_cannot_support_an_earlier_judicial_extension
#print axioms a_timely_partial_claim_does_not_keep_the_entire_amount_or_prove_its_full_expiry
#print axioms neither_filing_fiction_supports_the_whole_amount_when_the_reported_amount_is_a_part
#print axioms a_part_has_exact_recipient_effect_even_when_the_filing_is_late

end GermanLegalLean.Independent.Expense2026
