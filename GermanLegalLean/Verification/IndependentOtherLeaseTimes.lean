import GermanLegalLean.Statutes.BGB.OtherLeaseTimes

namespace GermanLegalLean.BGB.IndependentDates579580a

open AvoidanceGrounds (Moment)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseContext LeaseKind LeaseRef)
open LeaseRentPaymentAndRemedies (RentCalendar RentRef)
open LeaseTermEndAndRenewal (CivilOccurrence)
open OtherLeaseTimes
open ResidentialFixedTerm (Message)
open ResidentialNoticePeriods (Calendar)
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private def on (month : Month.Ordinal) (day : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2032 month day,sec⟩
private def date (month : Month.Ordinal) (day : Day.Ordinal) : Date := (on month day).day
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def called (name : String) (m : Moment) : PerformanceBreach.Occurrence := ⟨name,tick m,.yes⟩
private def occurred (name : String) (m : Moment) : CivilOccurrence := ⟨called name m,m⟩
private def key : LeaseRef := ⟨"Miete L-86","Objekt Kreuzhafen 41","Isa Wrede","Cem Boran"⟩
private def start := called "Miete abgeschlossen M1" (on 1 1)
private def asOf := tick (on 12 31 86399)
private def lease (kind : LeaseKind) : LeaseContext :=
  ⟨key,start,⟨start.atTime,none,asOf,.yes⟩,asOf,kind,.yes,.yes,.yes⟩
private def land : Scope := ⟨lease .otherProperty,.parcel .no⟩
private def industrial : Scope := {land with object := .parcel .yes}
private def gallery : Scope := ⟨lease .nonResidentialRooms,.otherRooms .no⟩
private def office : Scope := {gallery with object := .otherRooms .yes}
private def mover : Scope := ⟨lease .otherProperty,.movable⟩
private def digital : Scope := ⟨lease .otherProperty,.digital .yes⟩
private def endedMover := {mover with lease.period.endsBefore := some (tick (on 8 2))}
private def item : RentRef := ⟨key,"Berechnungsakte R70","Mietzahlung Z4"⟩

private def terminal : RentCharge := ⟨endedMover,item,.entireTerm,none,.unknown,.yes,.yes⟩
private def short : RentCharge := ⟨land,item,.periodic (date 6 1) (date 7 1),none,.yes,.yes,.yes⟩
private def quarterRent : RentCharge := ⟨land,item,.entireTerm,some (date 4 1),.no,.yes,.yes⟩
private def roomRent : RentCharge := ⟨office,item,.periodic (date 7 1) (date 8 1),none,.unknown,.yes,.yes⟩
private def calendarOfPayment : RentCalendar :=
  ⟨item,"Lübeck","Alle für diese Mietforderung notwendigen Tage sind geprüft",.yes,
    [⟨date 7 1,.yes⟩,⟨date 7 2,.yes⟩,⟨date 7 3,.yes⟩],10⟩
private def lawCalendar : Calendar := ⟨"Lübeck",.yes,
  [⟨date 7 1,"Lübeck",.no⟩,⟨date 7 2,"Lübeck",.no⟩,⟨date 7 3,"Lübeck",.no⟩,
   ⟨date 9 1,"Lübeck",.no⟩,⟨date 9 2,"Lübeck",.no⟩,⟨date 9 3,"Lübeck",.no⟩,
   ⟨date 9 6,"Lübeck",.no⟩,⟨date 10 1,"Lübeck",.no⟩,⟨date 10 2,"Lübeck",.no⟩,
   ⟨date 10 3,"Lübeck",.yes⟩,⟨date 10 4,"Lübeck",.no⟩],.originalDay .yes⟩

private def notice (s : Scope) (unit : RentMeasure) (received : Moment) (endDay : Date)
    (person : String := key.landlord) (other : String := key.tenant)
    (id : String := "Kündigung für Miete L86") : Notice :=
  let reached := tick received
  let sent := reached - 100
  ⟨s,⟨key,start.atTime,⟨id,sent,.yes⟩,person,other,.occurred received,
    some (.assessed ⟨id,other,⟨sent,reached,.yes,.yes⟩,.yes⟩)⟩,endDay,unit,lawCalendar,.yes,.yes,.yes,.yes⟩

private def died : DeathReview := ⟨key.tenant,occurred "Tod D1" (on 8 1 3600),"Sibel Boran",.yes⟩
private def heirHears : DeathKnowledge := ⟨died.died.event.name,died.heir,occurred "Erbin erfährt D2" (on 8 15),.yes⟩
private def ownerHears : DeathKnowledge := ⟨died.died.event.name,key.landlord,occurred "Vermieterin erfährt D3" (on 8 2),.yes⟩
private def heirNotice := notice land .monthsOrLonger (on 9 3 3600) (date 11 30) died.heir key.landlord
private def ownerNotice := notice land .monthsOrLonger (on 9 3 3600) (date 11 30) key.landlord died.heir
private def openResult (g : Guard) := !g.established && !g.established false

theorem distinct_payment_dates_follow_rental_object_and_certified_calendar :
    terminal.atTermEnd.established ∧ terminal.afterEachPeriod.established false ∧
    short.periodPaymentAt = some (tick (on 7 1)) ∧
    quarterRent.quarterPaymentDay calendarOfPayment = some (date 7 1) ∧
    roomRent.roomLastPaymentDay calendarOfPayment = some (date 7 3) ∧
    (roomRent.afterEachPeriod).established false ∧
    (quarterRent.quarterPaymentDay {calendarOfPayment with period.claim := "Andere Miete"}) = none := by decide

theorem inheritance_and_landlord_have_different_deadlines_and_require_their_own_evidence :
    (died.effective heirNotice .heir heirHears .landRoomMonthly).established ∧
    (died.effective ownerNotice .landlord ownerHears .landRoomMonthly).established false ∧
    (died.effective heirNotice .heir ownerHears .landRoomMonthly).established false ∧
    (died.effective heirNotice .heir heirHears .landRoomDaily).established false ∧
    openResult (died.effective heirNotice .heir {heirHears with actualFirstKnowledge := .unknown} .landRoomMonthly) ∧
    ({died with legallyContinuingAsHeir := .no}.effective heirNotice .heir heirHears .landRoomMonthly).established false := by decide

theorem term_categories_distinguish_three_calendar_days_quarters_and_extraordinary_rules :
    ((notice gallery .weeks (on 9 6 86399) (date 9 11)).ordinary .landRoomWeekly).established ∧
    ((notice gallery .weeks (on 9 7) (date 9 11)).ordinary .landRoomWeekly).established false ∧
    ((notice office .days (on 7 3 86399) (date 12 31)).ordinary .businessRoomQuarterly).established ∧
    ((notice office .days (on 7 4) (date 12 31)).ordinary .businessRoomQuarterly).established false ∧
    ((notice industrial .monthsOrLonger (on 9 3) (date 11 30)).ordinary .landRoomMonthly).established false ∧
    ((notice industrial .monthsOrLonger (on 10 1) (date 12 31)).ordinary .landRoomMonthly).established ∧
    ((notice mover .weeks (on 9 9 86399) (date 9 12)).ordinary .movableDigitalLonger).established ∧
    ((notice mover .weeks (on 9 10) (date 9 12)).ordinary .movableDigitalLonger).established false ∧
    ((notice digital .days (on 9 6) (date 9 7)).ordinary .movableDigitalDaily).established ∧
    ((notice digital .days (on 9 6) (date 9 7)).extraordinary .movableDigitalDaily "Anerkannter Rechtsgrund" .yes).established false ∧
    digital.unaffectedDigitalRights.established := by decide

theorem a_disjoint_billing_period_gives_no_quarterly_due_date :
    let charge := {quarterRent with billing := .periodic (date 2 1) (date 2 22)}
    charge.quarterPaymentDay calendarOfPayment = none ∧
    ({quarterRent with billing := .periodic (date 4 1) (date 7 1)}.quarterPaymentDay calendarOfPayment) =
      some (date 7 1) := by decide

theorem the_confirmed_duration_prevents_contradictory_subquarterly_classification :
    let charge := {short with billing := .periodic (date 4 1) (date 7 1)}
    charge.afterEachPeriod.established = false ∧ charge.periodPaymentAt = none ∧
    short.afterEachPeriod.established := by decide

theorem one_identifier_cannot_prove_death_and_later_knowledge_or_notice :
    let sameKnowledge := {heirHears with learned.event.name := died.died.event.name}
    let sameNotice := notice land .monthsOrLonger (on 9 3 3600) (date 11 30)
      died.heir key.landlord died.died.event.name
    let badKnowledge := died.effective heirNotice .heir sameKnowledge .landRoomMonthly
    let badNotice := died.effective sameNotice .heir heirHears .landRoomMonthly
    openResult badKnowledge ∧ badKnowledge.gaps.any (·.evidence == .disputed) ∧
    openResult badNotice ∧ badNotice.gaps.any (·.evidence == .disputed) := by decide

#print axioms distinct_payment_dates_follow_rental_object_and_certified_calendar
#print axioms inheritance_and_landlord_have_different_deadlines_and_require_their_own_evidence
#print axioms term_categories_distinguish_three_calendar_days_quarters_and_extraordinary_rules
#print axioms a_disjoint_billing_period_gives_no_quarterly_due_date
#print axioms the_confirmed_duration_prevents_contradictory_subquarterly_classification
#print axioms one_identifier_cannot_prove_death_and_later_knowledge_or_notice

end GermanLegalLean.BGB.IndependentDates579580a
