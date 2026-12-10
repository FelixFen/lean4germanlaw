import GermanLegalLean.Statutes.BGB.ResidentialTerminationGrounds
import GermanLegalLean.Statutes.BGB.ResidentialPartialTermination

namespace GermanLegalLean.BGB.IndependentResidentialGrounds

open Std.Time
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open PerformanceBreach (Occurrence)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open ResidentialTerminationForm (Notice)
open ResidentialNoticePeriods (Timing Calendar DeliveryHistory)
open ResidentialTerminationGrounds (Ground GroundRef LandlordReview EasedReview ExtraordinaryReview)

set_option maxRecDepth 14000
set_option maxHeartbeats 22000000

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩

private def tick (m : Moment) : Tick := m.tick?.getD 0

private def apr (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  day 2031 4 d sec

private def asOf := tick (day 2034 11 22)
private def key : LeaseRef := ⟨"Mietvertrag I-64","Zypressenweg 14, Wohnung 3","Leif Jang","Anna Schwarz"⟩
private def formed := tick (day 2024 8 12)
private def lease : LeaseContext :=
  ⟨key,⟨"Abschluss I-64",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩

private def calendar : Calendar :=
  ⟨"Bremen",.yes,[⟨(apr 1).day,"Bremen",.no⟩,⟨(apr 2).day,"Bremen",.no⟩,
    ⟨(apr 3).day,"Bremen",.no⟩,⟨(apr 4).day,"Bremen",.no⟩,
    ⟨(day 2031 1 1).day,"Bremen",.yes⟩,⟨(day 2031 1 2).day,"Bremen",.no⟩,
    ⟨(day 2031 1 3).day,"Bremen",.no⟩,⟨(day 2031 1 4).day,"Bremen",.no⟩,
    ⟨(day 2031 1 6).day,"Bremen",.no⟩,⟨(apr 15).day,"Bremen",.no⟩],.section193 .yes⟩

private def signed : Form.Facts := {
  declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes} }

private def timing (actor : Bool := true) (receipt : Moment := apr 3 45000)
    (monthEnd : Date := (day 2031 6 30).day) (id : String := "Brief R-88") : Timing :=
  let atTime := tick receipt
  let (writer,recipient) := if actor then (key.landlord,key.tenant) else (key.tenant,key.landlord)
  let scope : ResidentialLeaseScope.Review :=
    ⟨lease,atTime,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
  let n : Notice := ⟨key,formed,⟨id,atTime - 300,.yes⟩,writer,recipient,.yes,.yes,signed⟩
  ⟨scope,n,asOf,.occurred receipt,some (.assessed ⟨id,recipient,⟨atTime - 300,atTime,.yes,.yes⟩,.yes⟩),monthEnd,calendar⟩

private def moveIn (m : Moment) : DeliveryHistory :=
  let e : Occurrence := ⟨"Tatsächlicher erster Besitzübergang",tick m,.yes⟩
  ⟨key,⟨key,key.thing,e,.yes⟩,⟨e,m⟩,.yes⟩

private def establishedFalse (g : Guard) := g.established false
private def unresolved (g : Guard) := !g.established && !g.established false

private def reason (t : Timing) (ref : String) (subject : String) (began : Moment)
    (details : ResidentialTerminationGrounds.UserRelation) (required : Evidence)
    (disclosure : ResidentialTerminationGrounds.Disclosure) : Ground :=
  ⟨⟨key,formed,t.notice.made.name,ref⟩,⟨"Vorgang " ++ ref,tick began,.yes⟩,
    .personalNeed ⟨subject,key.thing,details,required⟩,disclosure⟩

private def review (t : Timing) (reasons : List Ground) : LandlordReview :=
  ⟨t,reasons,.yes,.no,.yes,.yes⟩

private def inNotice (needed : Evidence) (t : Timing := timing true) : Ground :=
  reason t "Eigenbedarf Tanja" "Tanja Jang" (day 2031 3 14) (.family .yes) needed (.inOriginalNotice .yes)

private def laterSeparate (arose : Moment) : Ground :=
  reason (timing true) "Eigenbedarf Leif" key.landlord arose .landlordHimself .yes
    (.sinceArising ⟨"Leifs Bedarf erstmals ergänzt",tick (apr 24),.yes⟩ .yes)

theorem existing_need_and_a_distinct_later_need_remain_separate :
    ((review (timing true) [inNotice .yes]).ordinary (some (moveIn (day 2027 6 26)))).established ∧
    ((review (timing true) [inNotice .yes,laterSeparate (apr 13)]).core).established ∧
    establishedFalse ((review (timing true) [inNotice .no,laterSeparate (day 2031 3 28)]).core) ∧
    ((laterSeparate (apr 13)).subsequentlyUsable (timing true) (tick (apr 3 45000))).established := by decide

-- Fall: Die im Schreiben allein genannte Tochter benötigt die Wohnung nachweislich
-- nicht. Erst zehn Tage nach Zugang entsteht ein anderer Bedarf des Vermieters.
theorem distinct_later_need_does_not_create_an_initial_substantive_ground :
    let t := timing true
    let changed := review t [inNotice .no,laterSeparate (apr 13)]
    let uncertain := review t [inNotice .unknown,laterSeparate (apr 13)]
    let supplied := some (moveIn (day 2027 6 26))
    establishedFalse (changed.ordinary supplied) ∧ unresolved (uncertain.ordinary supplied) := by decide

private def ease (t : Timing) (dwellings : Nat := 2) : EasedReview :=
  ⟨t,.building "Zypressenweg 14" dwellings .yes .yes .yes,
    ⟨key,formed,t.notice.made.name,"Haus mit Vermieterwohnung"⟩,.yes,.yes,.no⟩

theorem facilitated_notice_checks_count_and_adds_three_months :
    establishedFalse ((ease (timing true)).ordinary (some (moveIn (day 2027 6 26)))) ∧
    ((ease (timing true (apr 3 45000) (day 2031 9 30).day)).ordinary
      (some (moveIn (day 2027 6 26)))).established ∧
    establishedFalse (ease (timing true) 3).core := by decide

private def subpart (t : Timing) : ResidentialPartialTermination.Review :=
  ⟨t,⟨key,formed,"Keller 18",t.notice.made.name,"Umbau G-71"⟩,
    .ancillarySpace .yes,.createsRentalHousing .yes,.yes,.yes,.yes⟩

theorem partial_notice_preserves_the_remainder_and_distinguishes_rooms_and_purposes :
    (subpart (timing true)).qualifies.established ∧
    establishedFalse ({subpart (timing true) with kind := .dwelling}.qualifies) ∧
    establishedFalse ({subpart (timing true) with noticeLimitedToThisPart := .no}.qualifies) ∧
    establishedFalse ({subpart (timing true) with planned := .equipsNewAndExistingHousing .no}.qualifies) ∧
    establishedFalse ((subpart (timing true (apr 4))).qualifies) := by decide

private def delay : ResidentialPartialTermination.Delay :=
  ⟨(subpart (timing true)).ref,(day 2031 7 2).day,(day 2031 7 17).day,
    ⟨"Festgestellter Bauaufschub",tick (day 2031 6 12),.yes⟩,.yes⟩

private def unpricedReduction : ResidentialPartialTermination.Reduction :=
  ⟨(subpart (timing true)).ref,.found 79000,.unknown,.unknown⟩

theorem partial_notice_benefits_keep_twinned_project_and_rent_amounts :
    delay.extensionDays (subpart (timing true)) = some 15 ∧
    ({delay with ref := {delay.ref with project := "Anderer Umbau"}}.extensionDays (subpart (timing true))) = none ∧
    ({unpricedReduction with
      reducedMonthlyRentCents := .found 74000
      amountReasonableForPartRemoved := .yes}.newRent (subpart (timing true))) = some 74000 := by decide

-- Fall: Das gesetzliche Recht des Mieters, eine angemessene Senkung zu verlangen,
-- besteht nach wirksamer Teilkündigung, auch wenn deren Höhe ungeklärt ist.
theorem right_to_a_reasonable_reduction_is_distinct_from_quantification :
    let r := subpart (timing true)
    let unrelated := {unpricedReduction with ref := {unpricedReduction.ref with part := "Keller 35"}}
    r.mayDemandReasonableReduction.established ∧
    (unpricedReduction.entitlesToReduction r).established ∧
    unresolved (unpricedReduction.quantifies r) ∧ unpricedReduction.newRent r = none ∧
    establishedFalse (unrelated.entitlesToReduction r) := by decide

theorem calendar_and_handover_control_distinct_time_limits :
    calendar.thirdWorkingDay (apr 1).day = some (apr 3).day ∧
    ((timing false (apr 3 86399)).ordinaryWith none 0).established ∧
    establishedFalse ((timing false (apr 4)).ordinaryWith none 0) ∧
    (moveIn (day 2026 4 2)).additionalMonths (apr 2 86399) = some 0 ∧
    (moveIn (day 2026 4 2)).additionalMonths (apr 3) = some 3 ∧
    (moveIn (day 2026 4 2)).additionalMonths (day 2034 4 2 86399) = some 3 ∧
    (moveIn (day 2026 4 2)).additionalMonths (day 2034 4 3) = some 6 ∧
    ((timing true).ordinaryWith (some (moveIn (day 2027 6 26))) 0).established ∧
    establishedFalse ((timing true).ordinaryWith (some (moveIn (day 2026 4 2))) 0) := by decide

-- Fall: Der dritte Werktag ist nachweislich ein feiertagsfreier Donnerstag.
-- Für den Zugang am Freitag braucht es keinen weiteren Rechtsbefund zu § 193.
theorem known_nonholiday_thursday_cannot_be_extended_to_friday :
    let t := timing false (apr 4)
    establishedFalse ({t with calendar := {calendar with adjustment := .unknown}}.ordinaryWith none 0) ∧
    (calendar.third (day 2031 1 1).day (day 2031 1 6) ResidentialNoticePeriods.ordinarySource).established ∧
    unresolved ({calendar with adjustment := .unknown}.third
      (day 2031 1 1).day (day 2031 1 6) ResidentialNoticePeriods.ordinarySource) := by decide

-- Fall: Bei Abschluss besteht das unbefristete Mietverhältnis schon.
-- Der bei Zugang am 3. April noch nicht überlassene Wohnraum wird erstmals am
-- 17. Mai übergeben. Das setzt keine Fünfjahresverlängerung in Gang.
theorem known_first_handover_after_notice_keeps_the_base_period :
    let t := timing true
    let entry := moveIn (day 2031 5 17)
    (t.ordinaryWith (some entry) 0).established ∧
    establishedFalse (t.extendedForLandlord entry) ∧
    unresolved (t.ordinaryWith none 0) := by decide

private def special (t : Timing) : ExtraordinaryReview :=
  ⟨t,.other "§ 563 Abs. 4 BGB, wichtiger Grund in der Person des Eingetretenen",.yes,.yes⟩

private def furnished (t : Timing) : Timing :=
  {t with scope := {t.scope with furnished := ⟨some ⟨⟨key,t.scope.atTime⟩,.yes,.yes,.no,.no⟩,.yes⟩}}

theorem statutory_notice_binds_material_limits_to_the_same_notice_and_keeps_its_own_period :
    let t := timing true
    let wrong := timing true (apr 3 45000) (day 2031 6 30).day "Anderer Brief"
    let ordinary := review t [inNotice .yes]
    let competing := review wrong [inNotice .yes wrong]
    let r := special t
    let heir := {r with route := .heirOfTenant564 .yes}
    let furnish := special (furnished (timing true (apr 15 73000) (day 2031 4 30).day))
    r.analogyRequired.established ∧ r.regularPeriod.established ∧
    unresolved r.effective ∧
    (r.effective (some ordinary)).established ∧
    establishedFalse (r.effective (some competing) (some (ease wrong))) ∧
    (r.effective none (some (ease t))).established ∧
    establishedFalse heir.analogyRequired ∧ heir.effective.established ∧
    furnish.furnishedPeriod.established ∧ establishedFalse furnish.regularPeriod ∧
    establishedFalse furnish.analogyRequired ∧ furnish.effective.established := by decide

theorem known_nonholiday_fifteenth_cannot_be_extended_to_the_sixteenth :
    let t := furnished (timing true (apr 16 41000) (day 2031 4 30).day)
    let late := {t with calendar := {calendar with adjustment := .unknown}}
    establishedFalse late.furnished ∧ establishedFalse (special late).furnishedPeriod := by decide

#print axioms known_nonholiday_fifteenth_cannot_be_extended_to_the_sixteenth
#print axioms existing_need_and_a_distinct_later_need_remain_separate
#print axioms distinct_later_need_does_not_create_an_initial_substantive_ground
#print axioms facilitated_notice_checks_count_and_adds_three_months
#print axioms partial_notice_preserves_the_remainder_and_distinguishes_rooms_and_purposes
#print axioms partial_notice_benefits_keep_twinned_project_and_rent_amounts
#print axioms right_to_a_reasonable_reduction_is_distinct_from_quantification
#print axioms calendar_and_handover_control_distinct_time_limits
#print axioms known_nonholiday_thursday_cannot_be_extended_to_friday
#print axioms known_first_handover_after_notice_keeps_the_base_period
#print axioms statutory_notice_binds_material_limits_to_the_same_notice_and_keeps_its_own_period

end GermanLegalLean.BGB.IndependentResidentialGrounds
