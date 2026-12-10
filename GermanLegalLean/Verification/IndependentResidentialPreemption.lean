import GermanLegalLean.Statutes.BGB.ResidentialPreemption

namespace GermanLegalLean.BGB.IndependentResidential577

open AvoidanceGrounds (Moment)
open ContractualPreemption (SaleMode)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open ResidentialFixedTerm (Message)
open ResidentialPreemption
open ResidentialNoticePeriods (AdverseClause Calendar)
open TenantConversionProtection (AccommodationScope)
open ResidentialLeaseSuccession (Candidate DeathReview SuccessorFile)
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private def on (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal)
    (sec : Fin 86400 := 0) : Moment := ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩

private def tick (p : Moment) : Tick := p.tick?.getD 0

private def dated (name : String) (p : Moment) : DatedOccurrence := ⟨⟨name,tick p,.yes⟩,p,.yes⟩

private def asOf := tick (on 2030 7 6)

private def key : LeaseRef := ⟨"Keller und Wohnung 79","Kontaktstraße 11, Wohnung OG 79","Henriette Abel","Max Albrecht"⟩

private def formed : Tick := tick (on 2028 4 6)

private def lease : LeaseContext :=
  ⟨key,⟨"Mietanbietung samt Annahme 79",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩

private def buyer := "Jourdan Gül"

private def sale : SaleRef := ⟨key,formed,"Urkunde 284-B","Wohnungseinheit OG 79"⟩

private def completion := dated "Kauf 284-B geschlossen" (on 2030 3 17)

private def delivery : Handover :=
  ⟨key,key.thing,⟨"Übergabe der Schlüssel 166",tick (on 2028 5 1),.yes⟩,.yes⟩

private def conversion := dated "Eintragung Wohnungseigentum H-483" (on 2030 2 13)

private def review : Review :=
  ⟨⟨lease,completion.occurrence.atTime,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,asOf,delivery,
    ⟨sale,buyer,completion,.completed conversion .yes,.ordinary,.yes,.no,.no⟩,⟨none,.yes⟩,none⟩

private def holder (atTime : Moment) : Holder := ⟨sale,key.tenant,atTime,.original .yes⟩

private def message (id sender recipient : String) (when : Moment) : Message :=
  let received := tick when
  let made := received - 90
  ⟨key,formed,⟨id,made,.yes⟩,sender,recipient,.occurred when,
    some (.assessed ⟨id,recipient,⟨made,received,.yes,.yes⟩,.yes⟩)⟩

private def noticeAt := on 2030 3 21 3600

private def notice : Notification :=
  ⟨sale,message "Unterrichtung Z8" buyer key.tenant noticeAt,holder noticeAt,.yes,.yes⟩

private def calendar : Calendar := ⟨"Augsburg",.yes,[],.originalDay .yes⟩

private def history : NoticeHistory := ⟨[notice],asOf,.yes,calendar,.months 2,.yes⟩

private def writable : Form.Facts :=
  { declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes} }

private def electronic : Form.Facts :=
  {declarations := .single {actualElectronicDocument := .yes,ownQualifiedSignature := .yes,addedName := .yes},
   electronicReplacementExcluded := .no}

private def exercise (atTime : Moment) : Exercise :=
  ⟨sale,message "Vorkauf G17" key.tenant key.landlord atTime,holder atTime,history,writable,.yes,.yes⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem a_qualifying_purchase_keeps_object_time_and_exclusions_separate :
    review.right.established ∧
    ({review with purchase.conversion := .completed (dated "Vorfristige Eintragung" (on 2028 4 20)) .yes}.right).established false ∧
    ({review with purchase.conversion := .completed conversion .no}.right).established false ∧
    ({review with purchase.conversion := .contractuallyPlanned .yes .yes}.right).established ∧
    unresolved ({review with purchase.conversion := .contractuallyPlanned .yes .unknown}.right) ∧
    ({review with purchase.buyerIsLandlordsHouseholdMember := .yes,purchase.buyerIsLandlordsFamily := .unknown}.right).established false ∧
    unresolved ({review with purchase.buyerIsLandlordsFamily := .unknown}.right) ∧
    ({review with purchase.mode := .compulsoryExecution}.right).established false ∧
    ({review with purchase.mode := .insolvencyEstate}.right).established false := by decide

theorem correct_notification_controls_date_but_is_not_itself_an_exercise :
    let early := exercise (on 2030 3 18 3300)
    let within := exercise (on 2030 5 21 86399)
    let late := exercise (on 2030 5 22 0)
    (notice.complete review asOf).established ∧
    ({notice with combinedAdviceAboutRight := .no}.complete review asOf).established false ∧
    (early.effective review).established ∧ (within.effective review).established ∧ (late.effective review).established false ∧
    ({within with form := electronic}.effective review).established ∧
    ({late with noticeHistory.entries := [{notice with combinedAdviceAboutRight := .no}]}.effective review).established ∧
    ({within with statement := message "Erklärung an den Erwerber" key.tenant buyer (on 2030 5 21 86399)}.effective review).established false ∧
    ((exercise (on 2030 3 15)).effective review).established false := by decide

theorem statutory_period_remains_when_a_different_period_is_invalid :
    let tooLate := exercise (on 2030 6 1)
    let noEffectOfAgreement := {tooLate with
      noticeHistory.qualifyingPeriod := .days 10
      noticeHistory.periodLegalForThisRight := .no}
    let longer := {tooLate with
      noticeHistory.qualifyingPeriod := .months 4
      noticeHistory.periodLegalForThisRight := .yes}
    let unknownLonger := {longer with noticeHistory.periodLegalForThisRight := .unknown}
    let early := {exercise (on 2030 4 16) with noticeHistory := unknownLonger.noticeHistory}
    let afterBothDates := {exercise (on 2030 7 2) with
      noticeHistory := {unknownLonger.noticeHistory with qualifyingPeriod := .months 3}}
    let sameDuration := {tooLate with
      noticeHistory.periodLegalForThisRight := .unknown}
    (tooLate.effective review).established false ∧
    (noEffectOfAgreement.effective review).established false ∧
    (longer.effective review).established ∧
    unresolved (unknownLonger.effective review) ∧
    (early.effective review).established ∧
    (afterBothDates.effective review).established false ∧
    (sameDuration.effective review).established false := by decide

theorem conflicting_event_identifiers_cannot_prove_the_two_separate_acts :
    let conversionRecord := {conversion with occurrence.name := completion.occurrence.name}
    let conflictingSale := {review with purchase.conversion := .completed conversionRecord .yes}
    let when := on 2030 4 16
    let x := {exercise when with statement := message "Unterrichtung Z8" key.tenant key.landlord when}
    unresolved conflictingSale.right ∧
    conflictingSale.right.gaps.any (·.evidence == .disputed) ∧
    unresolved (x.effective review) ∧
    (x.effective review).gaps.any (·.evidence == .disputed) := by decide


private def death : DeathReview :=
  ⟨lease,on 2030 6 1,"Beurkundeter Tod D32",.occurred (on 2030 4 3),.yes,.yes,.yes⟩

private def childName := "Ebru Albrecht"

private def child : Candidate :=
  ⟨key,death.id,childName,.child,.yes,.yes,.yes,
    ⟨⟨key,death.id,childName,.occurred (on 2030 4 5),.yes⟩,.unadjusted .yes,.notApplicable .yes,none,.yes⟩,.yes⟩

private def entrant : SuccessorFile := ⟨death,[child],[],.yes,.yes⟩

private def disavowal : AdverseClause :=
  ⟨key,formed,⟨"Verzicht auf die gesetzliche Option",formed,.yes⟩,.yes,.yes⟩

private def institution : Review :=
  let welfareRef := {key with tenant := "Wohnraumnotdienst Maria e.V."}
  let welfareLease := {lease with key := welfareRef, kind := .nonResidentialRooms}
  let institutionFacts : AccommodationScope :=
    ⟨welfareRef,.recognizedPrivateWelfareProvider,.yes,.yes⟩
  {review with
    scope.lease := welfareLease
    delivery.lease := welfareRef
    purchase.ref.lease := welfareRef
    institutionalLease := ⟨some institutionFacts,.yes⟩
    institutionalOrigin := some ⟨welfareRef,welfareLease.formation,.yes⟩}

theorem inherited_right_tracks_the_actual_section_563_entrant_and_prior_notice :
    let within := on 2030 5 21 86399
    let late := on 2030 5 22 0
    let inheritor := fun when => Holder.mk sale childName when (.entered entrant)
    let inheritedExercise := fun when => {exercise when with
      holder := inheritor when
      statement := message "Erklärung des eingetretenen Kindes Q8" childName key.landlord when}
    ((inheritor within).succeeds review).established ∧
    ({inheritor within with person := "Anderer bloßer Erbe"}.succeeds review).established false ∧
    ((inheritedExercise within).effective review).established ∧
    ((inheritedExercise late).effective review).established false := by decide

theorem adverse_deviation_is_an_independent_question_even_without_a_qualifying_sale :
    let noSale := {review with purchase.relevantThirdPurchaseLegallyEstablished := .no}
    noSale.right.established false ∧
    (noSale.findings (some disavowal)).getLast?.any (fun b => b.guard.established) ∧
    (review.findings (some {disavowal with deviationHarmsTenant := .no})).getLast?.any
      (fun b => b.guard.established false) := by decide

theorem a_qualifying_institution_also_has_mandatory_protection_against_an_adverse_clause :
    institution.right.established ∧
    (institution.findings (some {disavowal with lease := institution.lease.key})).getLast?.any
      (fun b => b.guard.established) := by decide

#print axioms a_qualifying_purchase_keeps_object_time_and_exclusions_separate
#print axioms correct_notification_controls_date_but_is_not_itself_an_exercise
#print axioms statutory_period_remains_when_a_different_period_is_invalid
#print axioms conflicting_event_identifiers_cannot_prove_the_two_separate_acts

#print axioms inherited_right_tracks_the_actual_section_563_entrant_and_prior_notice
#print axioms adverse_deviation_is_an_independent_question_even_without_a_qualifying_sale
#print axioms a_qualifying_institution_also_has_mandatory_protection_against_an_adverse_clause

end GermanLegalLean.BGB.IndependentResidential577
