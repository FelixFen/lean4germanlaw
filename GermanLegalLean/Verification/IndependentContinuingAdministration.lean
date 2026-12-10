import GermanLegalLean.Statutes.BGB.TestamentaryExecutorContinuingAdministration

namespace GermanLegalLean.BGB.IndependentContinuingAdministration

open Std.Time
open AvoidanceGrounds (Moment)
open EstatePartition (Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorDuties (Administration EstateAsset OfficeState)
open TestamentaryExecutorCommitments (CommitmentReview)
open TestamentaryExecutorContinuingAdministration

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal)
    (s : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,s⟩
private def tick (t : Moment) : Tick := t.tick?.getD 0
private def fall := day 2032 2 29 23214
private def during := tick (day 2047 7 19 864)
private def after := tick (day 2063 12 18 6400)
private def endDay := tick (day 2062 3 1)
private def completedTasks := tick (day 2049 4 2 750)
private def oldEnd := tick (day 2045 6 17 557)
private def personEvent := tick (day 2065 8 9 43)
private def asset := "Barkasse mit Inventarnummer SN 37"
private def office (t : Tick := during) : OfficeState :=
  let c : TestamentaryExecutorAppointment.Context :=
    ⟨⟨⟨"Quellenprüfung 31","",tick (day 2068 5 9),.yes⟩,
      "Testament A5","Wera Weissbach",Observed.at (tick (day 2030 2 5 210))⟩,
      "Nachlass Weissbach","Bestellung der Verwalterin",tick fall,Observed.at (tick fall),
      .yes,"Nachlassgericht Ringburg",.yes⟩
  ⟨c,⟨c.key,"Antonia Meyer","Bestellung Nr. 98",Observed.at (tick (day 2036 6 3 739)),.yes⟩,t,.yes⟩
private def p (o : OfficeState) (scope : Scope := .asset asset) : Administration :=
  ⟨o.ref,scope,.yes⟩
private def order (o : OfficeState) : ManagementOrder :=
  ⟨p o,"Organisationsauftrag im Nachlass A5",.administrationOnly,.yes,.doubtAfterInterpretation⟩
private def duration (o : OfficeState) : DurationReview :=
  ⟨order o,fall,.ordinary none⟩
private def endOfManagement (o : OfficeState) (event : EndpointObservation) : PersonalEndpoint :=
  ⟨o.ref,(order o).clause,"Hugo Weissbach",.heir,.naturalPerson,.death,event,.yes,.yes⟩
private def commitment (o : OfficeState) : CommitmentReview :=
  let id := "Vertrag zur Nutzung der Barkasse W7"
  ⟨⟨o.ref,id,"Reparaturbetrieb Schober",.yes,.noGiftPromise⟩,p o,.asset asset,.no,
    .noneVerified,.noneVerified,⟨o.ref,.enterCommitment,id,.no⟩⟩

private def positive (g : Guard) : Bool := g.established
private def negative (g : Guard) : Bool := g.established false
private def unsettled (g : Guard) : Bool := !positive g && !negative g
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem directive_and_phase_use_different_tests :
    let current := office during
    let later := office completedTasks
    let mode := ManagementMode.afterOtherDuties "Auslieferung eines Vermächtnisses und Teilung" (Observed.at completedTasks) .yes
    let delayed := { (duration current) with order.mode := mode}
    ((duration current).active current).established &&
    (delayed.order.continuesAfterOtherDuties current).established &&
    (delayed.active current).established false &&
    (delayed.active later).established &&
    ({delayed with order.mode := .afterOtherDuties "Auslieferung und Teilung" (Observed.at completedTasks) .no}.active later).established false &&
    (delayed.active {later with stillHoldsThisOfficeAtTime := .no}).established false := by decide

theorem presumption_requires_interpreted_doubt_and_does_not_displace_gift_limits :
    let o := office during
    let d := duration o
    let ordinary := commitment o
    let unlawfulGift := {ordinary with debt.kind := .giftPromise .no .no}
    let charitableGift := {ordinary with debt.kind := .giftPromise .no .yes}
    let outside := {ordinary with administrationPurpose := .asset "Fernseher eines anderen Nachlasses"}
    (d.presumesSection2207Authority o).established &&
    (d.mayEnterBySection2207 o ordinary).established &&
    (d.mayEnterBySection2207 o unlawfulGift).established false &&
    (d.mayEnterBySection2207 o charitableGift).established &&
    (d.mayEnterBySection2207 o outside).established false &&
    ({d with order.commitmentAuthority := .withheldByWill}.section2207Authority o).established false &&
    ({d with order.commitmentAuthority := .grantedByWill}.presumesSection2207Authority o).established false &&
    unsettled ({d with order.commitmentAuthority := .unknown}.section2207Authority o) := by decide

theorem leap_day_cap_uses_opening_and_exact_end_of_the_last_day :
    let prior := office (endDay - 1)
    let cutoff := office endDay
    let d := duration cutoff
    d.firstTimeOutsideThirtyYears cutoff == some endDay &&
    (d.active prior).established &&
    (d.active cutoff).established false &&
    (d.expiresUnderStatutoryCap cutoff).established &&
    unsettled ({d with opening := day 2032 2 29 23215}.active cutoff) &&
    ({d with limit := .ordinary (some oldEnd)}.active (office oldEnd)).established false := by decide

theorem personal_exception_is_specific_to_a_proven_role_event_and_time :
    let current := office after
    let e := endOfManagement current (.reached personEvent)
    let d := duration current
    let natural := {d with limit := .untilPersonalEndpoint e}
    let unrelated := {d with limit := .untilPersonalEndpoint {e with role := .unrelated}}
    let entity := {d with limit := .untilPersonalEndpoint {e with personKind := .legalPerson}}
    let expiredEvidence := {d with limit := .untilPersonalEndpoint {e with observation := .pendingThrough (after - 1)}}
    let earlierEvent := {e with kind := .otherPersonalEvent "Volljährigkeit", observation := .reached (after - 1)}
    let earlier := {d with limit := .untilPersonalEndpoint earlierEvent}
    (natural.continuesPastStatutoryCap current).established &&
    (natural.active (office personEvent)).established false &&
    (natural.expiresUnderStatutoryCap current).established false &&
    (unrelated.active current).established false &&
    (entity.legalPersonKeepsCap current).established &&
    (entity.expiresUnderStatutoryCap current).established &&
    unsettled (expiredEvidence.active current) &&
    (earlier.active current).established false := by decide

private def sale (o : OfficeState) : HeirAct :=
  ⟨⟨o.ref,asset,.yes,.yes⟩,.movable,"Übereignung U17","Hugo Weissbach",some "Ragna Stuhr",
    o.atTime,.propertyDisposition "Eigentum an SN 37",.yes,.yes⟩
private def legalAcquisition (o : OfficeState) (act : HeirAct) (basis : AcquisitionBasis) :
    ThirdPartyAcquisition :=
  ⟨o.ref,act.id,act.asset.id,act.heir,act.recipient.getD "", "Eigentum an SN 37",
    act.atTime,.yes,.yes,basis⟩

theorem own_disposition_needs_the_heirs_identified_asset_in_current_management :
    let now := office during
    let late := office after
    let assetAct := sale now
    let a := AdministrationAtDisposition.continuing (duration now)
    (assetAct.ownDispositionBarred a now).established &&
    ({assetAct with kind := .obligation}.ownDispositionBarred a now).established false &&
    ({assetAct with asset.id := "Ein unverwaltetes Gemälde"}.ownDispositionBarred a now).established false &&
    ({assetAct with asset.belongsToEstateAtReviewedTime := .no}.ownDispositionBarred a now).established false &&
    (assetAct.ownDispositionBarred a {now with stillHoldsThisOfficeAtTime := .no}).established false &&
    ((sale late).ownDispositionBarred (.continuing (duration late)) late).established false &&
    (assetAct.ownDispositionBarred (.ordinary (p now) .yes) now).established &&
    unsettled (assetAct.ownDispositionBarred .unknown now) := by decide

theorem protected_movable_acquisition_is_corresponding_and_transaction_bound :
    let o := office during
    let d := sale o
    let a := AdministrationAtDisposition.continuing (duration o)
    let g := legalAcquisition o d (.movable .yes .yes .yes)
    (d.ownDispositionBarred a o).established &&
    (g.protected d a o).established &&
    ({g with basis := .movable .yes .no .yes}.protected d a o).established false &&
    ({g with basis := .movable .yes .yes .no}.protected d a o).established false &&
    ({g with asset := "Anderer beweglicher Gegenstand"}.protected d a o).established false &&
    ({g with completedAt := during + 1}.protected d a o).established false &&
    unsettled ({g with basis := .movable .yes .disputed .yes}.protected d a o) := by decide

theorem register_notice_and_certificate_knowledge_paths_do_not_cure_each_other :
    let o := office during
    let d := {sale o with assetCategory := .landOrRegisteredRight}
    let a := AdministrationAtDisposition.continuing (duration o)
    let register := legalAcquisition o d (.landRegister .no .no .yes)
    let certificate := legalAcquisition o d (.inheritanceCertificate "Gerichtlicher Erbschein Nr. R 16" .yes .no .no)
    (register.protected d a o).established &&
    ({register with basis := .landRegister .yes .no .yes}.protected d a o).established false &&
    ({register with basis := .landRegister .no .yes .yes}.protected d a o).established false &&
    (certificate.protected d a o).established &&
    ({certificate with basis := .inheritanceCertificate "Gerichtlicher Erbschein Nr. R 16" .yes .no .yes}.protected d a o).established false &&
    unsettled ({certificate with basis := .inheritanceCertificate "Gerichtlicher Erbschein Nr. R 16" .yes .unknown .no}.protected d a o) := by decide

theorem known_deceased_testator_can_be_neither_the_acting_heir_nor_the_later_acquirer :
    let o := office during
    let d := {sale o with heir := o.context.will.testator}
    let a := AdministrationAtDisposition.continuing (duration o)
    let g := legalAcquisition o d (.movable .yes .yes .yes)
    let toDeceased := {sale o with recipient := some o.context.will.testator}
    let impossible := legalAcquisition o toDeceased (.movable .yes .yes .yes)
    (d.ownDispositionBarred a o).established false &&
    (g.protected d a o).established false &&
    (impossible.protected toDeceased a o).established false := by decide

#print axioms directive_and_phase_use_different_tests
#print axioms presumption_requires_interpreted_doubt_and_does_not_displace_gift_limits
#print axioms leap_day_cap_uses_opening_and_exact_end_of_the_last_day
#print axioms personal_exception_is_specific_to_a_proven_role_event_and_time
#print axioms own_disposition_needs_the_heirs_identified_asset_in_current_management
#print axioms protected_movable_acquisition_is_corresponding_and_transaction_bound
#print axioms register_notice_and_certificate_knowledge_paths_do_not_cure_each_other
#print axioms known_deceased_testator_can_be_neither_the_acting_heir_nor_the_later_acquirer

end GermanLegalLean.BGB.IndependentContinuingAdministration
