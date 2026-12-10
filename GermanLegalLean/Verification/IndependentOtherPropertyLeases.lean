import GermanLegalLean.Statutes.BGB.OtherPropertyLeases

namespace GermanLegalLean.BGB.IndependentOther578

open AvoidanceGrounds (Moment)
open LeaseContractForm (Linkage LeaseOriginReview FormRegimeReview LeaseFormReview LeaseChange
  ChangeDossier MinimumEndReview)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext LeaseKind Handover)
open ResidentialFixedTerm (Message)
open TenantConversionProtection (AccommodationScope)
open OtherPropertyLeases
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private def on (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal)
    (sec : Fin 86400 := 0) : Moment := ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩

private def tick (moment : Moment) : Tick := moment.tick?.getD 0
private def fullSeen := tick (on 2028 12 31 86399)
private def key : LeaseRef := ⟨"ETL-270","Liegenschaft und Büro Beringerplatz 71","Kreisstadt Mader","Hilfsdienst Beringer e.V."⟩

private def lease (kind : LeaseKind) (made : Moment) : LeaseContext :=
  let agreed := tick made
  ⟨key,⟨"Hauptmietvertrag ETL-270 abgeschlossen",agreed,.yes⟩,
    ⟨agreed,none,fullSeen,.yes⟩,fullSeen,kind,.yes,.yes,.yes⟩

private def parcel : Review :=
  ⟨lease .otherProperty (on 2020 4 11),fullSeen,.parcel .yes⟩

private def office : Review :=
  ⟨lease .nonResidentialRooms (on 2021 2 1),fullSeen,.nonResidentialRooms .yes⟩

private def storage : Review :=
  {office with facts := .nonResidentialRooms .no}

private def forProvider (formed : Moment) : Review :=
  let l := lease .nonResidentialRooms formed
  let provider : AccommodationScope := ⟨key,.recognizedPrivateWelfareProvider,.yes,.yes⟩
  ⟨l,fullSeen,.providerRooms provider ⟨key,l.formation,.yes⟩ .yes⟩

private def provider := forProvider (on 2019 1 1)
private def originalOld := forProvider (on 2018 12 31 86399)

private def scopedOld : LeaseContext := lease .otherProperty (on 2024 5 5)

private def changes (time : Tick) (resolved : List LeaseChange) : ChangeDossier :=
  ⟨key,time,resolved,.yes⟩

private def textDeclaration : Form.DeclarationFacts := {
  actualDocument := .no
  actualElectronicDocument := .yes
  ownQualifiedSignature := .no
  certifiedHandwrittenElectronicSignature := .no
  certifiedHandwrittenElectronicMark := .no
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }

private def onlyText : Form.Facts := {
  declarations := .bilateral textDeclaration textDeclaration
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  recordedOffer := .no
  judicialSettlement := .no }

private def form (when : Moment) (dossier : Option ChangeDossier := none) : LeaseFormReview :=
  let time := tick when
  let regime : FormRegimeReview := ⟨scopedOld,time,.yes,.parcel .yes,
    some ⟨key,scopedOld.formation,.yes⟩,dossier⟩
  ⟨regime,⟨key,time,.found ⟨(on 2024 8 1).day,(on 2028 8 1).day⟩,.yes⟩,
    .checkedContract key time onlyText .yes⟩

private def earlierScope (when : Moment) : Review := ⟨scopedOld,tick when,.parcel .yes⟩

private def declaredChange := on 2025 6 8 3600

private def genuine : LeaseChange :=
  ⟨key,⟨"Änderung der Nutzfläche N32",tick declaredChange,.yes⟩,.yes⟩

private def beginningOf2026 := on 2026 1 1 86399
private def afterTransition := on 2026 1 2

private def publicPurpose : PublicTaskTerm :=
  let l := provider.lease
  let when := on 2019 1 1
  let t := tick when
  let id := "Schriftliche Mitteilung für die feste Laufzeit A4"
  let notice : Message := ⟨key,l.formation.atTime,⟨id,t - 50,.yes⟩,key.landlord,key.tenant,
    .occurred when,some (.assessed ⟨id,key.tenant,⟨t-50,t,.yes,.yes⟩,.yes⟩)⟩
  ⟨key,l.formation.atTime,"Pflicht zur vorläufigen Unterbringung",key.landlord,.assignedByLaw .yes,
    (on 2031 12 31).day,.yes,.yes,notice,
    {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}},.yes⟩

private def openResult (g : Guard) : Bool := !g.established && !g.established false

theorem statute_extends_only_the_named_objects_and_subsections :
    (parcel.applies ⟨"554",some 1⟩).established ∧
    (parcel.applies ⟨"562d",none⟩).established ∧
    (parcel.applies ⟨"555a",some 1⟩).established false ∧
    (office.applies ⟨"552",some 1⟩).established ∧
    (office.applies ⟨"552",some 2⟩).established false ∧
    (office.applies ⟨"556c",some 2⟩).established ∧
    (office.applies ⟨"556c",some 3⟩).established false ∧
    (office.applies ⟨"569",some 1⟩).established ∧
    (storage.applies ⟨"569",some 1⟩).established false ∧
    openResult ({office with facts := .nonResidentialRooms .unknown}.applies ⟨"569",some 1⟩) := by decide

theorem provider_transition_binds_legal_origin_and_public_use_is_separate :
    (provider.applies ⟨"577",none⟩).established ∧
    (originalOld.applies ⟨"577",none⟩).established false ∧
    (office.applies ⟨"577",none⟩).established false ∧
    (provider.applies ⟨"557b",some 5⟩).established ∧
    (provider.applies ⟨"557b",some 4⟩).established false ∧
    (provider.applies ⟨"568",some 2⟩).established false ∧
    (publicPurpose.permitted provider).established ∧
    ({publicPurpose with landlordIntendsThisUseAfterTerm := .no}.permitted provider).established false ∧
    ({publicPurpose with principal := "Anderer Berechtigter"}.permitted provider).established false ∧
    (publicPurpose.permitted originalOld).established false := by decide

theorem electronic_text_can_satisfy_the_new_form_but_not_the_prior_writing_requirement :
    let onLastDay := form beginningOf2026 (some (changes (tick beginningOf2026) []))
    let newDay := form afterTransition
    (onLastDay.regime.requiredWriting).established ∧
    (onLastDay.regime.requiredText).established false ∧
    (onLastDay.deemedIndefinite).established ∧
    ((earlierScope beginningOf2026).textFormApplies onLastDay).established false ∧
    (newDay.regime.requiredText).established ∧
    (newDay.deemedIndefinite).established false ∧
    ((earlierScope afterTransition).textFormApplies newDay).established ∧
    ((earlierScope afterTransition).indefiniteForMissingText newDay).established false := by decide

theorem an_actual_same_contract_change_advances_the_text_form_switch :
    let before := on 2025 6 8 3599
    let thisDay := declaredChange
    let earlier := form before (some (changes (tick before) [genuine]))
    let onChange := form thisDay (some (changes (tick thisDay) [genuine]))
    let foreign := form thisDay (some (changes (tick thisDay) [{genuine with lease.contract := "Vermietung nebenan"}]))
    let merelyProposed := form thisDay (some (changes (tick thisDay) [{genuine with agreed.established := .no}]))
    (earlier.regime.requiredWriting).established ∧
    (onChange.regime.requiredText).established ∧
    (onChange.deemedIndefinite).established false ∧
    (foreign.regime.requiredText).established = false ∧
    (merelyProposed.regime.requiredWriting).established := by decide

theorem nonexistent_subsections_do_not_become_statutory_extensions :
    (parcel.applies ⟨"554",some 99⟩).established false ∧
    (parcel.applies ⟨"550",some 99⟩).established false ∧
    (provider.applies ⟨"577",some 99⟩).established false ∧
    (provider.applies ⟨"577",some 5⟩).established ∧
    (provider.applies ⟨"577a",some ⟨1,some 'a'⟩⟩).established ∧
    (provider.applies ⟨"559",some ⟨3,some 'a'⟩⟩).established ∧
    (provider.applies ⟨"577a",some ⟨3,some 'a'⟩⟩).established false ∧
    (parcel.applies ⟨"550",none⟩).established := by decide

theorem one_identifier_cannot_prove_the_old_contract_and_a_later_amendment :
    let colliding := {genuine with agreed.name := scopedOld.formation.name}
    let f := form declaredChange (some (changes (tick declaredChange) [colliding]))
    openResult f.regime.requiredText ∧
    f.regime.requiredText.gaps.any (·.evidence == .disputed) ∧
    openResult f.deemedIndefinite := by decide

theorem contradictory_agreed_end_does_not_support_public_task_term :
    let conflicting := {provider with
      atTime := provider.lease.formation.atTime
      lease.period.endsBefore := some (tick (on 2032 3 1))}
    let consentedEnding := {conflicting with lease.period.endsBefore := some (tick (on 2032 1 1))}
    (publicPurpose.permitted conflicting).established = false ∧
    (publicPurpose.permitted consentedEnding).established = true := by decide


theorem termination_year_runs_from_the_same_actual_handover_and_this_does_not_create_a_notice :
    let settled := form beginningOf2026 (some (changes (tick beginningOf2026) []))
    let handedOn := on 2024 9 10 3600
    let handed : PerformanceBreach.Occurrence := ⟨"Tatsächliche Überlassung B-204",tick handedOn,.yes⟩
    let endReview : MinimumEndReview := ⟨⟨key,key.thing,handed,.yes⟩,⟨handed,handedOn⟩,none⟩
    let desired := fun ending => LeaseContractForm.AssessedEnd.mk key "Ordentliche Kündigung D2"
      (.found (tick ending)) .yes
    endReview.earliestEnd settled = some (tick (on 2025 9 11)) ∧
    openResult (endReview.earlyEnd settled) ∧
    ({endReview with proposedEnd := some (desired (on 2025 9 10 86399))}.earlyEnd settled).established ∧
    ({endReview with proposedEnd := some (desired (on 2025 9 11))}.earlyEnd settled).established false := by decide

#print axioms statute_extends_only_the_named_objects_and_subsections
#print axioms provider_transition_binds_legal_origin_and_public_use_is_separate
#print axioms electronic_text_can_satisfy_the_new_form_but_not_the_prior_writing_requirement
#print axioms an_actual_same_contract_change_advances_the_text_form_switch
#print axioms nonexistent_subsections_do_not_become_statutory_extensions
#print axioms one_identifier_cannot_prove_the_old_contract_and_a_later_amendment
#print axioms contradictory_agreed_end_does_not_support_public_task_term

#print axioms termination_year_runs_from_the_same_actual_handover_and_this_does_not_create_a_notice

end GermanLegalLean.BGB.IndependentOther578
