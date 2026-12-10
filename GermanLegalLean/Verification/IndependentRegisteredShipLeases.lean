import GermanLegalLean.Statutes.BGB.RegisteredShipLeases

namespace GermanLegalLean.BGB.IndependentShips578a

open AvoidanceGrounds (Moment)
open LeaseTermEndAndRenewal (CivilOccurrence)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open RegisteredShipLeases
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

private def on (month : Month.Ordinal) (day : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2033 month day,seconds⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def atPoint (what : String) (m : Moment) : PerformanceBreach.Occurrence := ⟨what,tick m,.yes⟩
private def dated (what : String) (m : Moment) : CivilOccurrence := ⟨atPoint what m,m⟩
private def asOf := tick (on 12 18)
private def ref : LeaseRef := ⟨"Chartervertrag S102","MS Bülbül IMO8326452","Peters Schifffahrt","Kranich Marine"⟩
private def signing := atPoint "Vertragsschluss U34" (on 1 9)
private def vesselLease : LeaseContext := ⟨ref,signing,⟨tick (on 1 15),none,asOf,.yes⟩,asOf,.otherProperty,.yes,.yes,.yes⟩
private def event := dated "Übergang D5" (on 6 14 20000)
private def purchaser := "Nordlicht Hohe See"
private def transaction : Review :=
  ⟨vesselLease,⟨ref.thing,"Seeschiffsregister Emden","Abteilung Schiff E982",event.event.atTime,.yes⟩,
    ⟨ref,signing.atTime,purchaser,event,.ownershipTransfer .yes⟩⟩
private def lien := {transaction with change.kind := .encumbrance "Pfandrecht P77" .yes}
private def rent : RentPortion := ⟨ref,event.event.name,purchaser,"Teilforderung für November N11",
  tick (on 11 1),tick (on 12 1),.found (tick (on 11 6)),.yes⟩
private def assigned : Disposition := ⟨rent,atPoint "Vorausabtretung N-55" (on 4 9),ref.landlord,.yes⟩
private def knewEvent := dated "Kenntnis aus Registerauszug K4" (on 7 2 3600)
private def knew : TenantKnowledge := ⟨ref,event.event.name,ref.tenant,.learned knewEvent .yes⟩
private def act (what : String) (moment : Moment) (kind : RentActKind := .payment) : RentAct :=
  ⟨rent,atPoint what moment,ref.tenant,ref.landlord,kind,.yes⟩
private def offset : SetoffReview :=
  ⟨⟨rent,"Gegenforderung B-1",ref.tenant,ref.landlord,atPoint "Fixierter Gegenanspruch P-1" (on 5 9),
    .found (tick (on 10 16)),.yes⟩,tick (on 6 25),.yes,.yes⟩
private def unresolved (g : Guard) := !g.established && !g.established false

theorem direct_reference_and_prior_disposition_know_the_register_relationship_and_rent :
    (transaction.referenceApplies "566a").established ∧ (lien.referenceApplies "567a").established ∧
    (transaction.referenceApplies "566b").established false ∧ (transaction.referenceApplies "566c").established false ∧
    ({transaction with register.ship := "Anderes Schiff"}.referenceApplies "566a").established false ∧
    (assigned.effective transaction).established ∧
    ({assigned with rent.acquirer := "Anderer Erwerber"}.effective transaction).established false ∧
    ({assigned with rent.beginsAt := tick (on 5 1)}.effective transaction).established false ∧
    ({assigned with disposes.atTime := tick (on 6 15)}.effective transaction).established false := by decide

theorem payment_and_other_transactions_follow_the_tenants_actual_knowledge_at_the_act :
    let earlier := act "Mietzahlung P1" (on 6 25)
    let later := act "Verrechnungsvertrag R2" (on 7 5) .otherTransaction
    ((act "Vorauskasse Q35" (on 6 10)).effective transaction {knew with record := .unknown}).established ∧
    (earlier.effective transaction knew).established ∧
    (later.excluded transaction knew).established ∧
    (later.effective transaction knew).established false ∧
    unresolved (later.effective transaction {knew with record := .unknown}) ∧
    unresolved ((act "Zahlung bei offenbar gleichzeitiger Kenntnis" (on 7 2 3600)).effective transaction knew) ∧
    ({earlier with toPreviousLandlord := "Unbeteiligte Kasse"}.effective transaction knew).established false := by decide

theorem setoff_distinguishes_comparison_acquisition_and_both_maturity_dates :
    (offset.permitted transaction knew).established ∧
    ({offset with counterclaim.acquired := atPoint "Anspruch nach Kenntnis" (on 7 3)}.permitted transaction knew).established false ∧
    ({offset with counterclaim.dueAt := .found (tick (on 11 5))}.permitted transaction knew).established ∧
    ({offset with counterclaim.dueAt := .found (tick (on 11 7))}.permitted transaction knew).established false ∧
    ({offset with timeOfPaymentComparison := tick (on 7 3)}.permitted transaction knew).established false := by decide

theorem one_identifier_cannot_prove_distinct_events_for_the_same_ship :
    let rentAct := act event.event.name (on 6 25)
    let dataConflict := {knew with record := .learned {knewEvent with event.name := event.event.name} .yes}
    let disposition := {assigned with disposes.name := event.event.name}.effective transaction
    let payment := rentAct.effective transaction knew
    let uncertainKnowledge := (act "Andere Mietzahlung" (on 6 25)).effective transaction dataConflict
    let purportedExclusion := (act "Späteres Rechtsgeschäft" (on 7 5)).excluded transaction dataConflict
    let beforeTransfer := (act "Eindeutige Zahlung vor Übergang" (on 6 10)).effective transaction dataConflict
    unresolved disposition ∧ disposition.gaps.any (·.evidence == .disputed) ∧
    unresolved payment ∧ payment.gaps.any (·.evidence == .disputed) ∧
    unresolved uncertainKnowledge ∧ uncertainKnowledge.gaps.any (·.evidence == .disputed) ∧
    unresolved purportedExclusion ∧ purportedExclusion.gaps.any (·.evidence == .disputed) ∧
    beforeTransfer.established := by decide

#print axioms direct_reference_and_prior_disposition_know_the_register_relationship_and_rent
#print axioms payment_and_other_transactions_follow_the_tenants_actual_knowledge_at_the_act
#print axioms setoff_distinguishes_comparison_acquisition_and_both_maturity_dates
#print axioms one_identifier_cannot_prove_distinct_events_for_the_same_ship

end GermanLegalLean.BGB.IndependentShips578a
