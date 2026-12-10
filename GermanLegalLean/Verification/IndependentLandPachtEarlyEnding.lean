import GermanLegalLean.Statutes.BGB.LandPachtEarlyEnding

namespace GermanLegalLean.BGB.IndependentLandPachtEarlyEnding

open Std.Time
open AvoidanceGrounds (Moment)
open PachtContracts (PachtRef Review LandReview)
open LandPachtUseChanges (LandMatter)
open LandPachtEarlyEnding

set_option maxRecDepth 15000
set_option maxHeartbeats 30000000

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2031 2 d,0⟩
private def pacht : PachtRef :=
  ⟨"Jahn-Flur 74", "Obstanlage Auritz mit Geräteschuppen und beiden Terrassen", "Leo Johne", "Saskia Biehl"⟩
private def review : Review := ⟨pacht,.parcel,.occurred (day 5),day 25,⟨.occurred (day 6),none,day 27,.yes⟩,.yes,.yes⟩
private def land : LandReview := ⟨pacht,day 25,.agriculture (.operatingFarmBuildings .yes) (.horticulture .yes) .yes⟩
private def farm : LandMatter := ⟨review,land,⟨pacht,"Obstflächen mit Terrassen West und Süd"⟩⟩
private def fullEnding : LandMatter := {farm with lease.interval.ended := some (day 18)}
private def endedEvenEarlier : LandMatter := {farm with lease.interval.ended := some (day 13)}
private def courtName := "Landwirtschaftsgericht Klingenberg"
private def court : AgriculturalCourt := ⟨farm.matter,courtName,.yes⟩
private def workName := "Endabrechnung über den gelagerten Obstbestand"
private def right : ExtraordinaryRight :=
  ⟨farm.matter,pacht.landlord,.occurred (day 8),"ausdrücklich beurteiltes Kündigungsrecht mit gesetzlicher Frist",
    .yes,.unknown,.yes⟩
private def extension : ChangeRecord := ⟨farm.matter,.occurred (day 12),.extension,.yes⟩
private def actualEnd : EndRecord := ⟨farm.matter,.occurred (day 18),.yes,.premature (day 27) .yes,.unknown⟩
private def partialEnd : EndRecord := {actualEnd with ended := .occurred (day 15),extent := .part "Ostgarten" .yes}
private def continuedArea : PartialContinuation := ⟨farm.matter,"Westterrassen",.occurred (day 16),.yes⟩
private def subPart : PartialContinuation :=
  ⟨farm.matter,"Kleiner obere Teil der Westterrassen",.occurred (day 20),.yes⟩

private def file (name request : String) (when : Moment) : Filing :=
  ⟨⟨farm.matter,name,courtName,.occurred when,.yes⟩,request,.yes,.yes,none⟩
private def application := file pacht.tenant workName (day 19)
private def earlierApplication := file pacht.landlord workName (day 12)
private def order : Order :=
  ⟨court,.windingUp actualEnd application workName,"Abwicklungsanordnung R91","Erstattung konkreter Lagerkosten",
    .occurred (day 21),.yes,.yes,.unknown,.unknown⟩
private def rent : Order :=
  ⟨court,.partRent continuedArea (.found 208800) "jährlich","Beschluss jährliche Pacht L20","Festsetzung der Jahrespacht",
    .occurred (day 17),.yes,.yes,.unknown,.unknown⟩
private def subsequentRent : Order :=
  {rent with
    proposed := .partRent subPart (.found 107000) "jährlich"
    identifier := "Beschluss Jahrespacht K48"
    issued := .occurred (day 21)}
private def dispute : ContentDispute :=
  ⟨court,rent.clause,{file pacht.tenant rent.clause (day 22) with alreadyIssuedOrder := some rent.identifier},
    .yes,.unknown⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem real_continuation_and_actual_entitlement_are_independent_of_a_closer_party_label :
    (right.preserved farm extension).established ∧
    (right.preserved farm {extension with kind := .modification}).established ∧
    (right.preserved farm {extension with kind := .newContract}).established false ∧
    ({right with holder := "Klaus Braun ohne Vertragsrolle"}.preserved farm extension).established false ∧
    ({right with extraordinaryWithStatutoryPeriod := .no}.preserved farm extension).established false ∧
    openGuard ({right with otherwiseStillExercisable := .unknown}.preserved farm extension) ∧
    openGuard ({right with legallyExistedAt := extension.change}.preserved farm extension) := by decide

theorem a_proper_advance_application_can_support_a_winding_up_order_after_the_actual_end :
    let earlierOrder : Order := {order with proposed := .windingUp actualEnd earlierApplication workName}
    let beforeEnd : Order := {earlierOrder with issued := .occurred (day 17)}
    (windingUpAvailable fullEnding actualEnd court earlierApplication workName).established ∧
    (earlierOrder.becomesContent fullEnding).established ∧
    (beforeEnd.becomesContent fullEnding).established false ∧
    (windingUpAvailable fullEnding {actualEnd with extent := .ordinaryWhole} court application workName).established false ∧
    (windingUpAvailable fullEnding actualEnd court (file "Erntehelferin" workName (day 12)) workName).established false ∧
    (windingUpAvailable fullEnding actualEnd {court with responsibleForThisMatter := .no} application workName).established false ∧
    openGuard (windingUpAvailable farm actualEnd court application workName) ∧
    ((windingUpAvailable farm actualEnd court application workName).gaps.any (·.evidence == .disputed)) := by decide

theorem a_rent_amount_needs_a_formed_operative_order_for_the_continued_part :
    let sameMark : Order := {rent with issued := continuedArea.continuation}
    let denied : Order := {rent with legallyBindsTheseParties := .no}
    let unconfirmed : Order := {rent with legallyBindsTheseParties := .unknown}
    (partRentAvailable farm continuedArea court).established ∧
    (partRentAvailable farm {continuedArea with legallyContinuesOnlyThisPart := .no} court).established false ∧
    (rent.bindingPartRent farm).2 = some 208800 ∧
    openGuard (sameMark.bindingPartRent farm).1 ∧
    ({sameMark with measureEventPrecedesOrderIfSharedTime := .yes}.bindingPartRent farm).2 = some 208800 ∧
    (denied.bindingPartRent farm).1.established false ∧
    openGuard (unconfirmed.bindingPartRent farm).1 ∧ (unconfirmed.bindingPartRent farm).2 = none := by decide

theorem a_content_dispute_needs_this_clause_and_this_qualified_new_procedural_step :
    (dispute.courtDecides rent farm).established ∧
    ({dispute with contestedClause := "Pacht eines fremden Obstgartens"}.courtDecides rent farm).established false ∧
    ({dispute with application := {file pacht.tenant rent.clause (day 15) with alreadyIssuedOrder := some rent.identifier}}.courtDecides rent farm).established false ∧
    ({dispute with court.responsibleForThisMatter := .no}.courtDecides rent farm).established false ∧
    openGuard ({dispute with aboutThisContractContent := .unknown}.courtDecides rent farm) := by decide

#print axioms real_continuation_and_actual_entitlement_are_independent_of_a_closer_party_label
#print axioms a_proper_advance_application_can_support_a_winding_up_order_after_the_actual_end
#print axioms a_rent_amount_needs_a_formed_operative_order_for_the_continued_part
#print axioms a_content_dispute_needs_this_clause_and_this_qualified_new_procedural_step


theorem a_later_part_termination_cannot_be_confirmed_after_the_earlier_confirmed_whole_end :
    let datedTogether : LandMatter := {farm with lease.interval.ended := some (day 15)}
    (partialEnd.qualifies fullEnding).established ∧
    openGuard (partialEnd.qualifies endedEvenEarlier) ∧
    ((partialEnd.qualifies endedEvenEarlier).gaps.any (·.evidence == .disputed)) ∧
    openGuard (windingUpAvailable endedEvenEarlier partialEnd court application workName) ∧
    openGuard (partialEnd.qualifies datedTogether) ∧
    ({partialEnd with partEndsBeforeWholeAtSharedTime := .yes}.qualifies datedTogether).established := by decide

theorem the_earliest_filing_of_an_established_party_can_precede_termination_but_not_contract_formation :
    let filedBeforeContract := file pacht.tenant workName (day 3)
    let orderOnThatFiling : Order := {order with proposed := .windingUp actualEnd filedBeforeContract workName}
    let deniedRole : Filing := {earlierApplication with filedAsPartyToThisPacht := .no}
    let openRole : Filing := {earlierApplication with filedAsPartyToThisPacht := .unknown}
    (windingUpAvailable fullEnding actualEnd court earlierApplication workName).established ∧
    (windingUpAvailable fullEnding actualEnd court filedBeforeContract workName).established false ∧
    (orderOnThatFiling.becomesContent fullEnding).established false ∧
    (windingUpAvailable fullEnding actualEnd court deniedRole workName).established false ∧
    openGuard (windingUpAvailable fullEnding actualEnd court openRole workName) := by decide

theorem a_change_and_the_preserved_right_are_bound_to_the_formed_contract :
    let beforeAgreement : ExtraordinaryRight := {right with legallyExistedAt := .occurred (day 2)}
    let premature : ChangeRecord := {extension with change := .occurred (day 3)}
    (right.preserved farm extension).established ∧
    (beforeAgreement.preserved farm extension).established false ∧
    (beforeAgreement.preserved farm premature).established false ∧
    (right.preserved farm premature).established false := by decide

theorem equal_clause_titles_do_not_substitute_another_actual_order :
    let laterDispute : ContentDispute := {dispute with application.alreadyIssuedOrder := some subsequentRent.identifier}
    (rent.bindingPartRent farm).2 = some 208800 ∧
    (subsequentRent.bindingPartRent farm).2 = some 107000 ∧
    (dispute.courtDecides rent farm).established ∧
    (dispute.courtDecides subsequentRent farm).established false ∧
    (laterDispute.courtDecides subsequentRent farm).established ∧
    (laterDispute.courtDecides rent farm).established false := by decide

#print axioms a_later_part_termination_cannot_be_confirmed_after_the_earlier_confirmed_whole_end
#print axioms the_earliest_filing_of_an_established_party_can_precede_termination_but_not_contract_formation
#print axioms a_change_and_the_preserved_right_are_bound_to_the_formed_contract
#print axioms equal_clause_titles_do_not_substitute_another_actual_order


theorem a_missing_order_reference_stays_open_while_a_known_foreign_reference_is_refuted :
    let missing : ContentDispute := {dispute with application.alreadyIssuedOrder := none}
    let foreign : ContentDispute := {dispute with application.alreadyIssuedOrder := some "Nicht zugehöriger Beschluss"}
    (dispute.courtDecides rent farm).established ∧
    openGuard (missing.courtDecides rent farm) ∧
    (foreign.courtDecides rent farm).established false := by decide

#print axioms a_missing_order_reference_stays_open_while_a_known_foreign_reference_is_refuted

end GermanLegalLean.BGB.IndependentLandPachtEarlyEnding
