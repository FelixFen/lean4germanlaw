import GermanLegalLean.Statutes.BGB.ReciprocalInheritanceContracts
import GermanLegalLean.Statutes.BGB.UnilateralInheritanceContractDispositions
import GermanLegalLean.Statutes.BGB.InheritanceContractCustody

namespace GermanLegalLean.Verification.IndependentReciprocalInheritanceAndCustody

open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractFormation (Contract Party)
open InheritanceContractDispositions (ReviewedContract Disposition)
open InheritanceContractChallenge.Examples (syntheticAttempt)
open TestamentaryDesignations (Will)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open InheritanceContractWithdrawal (Ground PersonalNotice)
open ReciprocalInheritanceContracts UnilateralInheritanceContractDispositions InheritanceContractCustody
open TestamentDelivery (DeathReport HoldingAtDeathNotice OfficialStorage CourtKnowledge OpeningRestriction)
open TestamentCustodyAndReturn (ReturnNotice)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def occurrence (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def basis := (syntheticAttempt 205 211 214 1000).matter
private def original := basis.agreement.document
private def front : InheritanceContractDispositions.Disposition := {basis.disposition with clause := "Einsetzung der Vertragspartnerin K11",kind := .heirAppointment}
private def back : InheritanceContractDispositions.Disposition := ⟨original.id,"Vertragsvermächtnis der anderen Vertragspartei K12",.second,original.second.person,
  .legacy,.contractual .yes,.yes⟩
private def both : Pair := ⟨basis.agreement,front,back⟩
private def intent (rule : DefaultRule) (e : Evidence) : Option CommonIntent := some ⟨original.id,front.clause,back.clause,rule,e⟩
private def nullity : NullDisposition := ⟨original.id,back.clause,.second,occurrence "Gerichtlicher Nichtigkeitsbefund K13" 401,.yes⟩
private def retained := "Persönlicher vertraglicher Vorbehalt K14"
private def departed : PersonalNotice := ⟨original.first.person,occurrence "Persönlicher notarieller Rücktritt K15" 420,.yes,.yes,.yes,
  {jointNotarialRecording := .yes,judicialSettlement := .no},.yes,.separatelyExamined "Persönlicher notarieller Rücktritt K15"
    original.second.person (occurrence "Zugeordneter Zugang beim konkreten anderen Teil K16" 470) .yes,.yes⟩
private def exercise : EffectiveWithdrawal := ⟨⟨basis.agreement,.first,.singleDisposition front,470,.yes⟩,
  ⟨original.id,retained,.yes⟩,departed⟩
private def will (author documentName : String) (age : Tick) : Will :=
  ⟨⟨original.caseId,"Unabhängige Prüfung mehrerer Verfügungen",original.asOf,.yes⟩,documentName,author,Observed.at age⟩
private def survived : Survivor := ⟨.first,original.second.person,occurrence "Tod der anderen Vertragspartei K17" 650,.yes,retained,.yes⟩
private def disclaimer : Disclaimer := ⟨original.id,back.clause,original.second.person,original.first.person,
  occurrence "Wirksame Ausschlagung der zugeordneten Zuwendung K19" 690,.yes,.yes⟩
private def terminating : SurvivorTestament := ⟨will original.first.person "Eigenes Aufhebungstestament K22" 705,"Letztwillige Aufhebung K23",
  front.clause,.yes,.yes⟩
private def differentParty : Party := {original.second with
  person := "Tatsächlich andere Vertragspartei desselben Fallordners"
  contribution := .personally "Tatsächlich andere Vertragspartei desselben Fallordners" .yes
  actorCapacity := {original.second.actorCapacity with
    person := "Tatsächlich andere Vertragspartei desselben Fallordners"
    atConclusion := 210}}
private def collidedDeed : Contract := {original with
  first := {original.first with actorCapacity.atConclusion := 210}
  second := differentParty
  concluded := occurrence "Unabhängige Beurkundung eines anderen Vertrags K25" 210}
private def differentPair : Pair := ⟨.legallyAssessed collidedDeed .yes,front,{back with declarant := differentParty.person}⟩

private def unilateral : UnilateralClause := ⟨basis.agreement,
  {front with clause := "Einseitige Vollstreckerbestellung K24", mode := .unilateral,kind := .other},.yes,.yes⟩
private def fully := EntireCancellation.byReciprocalWithdrawal exercise both (intent .extentOfWithdrawal .no)
private def intends (e : Evidence) : RetainedIntent := ⟨original.id,unilateral.clause.clause,original.first.person,470,e⟩
private def fullNotice := EntireCancellation.byEntireWithdrawal {exercise.caseInfo with target := .entireContract}
  departed (.retained exercise.reservation)

private def instrument : Instrument := ⟨basis.agreement,"Tatsächlich amtlich verwahrte Vertragsurschrift K26",.yes⟩
private def opening : OpeningFile := ⟨instrument,.first,
  ⟨will original.first.person original.id original.concluded.atTime,instrument.original,"Konkretes Nachlassgericht K27",.yes,.yes⟩⟩
private def death : DeathReport := ⟨original.first.person,occurrence "Belegter Erbfall der ersten Partei K28" 812,.yes⟩
private def storage : Custody := ⟨instrument,"Konkrete amtliche Verwahrstelle",.officially .yes,
  occurrence "Festgestellte Aufnahme in die amtliche Verwahrung K29" 300,.yes⟩
private def notary : Custody := {storage with authority := "Konkrete Notarin K30",kind := .notarially .yes}
private def holder : HoldingAtDeathNotice := ⟨"Konkreter Privatbesitzer K31",original.id,instrument.original,
  occurrence "Nachricht über den Tod K32" 820,occurrence "Privater Besitzer erlangt Besitz K33" 827,.yes,.yes,.no⟩
private def storingAgency : OfficialStorage := ⟨"Landesverwahrstelle K34",.administrativeAuthority .yes,original.id,instrument.original,
  occurrence "Belegte amtliche Aufbewahrung K35" 303,.yes⟩
private def court : CourtKnowledge := ⟨opening.dossier.probateCourt,original.id,instrument.original,
  occurrence "Kenntnis des zuständigen Nachlassgerichts K36" 829,.yes⟩
private def prohibition : OpeningRestriction := ⟨original.id,original.first.person,"Anordnung pünktlicher Eröffnung K37",.yes,.neverOpen .yes⟩
private def returnTime : Tick := 720
private def release := occurrence "Gemeinsame Aushändigung K39" returnTime
private def returnOf (c : Custody) : JointReturn :=
  ⟨⟨c,.deathDispositionsOnly .yes,⟨original.first.person,returnTime,.yes,none⟩,⟨original.second.person,returnTime,.yes,none⟩,
    returnTime,.yes⟩,c.authority,c.instrument.original,release,
   ⟨original.first.person,release.name,.personally original.first.person .yes,.yes,.yes⟩,
   ⟨original.second.person,release.name,.personally original.second.person .yes,.yes,.yes⟩,.yes⟩
private def officialReturn := returnOf storage
private def notarialReturn := returnOf notary
private def failedNotice : ReturnNotice := ⟨notary.authority,instrument.original,release.name,.no,.no,.no⟩

set_option maxRecDepth 26000
set_option maxHeartbeats 84000000

theorem rules_for_nullity_and_reserved_withdrawal_need_two_contractual_clauses_and_the_correct_common_intent :
    (nullity.affectsWhole both (intent .consequenceOfNullity .no)).established ∧
    (nullity.affectsWhole {both with second.mode := .unilateral} (intent .consequenceOfNullity .no)).established false ∧
    (nullity.affectsWhole both (intent .consequenceOfNullity .yes)).established false ∧
    unresolved (nullity.affectsWhole both (intent .extentOfWithdrawal .no)) ∧
    (exercise.cancelsWhole both (intent .extentOfWithdrawal .no)).established ∧
    (exercise.cancelsWhole both (intent .extentOfWithdrawal .yes)).established false := by decide +kernel

theorem another_deed_and_other_counterparty_do_not_inherit_a_withdrawal_from_a_reused_contract_label :
    differentPair.contract.document.second.person ≠ original.second.person ∧
    differentPair.contract.document.concluded.atTime ≠ original.concluded.atTime ∧
    (differentPair.bound "unabhängiges Grundmodell").established ∧
    (exercise.cancelsWhole differentPair (intent .extentOfWithdrawal .no)).established false := by decide +kernel

theorem same_people_at_the_same_time_still_need_the_actual_formation_event :
    let otherDocument := {original with concluded.name := "Andere gleichzeitige Errichtung in separater Akte K45"}
    let adjacent := {both with contract := .legallyAssessed otherDocument .yes}
    (adjacent.bound "In sich zulässige andere Beurkundung").established ∧
    (exercise.cancelsWhole adjacent (intent .extentOfWithdrawal .no)).established false ∧
    (exercise.cancelsWhole both (intent .extentOfWithdrawal .no)).established := by decide +kernel

theorem the_survivors_own_cancellation_does_not_depend_on_the_common_intent_about_expiry :
    (survived.rightExpired both (intent .expiryAtDeath .no)).established ∧
    (survived.rightExpired both (intent .expiryAtDeath .yes)).established false ∧
    (disclaimer.permitsOwnCancellation survived both).established ∧
    (terminating.cancels disclaimer survived both).established ∧
    (terminating.cancels {disclaimer with receivedClause := "Andere Zuwendung im selben Vertrag"} survived both).established false ∧
    ( {terminating with cancelledClause := back.clause}.cancels disclaimer survived both).established false ∧
    ( {terminating with document := will original.first.person terminating.document.id 672}.cancels disclaimer survived both).established false :=
  by decide +kernel

theorem lapse_depends_on_the_whole_cancellation_and_the_individual_testators_intent :
    unilateral.permitted.established ∧
    (unilateral.lapses fully (some (intends .no))).established ∧
    (unilateral.lapses fullNotice (some (intends .no))).established ∧
    (unilateral.lapses fully (some (intends .yes))).established false ∧
    unresolved (unilateral.lapses fully (some {intends .no with person := original.second.person})) ∧
    unresolved (unilateral.lapses fully (some {intends .no with assessedAtThisCancellation := 488})) ∧
    (unilateral.lapses (.byReciprocalWithdrawal exercise both (intent .extentOfWithdrawal .yes)) (some (intends .no))).established false ∧
    ( {unilateral with clause := front}.permitted).established false := by decide +kernel

theorem actual_return_requires_all_parties_living_and_possession_has_its_own_legal_routes :
    (opening.deliveryDuty holder death).established ∧
    (opening.authorityDuty storingAgency death).established ∧
    (opening.courtDuty storingAgency death court).established ∧
    (opening.openingProhibitionVoid prohibition).established ∧
    (opening.deliveryDuty {holder with knewOfThisTestatorsDeath := .no} death).established false ∧
    (opening.courtDuty storingAgency death {court with court := "Fremdes Gericht"}).established false ∧
    officialReturn.deemedRevocation.established ∧ notarialReturn.deemedRevocation.established ∧
    (notarialReturn.noticeDocumented failedNotice).established false ∧ notarialReturn.notaryRegistryDuty.established ∧
    ( {officialReturn with eligibility.contents := .containsInterVivosClause "Belegte lebzeitige Verpflichtung" .yes}.deemedRevocation).established false ∧
    ( {officialReturn with second.appearance := .personally "Nicht vertragsbeteiligte Person" .yes}.deemedRevocation).established false ∧
    ( {officialReturn with
      eligibility.firstLife := {officialReturn.eligibility.firstLife with
        death := some (occurrence "Belegter Tod vor der Rückgabe K42" 710)
        aliveWhenAssessed := .no}}.deemedRevocation).established false := by decide +kernel

theorem the_later_storage_act_disputes_the_earlier_formation_identifier_for_actual_return :
    let coinciding := {storage with admission.name := original.concluded.name}
    let returned := returnOf coinciding
    original.concluded.atTime < coinciding.admission.atTime ∧
    unresolved returned.deemedRevocation ∧ disputed returned.eligibility.custody.identified := by decide +kernel

theorem a_later_death_disputes_the_earlier_formation_identifier_for_all_delivery_routes :
    let aliasedDeath := {death with death.name := original.concluded.name}
    let stored : NotarialPossession := ⟨notary,aliasedDeath.death.name,aliasedDeath.death.atTime,.yes⟩
    original.concluded.atTime < aliasedDeath.death.atTime ∧
    unresolved (opening.deliveryDuty holder aliasedDeath) ∧ disputed (opening.deliveryDuty holder aliasedDeath) ∧
    unresolved (opening.authorityDuty storingAgency aliasedDeath) ∧ disputed (opening.authorityDuty storingAgency aliasedDeath) ∧
    unresolved (opening.courtDuty storingAgency aliasedDeath court) ∧ disputed (opening.courtDuty storingAgency aliasedDeath court) ∧
    unresolved (opening.notaryDeliveryDuty stored aliasedDeath) ∧ disputed (opening.notaryDeliveryDuty stored aliasedDeath) := by decide +kernel

#print axioms rules_for_nullity_and_reserved_withdrawal_need_two_contractual_clauses_and_the_correct_common_intent
#print axioms another_deed_and_other_counterparty_do_not_inherit_a_withdrawal_from_a_reused_contract_label
#print axioms same_people_at_the_same_time_still_need_the_actual_formation_event
#print axioms the_survivors_own_cancellation_does_not_depend_on_the_common_intent_about_expiry
#print axioms lapse_depends_on_the_whole_cancellation_and_the_individual_testators_intent
#print axioms actual_return_requires_all_parties_living_and_possession_has_its_own_legal_routes
#print axioms the_later_storage_act_disputes_the_earlier_formation_identifier_for_actual_return
#print axioms a_later_death_disputes_the_earlier_formation_identifier_for_all_delivery_routes

end GermanLegalLean.Verification.IndependentReciprocalInheritanceAndCustody
