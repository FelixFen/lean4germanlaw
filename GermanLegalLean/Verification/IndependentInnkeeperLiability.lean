import GermanLegalLean.Statutes.BGB.InnkeeperRemedies

namespace GermanLegalLean.Verification.IndependentInnkeeperLiability

open GermanLegalLean GermanLegalLean.BGB InnkeeperLiability
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : StayRef := ⟨"Konkret begonnener Aufenthalt 17","Hotel am Nordmarkt","Irene als Gastwirtin","Florian als Gast"⟩
private def e (s : String) (t : Tick) : Occurrence := ⟨s,t,.yes⟩
private def admitted := e "Tatsächliche Aufnahme zur Beherbergung" 120
private def left := e "Angekündigter und bestätigter tatsächlicher Auszug" 210
private def stay : Stay := ⟨r,admitted,.found (some left),288,.yes,.yes,.yes⟩
private def k : PropertyRef := ⟨r,"Konkret beschriebener grüner Rollkoffer"⟩
private def thing : Property := ⟨k,.ordinary,.yes⟩
private def inHotel : Bringing := ⟨k,e "Koffer tatsächlich in den Betrieb gebracht" 137,.withinInn .yes,.unknown,.unknown,.yes⟩
private def damaged : Damage :=
  ⟨k,"Verlust des konkreten eigenen Gepäckstücks",r.guest,e "Einbruch und Entwendung im Reisebetrieb" 171,.loss,.found 9200,.yes,.unknown,.persists .yes⟩
private def honestGuest : ExcludedCauses := ⟨k,damaged.lossId,.no,.no,.no,.no,.no⟩
private def outOfVehicle : VehicleReview := .notLeft .yes

theorem actual_commercial_admission_and_this_guests_proved_damage_suffice_with_the_bound_exclusions_absent :
    (damaged.entitlement thing stay inHotel honestGuest outOfVehicle).established ∧
    (damaged.entitlement thing {stay with actuallyAcceptedThisGuestInThatBusiness := .no}
      inHotel honestGuest outOfVehicle).established false ∧
    ({damaged with claimant := "Ein anderer Hotelgast"}.entitlement thing stay inHotel honestGuest outOfVehicle).established false ∧
    ({damaged with occurred := e "Früherer Schaden vor Einbringen" 133}.entitlement thing stay
      inHotel honestGuest outOfVehicle).established false ∧
    unresolved (damaged.entitlement thing stay inHotel {honestGuest with forceMajeureCaused := .unknown} outOfVehicle) :=
  by decide +kernel

private def chief := UndertakingActor.innkeeper r.innkeeper
private def porter := UndertakingActor.staff "Durch Einsatz als zuständig erscheinender Gepäckwart"
  r.innkeeper .yes (.apparent .yes)
private def unassigned := UndertakingActor.staff "Mitarbeiter ohne entsprechende Bestellung" r.innkeeper .yes (.neither .yes)
private def assigned := UndertakingActor.staff "Zuständig für genau diese Anweisung" r.innkeeper .yes (.assignedToTask .yes)
private def location := "Bewachte Außenstelle am Hof"
private def assignedPlace : Designation := ⟨r,location,e "Vorherige konkrete verbindliche Weisung" 121,porter,.yes,.unknown,.found none⟩
private def forOut (directive : Designation) := {inHotel with route := .designatedOutside location directive}
private def before : Bringing := ⟨k,e "Obhutsübernahme gerade dieses Koffers vor Aufnahme" 113,
  .takenAroundAdmission chief .yes (.before .yes .unknown),.unknown,.unknown,.yes⟩
private def after : Bringing := ⟨k,e "Obhutsübernahme gerade dieses Koffers nach Auszug" 220,
  .takenAroundAdmission porter .yes (.after .yes .unknown),.unknown,.unknown,.yes⟩
private def inLaterCare := {damaged with occurred := e "Verlust während zugeordneter Obhut nach Auszug" 222}

theorem distinct_introduction_routes_apply_the_concrete_staff_role_and_qualified_before_or_after_window :
    ((forOut assignedPlace).introduced thing stay).established ∧
    ((forOut {assignedPlace with instructedBy := unassigned}).introduced thing stay).established false ∧
    ((forOut {assignedPlace with timeslot := e "Erste Weisung erst nach Einbringen" 145}).introduced thing stay).established false ∧
    (before.introduced thing stay).established ∧
    (after.introduced thing stay).established ∧
    (inLaterCare.entitlement thing stay after honestGuest outOfVehicle).established ∧
    ({after with route := .takenAroundAdmission porter .yes (.after .no .unknown)}.introduced thing stay).established false ∧
    unresolved ({after with route := .takenAroundAdmission porter .yes (.after .unknown .unknown)}.introduced thing stay) :=
  by decide +kernel

private def vehicleBag : VehiclePlacement := ⟨k,damaged.lossId,"Tatsächlich abgestelltes Fahrzeug",damaged.occurred,.yes⟩

theorem each_of_the_object_and_causation_exclusions_is_independently_triggered :
    (damaged.entitlement thing stay inHotel {honestGuest with guestCaused := .yes} outOfVehicle).established false ∧
    (damaged.entitlement thing stay inHotel {honestGuest with companionOfGuestCaused := .yes} outOfVehicle).established false ∧
    (damaged.entitlement thing stay inHotel {honestGuest with personAdmittedByGuestCaused := .yes} outOfVehicle).established false ∧
    (damaged.entitlement thing stay inHotel {honestGuest with inherentNatureCaused := .yes} outOfVehicle).established false ∧
    (damaged.entitlement thing stay inHotel {honestGuest with forceMajeureCaused := .yes} outOfVehicle).established false ∧
    (damaged.entitlement {thing with kind := .vehicle} stay inHotel honestGuest outOfVehicle).established false ∧
    (damaged.entitlement {thing with kind := .livingAnimal} stay inHotel honestGuest outOfVehicle).established false ∧
    (damaged.entitlement thing stay inHotel honestGuest (.placement vehicleBag)).established false ∧
    (damaged.entitlement thing stay inHotel honestGuest (.placement {vehicleBag with propertyWasLeftInThisVehicle := .no})).established :=
  by decide +kernel

private def farLater : Damage :=
  { damaged with
    occurred := e "Viel späterer Diebstahl aus privater Wohnung nach Rückgabe" 253
    protection := .alreadyReturned k (e "Die genaue Sache wurde früher an den Gast zurückgegeben" 215) .yes .unknown }

theorem return_of_the_identified_property_can_end_protection_before_a_separate_later_theft :
    (damaged.entitlement thing stay inHotel honestGuest outOfVehicle).established ∧
    (farLater.entitlement thing stay inHotel honestGuest outOfVehicle).established false ∧
    unresolved ({farLater with protection := .unknown}.entitlement thing stay inHotel honestGuest outOfVehicle) :=
  by decide +kernel

private def purportedGeneralDesignation : Designation :=
  { assignedPlace with
    instructedBy := assigned
    timeslot := e "Nicht zugerechnete allgemeine Platzbestimmung des Gepäckwarts" 121
    generalDeterminationByInnkeeper := .found (some .no) }
private def checkoutAsDamage := {damaged with occurred := e left.name 174}
private def designationAsDamage := {damaged with occurred := e assignedPlace.timeslot.name 174}

theorem general_designation_requires_the_innkeeper_and_all_selected_actual_times_must_agree :
    ((forOut purportedGeneralDesignation).introduced thing stay).established false ∧
    ((forOut {purportedGeneralDesignation with generalDeterminationByInnkeeper := .found (some .yes)}).introduced thing stay).established ∧
    disputed (checkoutAsDamage.entitlement thing stay inHotel honestGuest outOfVehicle) ∧
    disputed (designationAsDamage.entitlement thing stay (forOut assignedPlace) honestGuest outOfVehicle) :=
  by decide +kernel


private def firstReturn := {damaged with protection := .alreadyReturned k (e "Rückgabe vor diesem erneuten Einbringen" 129) .yes .unknown}
theorem a_return_before_the_current_introduction_does_not_determine_protection_for_it :
    unresolved (firstReturn.entitlement thing stay inHotel honestGuest outOfVehicle) := by decide +kernel

#print axioms a_return_before_the_current_introduction_does_not_determine_protection_for_it
#print axioms actual_commercial_admission_and_this_guests_proved_damage_suffice_with_the_bound_exclusions_absent
#print axioms distinct_introduction_routes_apply_the_concrete_staff_role_and_qualified_before_or_after_window
#print axioms each_of_the_object_and_causation_exclusions_is_independently_triggered
#print axioms return_of_the_identified_property_can_end_protection_before_a_separate_later_theft
#print axioms general_designation_requires_the_innkeeper_and_all_selected_actual_times_must_agree

end GermanLegalLean.Verification.IndependentInnkeeperLiability


namespace GermanLegalLean.Verification.IndependentInnkeeperRemedies

open GermanLegalLean GermanLegalLean.BGB InnkeeperLiability InnkeeperRemedies
open PerformanceBreach (Occurrence)

set_option maxRecDepth 16000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : StayRef := ⟨"Tatsächliche Aufnahme, Zimmer 37","Gewerblicher Betrieb am Fluss","Rolf","Fabienne"⟩
private def e (label : String) (t : Tick) : Occurrence := ⟨label,t,.yes⟩
private def opened := e "Tatsächliche Aufnahme" 120
private def left := e "Tatsächliches Ende der Aufnahme" 227
private def s : Stay := ⟨r,opened,.found (some left),260,.yes,.yes,.yes⟩
private def property : PropertyRef := ⟨r,"Identifizierter Koffer oder zugeordnetes wertvolles Objekt"⟩
private def standard : Property := ⟨property,.ordinary,.yes⟩
private def cash := {standard with kind := .money}
private def valuables := {standard with kind := .otherValuable}
private def bring : Bringing := ⟨property,e "Tatsächlich eingebracht" 135,.withinInn .yes,.unknown,.unknown,.yes⟩
private def loss : Damage := ⟨property,"Tatsächlicher Diebstahl dieses Gegenstands",r.guest,e "Konkret beobachteter Verlust" 169,.loss,.found 610000,.yes,.unknown,.persists .yes⟩
private def exclusions : ExcludedCauses := ⟨property,loss.lossId,.no,.no,.no,.no,.no⟩
private def actor := UndertakingActor.innkeeper r.innkeeper
private def noGrounds : SpecialGrounds := ⟨.found none,.found none,.found none⟩
private def unresolvedFault := {noGrounds with attributableFault := .unknown}
private def proof (cents : Nat) : Nat → Guard := fun n => .check "Exakt geforderte Höhe der Entschädigung" (n == cents)
private def price (cents : Nat) : DailyPrice := ⟨r,e "Nachgewiesener gesetzlich maßgeblicher Beherbergungspreis für einen Tag" 149,.found cents,.yes⟩

theorem statutory_caps_multiply_the_daily_price_and_use_the_correct_floor_and_group_ceiling :
    (statutoryCap standard s (price 500) (proof 60000)).established ∧
    (statutoryCap standard s (price 2400) (proof 240000)).established ∧
    (statutoryCap standard s (price 8500) (proof 350000)).established ∧
    (statutoryCap cash s (price 8500) (proof 80000)).established ∧
    (statutoryCap valuables s (price 8500) (proof 350000)).established ∧
    (statutoryCap cash s (price 500) (proof 60000)).established ∧
    (amountOwed loss standard s bring exclusions (.notLeft .yes) noGrounds (price 2400) (proof 240000)).established ∧
    (amountOwed {loss with cents := .found 8000} cash s bring exclusions (.notLeft .yes) noGrounds (price 8500) (proof 8000)).established :=
  by decide +kernel

private def care : SafeReceipt := ⟨property,e "Tatsächlich angenommene Sonderaufbewahrung" 151,actor,.yes,.unknown,.unknown⟩
private def accepted := {noGrounds with actuallyTakenForSafekeeping := .found (some care)}
private def staffFault : InnkeeperFault := ⟨property,loss.lossId,"Konkrete verantwortliche Angestellte",.yes,.yes⟩
private def culpable := {noGrounds with attributableFault := .found (some staffFault)}
private def offer : OfferForSafekeeping :=
  ⟨property,e "Rechtlich verbindliches Angebot der tatsächlichen Wertsache" 152,r.guest,.no,.no,.no,.yes,.yes⟩
private def refusal : Refusal := ⟨offer,e "Konkret abgelehnte Aufbewahrung" 157,actor,.noRequirement .yes,.yes,.unknown,.unknown⟩
private def wronglyTurnedDown := {noGrounds with refusals := .found (some refusal)}
private def closedRequired := {refusal with container := .required (e "Erforderlicher geschlossener Umschlag verlangt" 149) .yes .no .unknown}

theorem custody_fault_and_impermissible_refusal_have_distinct_grounds_for_unbounded_damages :
    (offer.acceptanceOwed valuables s).established ∧
    (offer.acceptanceOwed standard s).established false ∧
    unresolved ({offer with guestRelationshipCoversThisOfferAtItsTime := .unknown}.acceptanceOwed valuables s) ∧
    ({offer with excessiveValueGivenRankAndSize := .yes}.acceptanceOwed valuables s).established false ∧
    (offer.mayRequireSealedContainer valuables s).established ∧
    (refusal.unlawfullyRefused valuables s bring loss).established ∧
    (closedRequired.unlawfullyRefused valuables s bring loss).established false ∧
    (amountOwed loss valuables s bring exclusions (.notLeft .yes) wronglyTurnedDown (price 8500) (proof 610000)).established ∧
    (amountOwed loss standard s bring exclusions (.notLeft .yes) accepted (price 8500) (proof 610000)).established ∧
    (amountOwed loss standard s bring exclusions (.notLeft .yes) culpable (price 8500) (proof 610000)).established ∧
    (amountOwed loss standard s bring {exclusions with inherentNatureCaused := .yes} (.notLeft .yes)
      culpable (price 8500) (proof 610000)).established false :=
  by decide +kernel

private def alert : Knowledge := ⟨property,loss.lossId,r.guest,e "Der tatsächliche Gast bemerkt den Verlust" 177,.yes,.unknown⟩
private def prompt : Report := ⟨property,loss.lossId,r.guest,r.innkeeper,e "Rechtzeitig beim Gastwirt angezeigter Verlust" 180,.yes,.yes,.yes,.unknown⟩
private def late := {prompt with reached := e "Erst verspätet nachgewiesene Anzeige" 224,promptlyAfterActualKnowledge := .no}
private def complete : NoticeReview := .noneByPromptTime .yes .yes
private def stillTime : NoticeReview := .noneByPromptTime .no .yes

theorem forfeiture_uses_actual_knowledge_and_a_complete_notice_record_with_two_statutory_exceptions :
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert (.reported prompt .unknown)).established false ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert (.reported late .yes)).established ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert stillTime).established false ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert complete).established ∧
    unresolved (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds
      {alert with reallyKnewOfPreciselyThisDamage := .unknown} complete) ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) wronglyTurnedDown alert complete).established ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) accepted alert complete).established false ∧
    (claimForfeited loss valuables s bring exclusions (.notLeft .yes) culpable alert complete).established false :=
  by decide +kernel

private def actual620 := {loss with cents := .found 62000}

theorem a_known_cap_above_the_damage_refutes_other_amounts_even_with_unknown_exception :
    (amountOwed actual620 standard s bring exclusions (.notLeft .yes) unresolvedFault (price 1200) (proof 62000)).established ∧
    (amountOwed actual620 standard s bring exclusions (.notLeft .yes) unresolvedFault (price 1200) (proof 50000)).established false :=
  by decide +kernel

theorem forfeiture_remains_open_if_potentially_prompt_reports_are_expressly_unreviewed :
    unresolved (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert (.reported late .no)) ∧
    unresolved (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert (.noneByPromptTime .yes .no)) :=
  by decide +kernel


private def lateWithAlias := {late with reached := e bring.occurred.name 224}
private def knowledgeWithAlias := {alert with learned := e bring.occurred.name 177}

theorem an_inconsistent_shared_event_cannot_establish_claim_forfeiture :
    disputed (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds alert (.reported lateWithAlias .yes)) ∧
    disputed (claimForfeited loss valuables s bring exclusions (.notLeft .yes) noGrounds knowledgeWithAlias complete) :=
  by decide +kernel


theorem the_calculated_amount_and_its_recoverability_after_notice_follow_distinct_legal_conditions :
    (amountOwed loss valuables s bring exclusions (.notLeft .yes) wronglyTurnedDown (price 8500) (proof 610000)).established ∧
    (recoverableAmount loss valuables s bring exclusions (.notLeft .yes) wronglyTurnedDown
      (price 8500) alert complete (proof 610000)).established false ∧
    unresolved (recoverableAmount loss valuables s bring exclusions (.notLeft .yes) wronglyTurnedDown
      (price 8500) alert .unknown (proof 610000)) ∧
    (recoverableAmount loss valuables s bring exclusions (.notLeft .yes) accepted (price 8500)
      {alert with reallyKnewOfPreciselyThisDamage := .unknown} .unknown (proof 610000)).established ∧
    (recoverableAmount loss standard s bring exclusions (.notLeft .yes) noGrounds (price 2400)
      alert (.reported prompt .unknown) (proof 240000)).established :=
  by decide +kernel

#print axioms the_calculated_amount_and_its_recoverability_after_notice_follow_distinct_legal_conditions
#print axioms an_inconsistent_shared_event_cannot_establish_claim_forfeiture
#print axioms statutory_caps_multiply_the_daily_price_and_use_the_correct_floor_and_group_ceiling
#print axioms custody_fault_and_impermissible_refusal_have_distinct_grounds_for_unbounded_damages
#print axioms forfeiture_uses_actual_knowledge_and_a_complete_notice_record_with_two_statutory_exceptions
#print axioms a_known_cap_above_the_damage_refutes_other_amounts_even_with_unknown_exception
#print axioms forfeiture_remains_open_if_potentially_prompt_reports_are_expressly_unreviewed

end GermanLegalLean.Verification.IndependentInnkeeperRemedies
