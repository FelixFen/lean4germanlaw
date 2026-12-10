import GermanLegalLean.Statutes.BGB.PartnershipRegistration

namespace GermanLegalLean.Verification.IndependentPartnershipRegistration

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipRegistration
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Time

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Konkrete GbR in der Registerakte", "Gesellschaftsvertrag der GbR"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def formed : Formation := ⟨r,e "Vertrag rechtlich geschlossen" 110,["Tanja","Kurt","Leona"],"Gemeinsam organisierter Betrieb",300,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Tatsächlich belegter gemeinsamer Teilnahmewille" 114,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formed,.found (some will),.found none⟩
private def s : Location := ⟨"Köln",.germany⟩
private def lyon : Location := ⟨"Lyon",.other "Frankreich"⟩
private def brussels : Location := ⟨"Brüssel",.other "Belgien"⟩
private def oslo : Location := ⟨"Oslo",.other "Norwegen"⟩
private def filing : Filing := ⟨r,"Konkret wirksam zugeordnete Anmeldung", "Registergericht Köln",180,
  .found (some (e "Tatsächlicher Zugang der eingereichten Anmeldung" 180))⟩
private def court : CourtDistrict := ⟨r,filing.identity,filing.court,s,.yes,.yes,.no⟩
private def unregistered : RegisterReview := .notEntered r .society 180 .yes
private def seats : SeatReview := ⟨.found ⟨r,s,180,.yes⟩,.found none,unregistered⟩
private def addressed : StreetAddress := ⟨"Rue synthétique 20",brussels,.yes,.yes⟩
private def entries : Members := ⟨r,180,formed.founders,.yes⟩
private def info (fn ln : String) (dob : Deadlines.Date) : NaturalPartnerFields := ⟨ln,fn,.found dob,s,.yes⟩
private def first := info "Tanja" "Pohl" ⟨1989,10,12,by decide⟩
private def second := info "Kurt" "Mann" ⟨1976,2,2,by decide⟩
private def third := info "Leona" "Sauer" ⟨1993,7,9,by decide⟩
private def votes (person : String) : AuthorityRow := ⟨person,"Gemeinsam mit einem weiteren Gesellschafter",.yes⟩
private def records : Disclosure := ⟨r,filing.identity,.found "Werkstatt-GbR",.found s,.found addressed,
  entries,[⟨"Tanja",.naturalPerson first⟩,⟨"Kurt",.naturalPerson second⟩,⟨"Leona",.naturalPerson third⟩],
  formed.founders.map votes,.yes⟩
private def properDisclosures (d : Disclosure) : Guard := d.completeOrdinaryFiling filing c seats

theorem the_register_details_and_the_ordinary_filing_are_distinct_from_the_facts_about_the_address :
    (court.forFiling filing c seats).established ∧
    (properDisclosures records).established ∧
    (properDisclosures {records with address := .found {addressed with place := oslo, countryWasEuMemberAtFiling := .no}}).established false ∧
    unresolved (properDisclosures {records with address := .found {addressed with place := oslo, countryWasEuMemberAtFiling := .unknown}}) ∧
    (properDisclosures {records with powers := []}).established false ∧
    (properDisclosures {records with assuranceNoPriorCommercialOrPartnershipRegistration := .no}).established false :=
  by decide +kernel

private def missingBirthDate := {first with dateOfBirth := .unknown}

theorem the_calendar_date_and_the_identity_of_the_natural_person_require_distinct_evidence :
    first.complete.established ∧
    unresolved missingBirthDate.complete ∧
    disputed ({first with dateOfBirth := .disputed}.complete) ∧
    ({first with identifiedAsThisNaturalPerson := .no}.complete).established false ∧
    PlainDate.ofYearMonthDay? 2000 2 31 = none :=
  by decide +kernel

private def improperlyRequiredFields : EntityPartnerFields :=
  ⟨"Technik Gesellschaft A","Registrierter Rechtsträger",s,.legallyRequired "Zuständiges Gesellschaftsregister" "" .yes,.yes⟩
private def legallyNoRegister := {improperlyRequiredFields with registeredAs := .notPrescribed .yes}

theorem each_entity_field_is_bound_to_its_own_existence_and_registration_review :
    improperlyRequiredFields.complete.established false ∧
    legallyNoRegister.complete.established ∧
    unresolved ({legallyNoRegister with registeredAs := .unknown}.complete) :=
  by decide +kernel

private def foreignFiling := {filing with court := "Örtliches Gericht in Lyon"}
private def foreignDistrict := {court with
  court := foreignFiling.court
  localSeat := lyon
  courtLegallyKeepsThisRegisterForDistrict := .unknown
  initialApplicationForDifferingSeatRequiresSeparateReview := .unknown}
private def proposedGermanSeat : AgreedLocation := ⟨r,s,e "Vorgesehene inländische Sitzvereinbarung" 140,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def foreignAdministration : ManagementLocation := ⟨r,lyon,180,.yes⟩
private def foreignCase : SeatReview := ⟨.found foreignAdministration,.found (some proposedGermanSeat),unregistered⟩

theorem a_foreign_place_of_management_does_not_establish_a_local_society_register_tribunal :
    unresolved (foreignDistrict.forFiling foreignFiling c foreignCase) ∧
    ({foreignDistrict with courtLegallyKeepsThisRegisterForDistrict := .no}.forFiling foreignFiling c foreignCase).established false ∧
    unresolved ({foreignDistrict with initialApplicationForDifferingSeatRequiresSeparateReview := .yes}.forFiling foreignFiling c foreignCase) :=
  by decide +kernel

private def registration : Registration :=
  ⟨r,.society,filing.court,"GsR D54",e "Rechtlich bestätigte Eintragung" 140,.yes,.found 300,.yes,.yes,.unknown⟩
private def alreadyRegistered : RegisterReview := .entered registration
private def participation (who label : String) (whenAt : Tick) : FilingParticipation :=
  ⟨r,filing.identity,who,e label whenAt,.yes,.unknown⟩
private def participations : List FilingParticipation :=
  [participation "Tanja" "Unterschrift Tanja" 160,participation "Kurt" "Unterschrift Kurt" 161,
    participation "Leona" "Unterschrift Leona" 170]
private def all := (⟨entries,participations,.yes,.found [],.unknown⟩ : FilingActors)
private def conflictingParticipations :=
  {all with participants := [participation "Tanja" "Einmaliger nachgewiesener Beurkundungsvorgang" 160,
    participation "Kurt" "Einmaliger nachgewiesener Beurkundungsvorgang" 161,participation "Leona" "Unterschrift Leona" 170]}
private def changeAddress : Change :=
  ⟨r,e "Tatsächlich wirksam geänderte Anschrift" 150,.address "Straße Alt 7" "Straße Neu 11",.yes⟩
private def changeName : Change :=
  ⟨r,e "Tatsächliche Namensänderung" 149,.companyName "Alt-GbR" "Neue GbR",.yes⟩
private def newAddress : FilingReason := .changes ⟨[changeAddress],.yes⟩
private def both : FilingReason := .changes ⟨[changeAddress,changeName],.yes⟩
private def companyActor := {all with participants := [participation r.company "Tatsächlich für die Gesellschaft abgegebene Erklärung" 172]}

theorem the_only_address_exception_is_not_a_substitute_for_the_all_partner_rule_on_combined_changes :
    (companyActor.companyFilesAddress filing c newAddress alreadyRegistered).established ∧
    (companyActor.companyFilesAddress filing c both alreadyRegistered).established false ∧
    (all.membersFile filing c both alreadyRegistered).established ∧
    (all.membersFile filing c newAddress alreadyRegistered).established false :=
  by decide +kernel

private def jointParticipation :=
  {conflictingParticipations with participants := [
    participation "Tanja" "Einmaliger nachgewiesener Beurkundungsvorgang" 160,
    participation "Kurt" "Einmaliger nachgewiesener Beurkundungsvorgang" 160,
    participation "Leona" "Unterschrift Leona" 170]}

theorem several_partners_may_join_in_the_same_actual_event_but_cannot_date_it_differently :
    (all.membersFile filing c .initial unregistered).established ∧
    (jointParticipation.membersFile filing c .initial unregistered).established ∧
    disputed (conflictingParticipations.membersFile filing c .initial unregistered) :=
  by decide +kernel

private def alice : Change := ⟨r,e "Tod des ausgeschiedenen Mitglieds A" 151,.departure "Mitglied A" .yes,.yes⟩
private def bruno : Change := ⟨r,e "Tod des ausgeschiedenen Mitglieds B" 153,.departure "Mitglied B" .yes,.yes⟩
private def dispensationA : Dispensation :=
  ⟨filing.court,e "Registergericht verzichtet konkret auf Mitwirkung der Erbin A" 190,.yes⟩
private def aDeath : DeathFilingReview :=
  ⟨r,"Mitglied A",filing.identity,["Erbin A"],.yes,.yes,.no,.found (some dispensationA)⟩
private def bDeath : DeathFilingReview :=
  ⟨r,"Mitglied B",filing.identity,["Erbe B"],.yes,.no,.no,.found none⟩
private def reviewingOnlyA := {all with deaths := .found [aDeath]}
private def reviewingBoth := {all with
  deaths := .found [aDeath,bDeath]
  participants := participations ++ [participation "Erbe B" "Mitwirkung des Erben des Mitglieds B" 176]}
private def singleDeath : FilingReason := .changes ⟨[alice],.yes⟩
private def twoDeaths : FilingReason := .changes ⟨[alice,bruno],.yes⟩

theorem each_departure_by_death_needs_its_own_heirs_and_special_obstacle_review :
    (reviewingOnlyA.membersFile filing c singleDeath alreadyRegistered).established ∧
    unresolved (reviewingOnlyA.membersFile filing c twoDeaths alreadyRegistered) ∧
    (reviewingBoth.membersFile filing c twoDeaths alreadyRegistered).established ∧
    ({reviewingBoth with participants := participations}.membersFile filing c twoDeaths alreadyRegistered).established false :=
  by decide +kernel

private def changedSameId := {changeName with happened := e registration.entered.name 149}

theorem incompatible_times_for_exactly_one_registration_event_preclude_the_change_duty :
    (changeName.mustRegister c alreadyRegistered).established ∧
    disputed (changedSameId.mustRegister c alreadyRegistered) :=
  by decide +kernel


private def noActualDispensation := {reviewingOnlyA with deaths := .found [{aDeath with courtDispensation := .unknown}]}
private def refusal := {reviewingOnlyA with deaths := .found [{aDeath with courtDispensation := .found none}]}
private def continuedInAllHisHeirs := {reviewingOnlyA with deaths := .found [{aDeath with continuesWithAllHeirs := .yes}]}

theorem potential_omission_of_heirs_and_actual_exercise_of_tribunal_discretion_have_distinct_evidence :
    (noActualDispensation.heirsMayBeOmitted filing c singleDeath alreadyRegistered "Mitglied A").established ∧
    unresolved (noActualDispensation.membersFile filing c singleDeath alreadyRegistered) ∧
    (refusal.membersFile filing c singleDeath alreadyRegistered).established false ∧
    (continuedInAllHisHeirs.heirsMayBeOmitted filing c singleDeath alreadyRegistered "Mitglied A").established false :=
  by decide +kernel

private def ordinaryDeparture : Change := ⟨r,e "Lebender Gesellschafter scheidet wirksam aus" 152,.departure "Mitglied D" .no,.yes⟩
private def reasons : FilingReason := .changes ⟨[ordinaryDeparture],.yes⟩
private def dDepartureReview : DepartureFilingReview := ⟨r,filing.identity,"Mitglied D",.yes⟩
private def missingRequiredOwnAct := {all with livingDepartures := .found [dDepartureReview]}
private def ownAct := {missingRequiredOwnAct with participants := participations ++
  [participation "Mitglied D" "Anmeldeerklärung des bereits ausgeschiedenen Mitglieds" 173]}
private def notRequired := {all with livingDepartures := .found [{dDepartureReview with ownParticipationStillLegallyRequired := .no}]}

theorem the_concrete_living_former_partners_own_filing_act_remains_a_question_distinct_from_the_current_members :
    unresolved (all.membersFile filing c reasons alreadyRegistered) ∧
    (missingRequiredOwnAct.membersFile filing c reasons alreadyRegistered).established false ∧
    (ownAct.membersFile filing c reasons alreadyRegistered).established ∧
    (notRequired.membersFile filing c reasons alreadyRegistered).established :=
  by decide +kernel

private def dispensationContact :=
  {dispensationA with granted := e alice.happened.name 190}
private def deathContact :=
  {reviewingOnlyA with deaths := .found [{aDeath with courtDispensation := .found (some dispensationContact)}]}
private def inconsistentSecondDispensation := {dispensationA with granted := e dispensationA.granted.name 193}
private def bDeathAlsoDispensed : DeathFilingReview :=
  {bDeath with
    specialObstaclesToTheirInvolvement := .yes
    courtDispensation := .found (some inconsistentSecondDispensation)}
private def incorrectlyCombined := {all with deaths := .found [aDeath,bDeathAlsoDispensed]}

theorem precise_positive_times_of_death_and_judicial_dispensation_must_agree_per_event :
    disputed (deathContact.membersFile filing c singleDeath alreadyRegistered) ∧
    disputed (incorrectlyCombined.membersFile filing c twoDeaths alreadyRegistered) :=
  by decide +kernel

#print axioms potential_omission_of_heirs_and_actual_exercise_of_tribunal_discretion_have_distinct_evidence
#print axioms the_concrete_living_former_partners_own_filing_act_remains_a_question_distinct_from_the_current_members
#print axioms precise_positive_times_of_death_and_judicial_dispensation_must_agree_per_event

#print axioms the_register_details_and_the_ordinary_filing_are_distinct_from_the_facts_about_the_address
#print axioms the_calendar_date_and_the_identity_of_the_natural_person_require_distinct_evidence
#print axioms each_entity_field_is_bound_to_its_own_existence_and_registration_review
#print axioms a_foreign_place_of_management_does_not_establish_a_local_society_register_tribunal
#print axioms the_only_address_exception_is_not_a_substitute_for_the_all_partner_rule_on_combined_changes
#print axioms several_partners_may_join_in_the_same_actual_event_but_cannot_date_it_differently
#print axioms each_departure_by_death_needs_its_own_heirs_and_special_obstacle_review
#print axioms incompatible_times_for_exactly_one_registration_event_preclude_the_change_duty

end GermanLegalLean.Verification.IndependentPartnershipRegistration
