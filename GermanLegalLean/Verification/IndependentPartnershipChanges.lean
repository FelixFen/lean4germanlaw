import GermanLegalLean.Statutes.BGB.PartnershipChangesAndAssets

namespace GermanLegalLean.Verification.IndependentPartnershipChanges

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipMemberContributions PartnershipChangesAndAssets
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Deichwerk-GbR","Eigenständiger Deichwerk-GbR-Vertrag C7"⟩
private def foreign : Ref := ⟨"Eigenständige andere Landtechnik-GbR","Gesellschaftsvertrag D9"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Wirksamer Abschluss des Vertrags" 90,["Matthias","Noah","Esma"],"Betrieb einer gemeinsamen Restaurierungswerkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Belegter gemeinsamer Außenwille" 100,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def privateWill := {will with participationAsSociety := .no, servesOnlyRelationsAmongMembers := .yes}
private def inner := {c with actual := .found (some privateWill)}
private def prior : Members := ⟨r,180,built.founders,.yes⟩
private def rows : List ShareRow :=
  [⟨"Matthias","S1",.found (mkRat 1 2),.yes⟩,⟨"Noah","S2",.found (mkRat 1 3),.yes⟩,⟨"Esma","S3",.found (mkRat 1 6),.yes⟩]
private def stock : ShareFile := ⟨prior,rows,.yes⟩
private def actualExit : Departure := ⟨r,"Noah","S2",e "Tatsächlich wirksames Ausscheiden von Noah" 180,stock,.yes,.yes⟩
private def admission : Admission := ⟨r,"Oumar",e "Tatsächlich wirksame Aufnahme Oumar" 180,.found (mkRat 1 4),stock,.yes,.yes⟩
private def defaults : DefaultReview := .noOperativeDeviation r (.chapter .section712) 180 .yes
private def ratio (claim : Rat) : Rat → Guard := fun n => .check "Tatsächlich ausgerechnete Quote in diesem Sachverhalt" (n == claim)

theorem proportions_after_exit_and_admission_follow_the_legal_fallback_with_verified_membership_and_not_merely_forecast_events :
    (actualExit.withAccretion c defaults "Matthias" (ratio (mkRat 3 4))).established ∧
    (actualExit.withAccretion c defaults "Esma" (ratio (mkRat 1 4))).established ∧
    (actualExit.withAccretion c defaults "Noah" (fun _ => .top)).established false ∧
    (actualExit.withAccretion inner defaults "Esma" (ratio (mkRat 1 4))).established ∧
    (actualExit.withAccretion c defaults "Esma" (ratio (mkRat 1 3))).established false ∧
    (admission.withDilution c defaults "Matthias" (ratio (mkRat 3 8))).established ∧
    (admission.withDilution c defaults "Noah" (ratio (mkRat 1 4))).established ∧
    (admission.withDilution c defaults "Esma" (ratio (mkRat 1 8))).established ∧
    unresolved ({admission with assignedQuota := .unknown}.withDilution c defaults "Esma" (ratio (mkRat 1 8))) ∧
    ({admission with actualAdmissionAndAssignedNewShare := .no}.withDilution c defaults "Esma" (fun _ => .top)).established false ∧
    ({admission with incoming := "Esma"}.withDilution c defaults "Esma" (fun _ => .top)).established false :=
  by decide +kernel

private def two : Members := ⟨r,230,["Matthias","Esma"],.yes⟩
private def finalStock : ShareFile := ⟨two,[⟨"Matthias","S1",.found (mkRat 3 4),.yes⟩,⟨"Esma","S3",.found (mkRat 1 4),.yes⟩],.yes⟩
private def finalExit : Departure := ⟨r,"Esma","S3",e "Tatsächliches Ausscheiden der vorletzten Beteiligten" 230,finalStock,.yes,.yes⟩
private def stockWithoutShares := {finalStock with
  rows := [⟨"Matthias","S1",.unknown,.unknown⟩,⟨"Esma","S3",.unknown,.unknown⟩]}
private def onlyRoster := {finalExit with previous := stockWithoutShares}
private def finalDefaults : DefaultReview := .noOperativeDeviation r (.chapter .section712) 230 .yes

theorem last_surviving_member_ends_the_external_company_whereas_two_remaining_seek_reallocation :
    (actualExit.endsWithoutLiquidation c "Matthias").established false ∧
    (finalExit.endsWithoutLiquidation c "Matthias").established ∧
    (finalExit.endsWithoutLiquidation c "Esma").established false ∧
    (finalExit.endsWithoutLiquidation inner "Matthias").established false ∧
    (finalExit.withAccretion c finalDefaults "Matthias" (fun _ => .top)).established false ∧
    unresolved ({finalExit with noOtherSimultaneousChangeInMembers := .unknown}.endsWithoutLiquidation c "Matthias") :=
  by decide +kernel

private def groupEnd : TerminalDeparture :=
  ⟨r,{prior with atTime := 230},e "Rechtlich gleichzeitig verwirklichte Austritte" 230,
    [⟨"Noah",e "Ausscheiden aus eigenem Entschluss" 230,.yes⟩,⟨"Esma",e "Ausscheiden wegen Todes" 230,.yes⟩],.yes,.yes⟩
private def differentGroupTime : TerminalDeparture :=
  {groupEnd with departures := [⟨"Noah",e "Ausscheiden aus eigenem Entschluss" 224,.yes⟩,
    ⟨"Esma",e "Ausscheiden wegen Todes" 230,.yes⟩]}

theorem exact_prior_quotas_are_independent_of_the_effect_of_confirmed_individual_or_simultaneous_departures :
    (onlyRoster.endsWithoutLiquidation c "Matthias").established ∧
    (groupEnd.endsWithoutLiquidation c "Matthias").established ∧
    (differentGroupTime.endsWithoutLiquidation c "Matthias").established false ∧
    unresolved ({groupEnd with fileContainsAllLegallySimultaneousMembershipChanges := .unknown}.endsWithoutLiquidation c "Matthias") :=
  by decide +kernel

private def receivable : AssetPosition :=
  ⟨r,"Forderung auf wirksam versprochenen Sachbeitrag, Anlage Säge 5",
    e "Wirksam begründete Beitragspflicht von Matthias" 145,.contributionClaim "Matthias" .yes,.yes,.yes,.unknown,.unknown⟩
private def merelyPromised := {receivable with id := "Eigentum Säge 5", origin := .paidContribution "Matthias" .no}
private def acquiredFor := {receivable with id := "Recht am Grundstück", origin := .acquiredForCompany "Ermächtigter erwerben lässt" .yes}
private def acquiredBy := {receivable with id := "Erworbene Patentrechtslizenz", origin := .acquiredByCompany .yes}
private def debt := {receivable with id := "Offene Haftungsposition aus Werkvertrag", origin := .debtAgainstCompany "Werkunternehmer Mast" .yes}
private def stage180 : Continuance := .stillExists r 180 .yes
private def definiteEnding : Continuance := .finalDeparture finalExit.terminal "Matthias"
private def queryTime (desired : Tick) : Tick → Guard := fun n => .check "Zeitschnitt der Gesamtrechtsnachfolge" (n == desired)

theorem property_and_debt_positions_are_separate_from_promise_and_pass_at_the_effective_exit_marker :
    (receivable.withinEstate c stage180 180).established ∧
    (merelyPromised.withinEstate c stage180 180).established false ∧
    (acquiredFor.withinEstate c stage180 180).established ∧
    (acquiredBy.withinEstate c stage180 180).established ∧
    (debt.withinEstate c stage180 180).established ∧
    (debt.withinEstate inner stage180 180).established false ∧
    (finalExit.transfersEstatePosition c "Matthias" acquiredBy .yes (queryTime 230)).established ∧
    (finalExit.transfersEstatePosition c "Matthias" debt .yes (queryTime 230)).established ∧
    (finalExit.transfersEstatePosition c "Esma" debt .yes (queryTime 230)).established false ∧
    unresolved (finalExit.transfersEstatePosition c "Matthias" debt .unknown (queryTime 230)) ∧
    (finalExit.transfersEstatePosition c "Matthias" {debt with ref := foreign} .yes (queryTime 230)).established false :=
  by decide +kernel

theorem established_cessation_precludes_treating_the_transferred_position_as_the_same_companys_asset_afterwards :
    (finalExit.endsWithoutLiquidation c "Matthias").established ∧
    (finalExit.transfersEstatePosition c "Matthias" debt .yes (queryTime 230)).established ∧
    (debt.withinEstate c definiteEnding 220).established ∧
    (debt.withinEstate c definiteEnding 230).established false ∧
    (debt.withinEstate c definiteEnding 250).established false ∧
    unresolved (debt.withinEstate c .unknown 250) :=
  by decide +kernel

private def severance : PenultimateExitReview := ⟨r,"Esma",finalExit.left.name,.severance,"Bestimmte Abfindungsforderung zum Austritt",.yes⟩
private def deficit := {severance with candidate := .deficit, preciselyAssignedRightOrDuty := "Konkret bestimmter Fehlbetrag"}
private def afterLiab := {severance with candidate := .continuingLiability, preciselyAssignedRightOrDuty := "Konkret zugeordnete Altverbindlichkeit"}

theorem three_exit_rights_or_duties_apply_to_precise_positions_of_the_actually_exiting_penultimate_partner :
    (severance.appliesReferencedRule finalExit c "Matthias" .severance).established ∧
    (deficit.appliesReferencedRule finalExit c "Matthias" .deficit).established ∧
    (afterLiab.appliesReferencedRule finalExit c "Matthias" .continuingLiability).established ∧
    (severance.appliesReferencedRule finalExit c "Matthias" .deficit).established false ∧
    ({deficit with departed := "Matthias"}.appliesReferencedRule finalExit c "Matthias" .deficit).established false :=
  by decide +kernel

#print axioms proportions_after_exit_and_admission_follow_the_legal_fallback_with_verified_membership_and_not_merely_forecast_events
#print axioms last_surviving_member_ends_the_external_company_whereas_two_remaining_seek_reallocation
#print axioms exact_prior_quotas_are_independent_of_the_effect_of_confirmed_individual_or_simultaneous_departures
#print axioms property_and_debt_positions_are_separate_from_promise_and_pass_at_the_effective_exit_marker
#print axioms established_cessation_precludes_treating_the_transferred_position_as_the_same_companys_asset_afterwards
#print axioms three_exit_rights_or_duties_apply_to_precise_positions_of_the_actually_exiting_penultimate_partner

end GermanLegalLean.Verification.IndependentPartnershipChanges
