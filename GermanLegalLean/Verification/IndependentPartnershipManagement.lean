import GermanLegalLean.Statutes.BGB.PartnershipManagementExit

namespace GermanLegalLean.Verification.IndependentPartnershipManagement

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipMemberContributions
open PartnershipManagement PartnershipManagementExit
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 15500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Flussbank-Fahrrad-GbR","Konkret geschlossene Werkstattvereinbarung R15"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Wirksame Gründung der Werkstattgesellschaft" 90,["Alex","Emin","Luisa"],"Betrieb einer Fahrradwerkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Belegter gemeinsamer Rechtsverkehrswille" 100,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def m (time : Tick) : Members := ⟨r,time,built.founders,.yes⟩
private def dv (provision : ChapterProvision) (atTime : Tick) : DefaultReview :=
  .noOperativeDeviation r (.chapter provision) atTime .yes
private def cast (person : String) (choice : BallotChoice) (occurrence : String) (atTime : Tick) : Ballot :=
  ⟨person,.yes,choice,.found (e occurrence atTime),.yes,.unknown⟩
private def alexVote := cast "Alex" .yes "Stimmabgabe Alex zu diesem Beschluss" 155
private def eminVote := cast "Emin" .yes "Stimmabgabe Emin zu diesem Beschluss" 156
private def luisaVote := cast "Luisa" .yes "Stimmabgabe Luisa zu diesem Beschluss" 158
private def resolution : Resolution := ⟨r,"Anschaffung größerer Werkstattausrüstung",e "Tatsächliche Beschlussfassung" 160,
  m 160,[alexVote,eminVote,luisaVote],.yes⟩
private def excludedLuisa := {luisaVote with eligibleInThisDecision := .no, choice := .unknown}
private def twoInScope := {resolution with ballots := [alexVote,eminVote,excludedLuisa]}
private def absentLuisa := {resolution with ballots := [alexVote,eminVote]}
private def refusedLuisa := {resolution with ballots := [alexVote,eminVote,{luisaVote with choice := .no}]}
private def abstainsLuisa := {resolution with ballots := [alexVote,eminVote,{luisaVote with choice := .abstained}]}
private def conflictingVote := {resolution with ballots := [alexVote,
  {eminVote with expressed := .found (e "Stimmabgabe Alex zu diesem Beschluss" 156)},luisaVote]}

theorem legal_unanimity_counts_each_actual_entitled_vote_and_leaves_an_uncertain_electorate_open :
    (resolution.unanimouslyAdopted c (dv .section714 160)).established ∧
    (twoInScope.unanimouslyAdopted c (dv .section714 160)).established ∧
    unresolved (absentLuisa.unanimouslyAdopted c (dv .section714 160)) ∧
    (refusedLuisa.unanimouslyAdopted c (dv .section714 160)).established false ∧
    (abstainsLuisa.unanimouslyAdopted c (dv .section714 160)).established false ∧
    disputed (conflictingVote.unanimouslyAdopted c (dv .section714 160)) ∧
    unresolved (resolution.unanimouslyAdopted c (dv .section715 160)) :=
  by decide +kernel

private def ordinary : Transaction := ⟨r,"Sicherung beschädigter Hebebühne in der Werkstatt",180,.ordinary,.yes⟩
private def capital := {ordinary with matter := resolution.motion, kind := .extraordinary}
private def foundationBusiness := {ordinary with kind := .constitution}
private def body := ManagementAt.mk (m 180) 180 (.statutoryAll (dv .section715 180))
private def appointed : Appointment := ⟨r,e "Gesellschaftsvertragliche Bestellung der zwei Geschäftsführer" 140,
  ["Alex","Emin"],.yes,.yes,.unknown,.unknown,.unknown⟩
private def twoJoint : ManagementAt := ⟨m 180,180,.assignedSeveralInResidualDoubt appointed .yes⟩
private def twoSeparate : ManagementAt := {twoJoint with rule := .assignedIndividually appointed}

theorem ordinary_scope_and_extraordinary_authorization_are_distinct_from_the_concrete_management_roster :
    (body.statutoryMemberPower c "Luisa").established ∧
    (body.statutoryMemberDuty c "Luisa").established ∧
    (twoJoint.manager c "Luisa" managementPowerSource).established false ∧
    (twoJoint.manager c "Emin" managementPowerSource).established ∧
    (ordinary.ordinaryManagementScope twoJoint c).established ∧
    (capital.ordinaryManagementScope twoJoint c).established false ∧
    (capital.needsMembersResolution twoJoint c).established ∧
    (capital.extraordinaryResolution twoJoint c resolution .unknown).established ∧
    (capital.extraordinaryResolution twoJoint c refusedLuisa .unknown).established false ∧
    (foundationBusiness.ordinaryManagementScope twoJoint c).established false :=
  by decide +kernel

private def danger : DangerReview := ⟨r,ordinary.matter,180,.yes,.yes⟩
private def yesA : Participation := ⟨"Alex",.yes,.no,.no⟩
private def yesB : Participation := ⟨"Emin",.yes,.no,.no⟩
private def absentB : Participation := ⟨"Emin",.no,.no,.yes⟩
private def absentA : Participation := ⟨"Alex",.no,.no,.yes⟩
private def refusesB : Participation := ⟨"Emin",.no,.yes,.no⟩
private def part (rows : List Participation) : ParticipationFile := ⟨r,ordinary.matter,180,rows⟩

theorem collective_business_agreement_emergency_for_a_manager_and_emergency_for_any_member_use_distinct_requirements :
    (ordinary.jointlyAgreed twoJoint c (part [yesA,yesB]) "Alex").established ∧
    (ordinary.urgentManagerAction twoJoint c (part [yesA,absentB]) danger "Alex").established ∧
    (ordinary.urgentManagerAction twoJoint c (part [yesA,refusesB]) danger "Alex").established false ∧
    (ordinary.memberEmergencyPower twoJoint c (part [absentA,absentB]) danger "Luisa").established ∧
    (ordinary.memberEmergencyPower twoJoint c (part [yesA,absentB]) danger "Luisa").established false ∧
    (ordinary.memberEmergencyPower twoJoint c (part [absentA,absentB]) danger "Besucher").established false ∧
    unresolved (ordinary.memberEmergencyPower twoJoint c (part [absentA]) danger "Luisa") ∧
    (foundationBusiness.memberEmergencyPower twoJoint c (part [absentA,absentB]) danger "Luisa").established false :=
  by decide +kernel

private def capitalDanger := {danger with matter := capital.matter}
private def capitalParticipants := {(part [yesA,absentB]) with matter := capital.matter}

theorem urgent_internal_action_still_respects_the_constitution_and_a_required_resolution_for_an_exceptional_transaction :
    (foundationBusiness.urgentManagerAction twoJoint c (part [yesA,absentB]) danger "Alex").established false ∧
    unresolved (capital.urgentManagerAction twoJoint c capitalParticipants capitalDanger "Alex") ∧
    (capital.urgentManagerAction twoJoint c capitalParticipants capitalDanger "Alex" (.found none)).established false ∧
    (capital.urgentManagerAction twoJoint c capitalParticipants capitalDanger "Alex" (.found (some resolution))).established :=
  by decide +kernel

private def objection : Objection :=
  ⟨r,ordinary.matter,"Emin","Alex",e "Wirksame Gegenäußerung zum beabsichtigten Werkstattgeschäft" 174,.yes,.unknown⟩
private def sharedObjection := {objection with reached := e "Getrennte Äußerung auf derselben prüfbaren Zeitmarke" 180}
private def lateObjection := {objection with reached := e "Verspätete Gegenäußerung zum bereits erfolgten Geschäft" 185}
private def exclusion : EmergencyExclusion := ⟨r,"Notgeschäftsführung aller Mitglieder wird ausgeschlossen",
  e "Spezifische Ausschlussklausel im Gesellschaftsvertrag" 131,.yes⟩

theorem an_actual_timely_objection_has_its_own_role_and_scope_and_does_not_repeal_mandatory_emergency_rights :
    (objection.mustLeaveBusinessUndone ordinary twoSeparate c).established ∧
    (lateObjection.mustLeaveBusinessUndone ordinary twoSeparate c).established false ∧
    unresolved (sharedObjection.mustLeaveBusinessUndone ordinary twoSeparate c) ∧
    ({sharedObjection with beforeTheActAtSharedMarker := .yes}.mustLeaveBusinessUndone ordinary twoSeparate c).established ∧
    ({objection with madeBy := "Luisa"}.mustLeaveBusinessUndone ordinary twoSeparate c).established false ∧
    ({objection with matter := capital.matter}.mustLeaveBusinessUndone ordinary twoSeparate c).established false ∧
    (exclusion.invalid c 180).established :=
  by decide +kernel

private def cause : ImportantGround := ⟨r,.management,"Luisa","Konkreter Teilentzug R20",
  "Schwere Pflichtverletzung im festgestellten Tätigkeitsbereich",215,.grossBreach,.yes⟩
private def boardVote : Resolution := {resolution with motion := cause.forMeasure, ballots := [alexVote,eminVote]}
private def act : Deprivation := ⟨r,"Luisa",cause.forMeasure,.management,.limited "Freigabe von Projektfinanzierungen",
  boardVote,cause,e "Wirksamer Teilentzug der Geschäftsführungsbefugnis" 215,.yes,.yes,.yes,.unknown⟩
private def wrongRole := {act with role := .externalRepresentation}
private def anotherGround := {act with ground := {cause with kind := .inability}}
private def insufficient := {act with ground := {cause with materiallyQualifiesForSpecificMeasure := .no}}

theorem an_effective_deprivation_records_the_others_resolution_and_the_important_ground_for_the_precise_role :
    (act.managementRemoved c).established ∧
    (anotherGround.managementRemoved c).established ∧
    (insufficient.managementRemoved c).established false ∧
    (wrongRole.managementRemoved c).established false ∧
    ({act with ground := {cause with addressedRole := .externalRepresentation}}.managementRemoved c |> unresolved) ∧
    unresolved ({act with resolution := {boardVote with ballots := [alexVote]}}.managementRemoved c) :=
  by decide +kernel

private def ownImportant : ImportantGround := ⟨r,.management,"Luisa","R22 Kündigung",
  "Rechtlich für die Geschäftsführungskündigung ausreichende persönliche Gründe",230,.other,.yes⟩
private def resign : Resignation := ⟨r,"Luisa",ownImportant.forMeasure,.whole,
  e "Tatsächlich erklärte Niederlegung" 225,e "Wirksamer Zugang bei der Gesellschaft" 230,ownImportant,
  .yes,.yes,.no,.no,.yes,.unknown⟩
private def lost : UntimelyDamage := ⟨r,resign.noticeId,"Ersatzaufwand fehlender kurzfristiger Vertretungsorganisation",
  e "Genau durch die unzeitige Kündigung erlittener und festgestellter Schaden" 240,.yes,.unknown⟩
private def forewarned := {resign with makesNecessaryTimeToArrangeSubstitute := .yes}
private def immediateCause := {resign with preciselyThisTimingHasImportantGround := .yes}

theorem effective_resignation_and_liability_for_short_notice_distinguish_timing_waiver_actual_loss_and_cause :
    (resign.canEndManagement c (m 230)).established ∧
    (resign.operativeDespiteWaiver c (m 230)).established ∧
    (resign.permittedTiming c (m 230)).established false ∧
    (lost.owed resign c (m 230)).established ∧
    (forewarned.permittedTiming c (m 230)).established ∧
    (lost.owed forewarned c (m 230)).established false ∧
    (immediateCause.permittedTiming c (m 230)).established ∧
    ({lost with causedByTheConcreteTimingOfThisResignation := .unknown}.owed resign c (m 230) |> unresolved) :=
  by decide +kernel

#print axioms legal_unanimity_counts_each_actual_entitled_vote_and_leaves_an_uncertain_electorate_open
#print axioms ordinary_scope_and_extraordinary_authorization_are_distinct_from_the_concrete_management_roster
#print axioms collective_business_agreement_emergency_for_a_manager_and_emergency_for_any_member_use_distinct_requirements
#print axioms urgent_internal_action_still_respects_the_constitution_and_a_required_resolution_for_an_exceptional_transaction
#print axioms an_actual_timely_objection_has_its_own_role_and_scope_and_does_not_repeal_mandatory_emergency_rights
#print axioms an_effective_deprivation_records_the_others_resolution_and_the_important_ground_for_the_precise_role
#print axioms effective_resignation_and_liability_for_short_notice_distinguish_timing_waiver_actual_loss_and_cause

end GermanLegalLean.Verification.IndependentPartnershipManagement
