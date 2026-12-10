import GermanLegalLean.Statutes.BGB.BusinessManagementSideDuties

namespace GermanLegalLean.Verification.IndependentUncommissionedManagement

open GermanLegalLean GermanLegalLean.BGB
open BusinessManagementWithoutMandate
open PerformanceBreach (Occurrence)

set_option maxRecDepth 14000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def property : Ref := ⟨"Beseitigung eines Wasserschadens am Dach", "Tatsächliche Eigentümerin", "Nachbar", "Vorläufige Dachabdichtung"⟩
private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def start := event "Beginn des tatsächlich betroffenen Geschäfts" 460
private def acting : Management := ⟨property,start,720,.objectivelyForeign .yes,⟨.yes,.yes⟩,.forAnother (.found property.principal) .yes,.yes⟩
private def misunderstood := {acting with intention := .believedEntirelyOwn .yes}
private def usingOwnName := {acting with intention := .treatedAsOwn .yes}
private def specificallyMandated := {acting with authority := ⟨.no,.yes⟩}
private def measure : CourseOfConduct := ⟨property,property.subject,start,.yes,.unknown⟩
private def positive : WillReview := ⟨property,property.principal,property.subject,start.atTime,.actual .yes,.agrees⟩
private def refusal := {positive with attitude := .opposes}
private def guessed := {positive with mode := .presumed .yes .yes}
private def unexamined := {positive with mode := .unknown, attitude := .unknown}
private def noPriority : PriorityReview := .noRelevantDuty .yes
private def emergencyDuty : TimelyDuty :=
  ⟨property,property.principal,"Öffentlich gebotene konkret fällige Gefahrensicherung",
    property.subject,start.atTime,.publicInterest .yes,.yes,.yes⟩
private def maintenanceDuty := {emergencyDuty with
  legalObligation := "Genau fällige gesetzliche Unterhaltspflicht"
  kind := .statutoryMaintenance .yes}
private def noIncapacity : PersonFacts := ⟨some 32,.no,.no,.no,.no,.no⟩
private def adult : CapacityAt := ⟨property.manager,start.atTime,noIncapacity,.yes⟩
private def limited := {adult with facts.completedAge := some 16}
private def liableDamage : TakeoverDamage :=
  ⟨property,property.principal,"Tatsächlich kausal entstandener Folgeschaden",event "Eigentümerin erleidet Schaden" 570,
    .found 8900,.yes,.yes,.unknown⟩
private def expectedAmount : Nat → Guard := fun amount => .check "Belegter Folgeschaden beträgt 89 Euro" (amount == 8900)
private def severe : Rescue :=
  ⟨property,property.principal,start,"Drohender Wassereintritt bei diesem tatsächlichen Sturm",.yes,.yes,.unknown⟩
private def slight : Fault := ⟨property.manager,start,.no,.no⟩
private def grosser := {slight with grosslyNegligent := .yes}
private def applied (how : Fault) : TakeoverRescueReview := .restrictedToSeriousFault severe how .yes

theorem actual_management_requires_the_foreign_matter_and_absence_of_an_independent_mandate :
    (acting.genuine managementSource).established ∧
    (specificallyMandated.genuine managementSource).established false ∧
    ({acting with relation := .entirelyOwn .yes}.genuine managementSource).established false ∧
    unresolved ({acting with authority := ⟨.yes,.unknown⟩}.genuine managementSource) ∧
    (misunderstood.genuine managementSource).established false ∧
    (usingOwnName.knowingAppropriation).established ∧
    ({acting with intention := .treatedAsOwn .no}.knowingAppropriation).established false ∧
    ((Route.appropriation .ancillary681).applies usingOwnName .guidance677 managementSource).established false :=
  by decide +kernel

theorem actual_will_and_individually_confirmed_statutory_priority_give_different_grounds :
    (measure.owed acting .genuine positive noPriority).established ∧
    (measure.owed acting .genuine refusal noPriority).established false ∧
    (measure.owed acting .genuine guessed noPriority).established ∧
    (measure.owed acting .genuine refusal (.duty emergencyDuty)).established ∧
    (measure.owed acting .genuine refusal (.duty maintenanceDuty)).established ∧
    (measure.owed acting .genuine refusal (.duty {emergencyDuty with withoutManagementWouldNotBePerformedInTime := .no})).established false ∧
    unresolved (measure.owed acting .genuine refusal (.duty {emergencyDuty with owner := "Nicht betroffener Grundstückseigentümer"})) ∧
    unresolved (measure.owed acting .genuine {positive with appliesAt := start.atTime + 10} noPriority) :=
  by decide +kernel

theorem takeover_damage_is_bound_to_recognized_opposition_capacity_and_causation :
    (liableDamage.owed acting .genuine refusal noPriority adult (.noEmergencyRestriction .yes) expectedAmount).established ∧
    ({liableDamage with shouldHaveRecognizedOpposingWill := .no}.owed acting .genuine refusal noPriority adult
      (.noEmergencyRestriction .yes) expectedAmount).established false ∧
    (liableDamage.owed acting .genuine refusal (.duty emergencyDuty) adult (.noEmergencyRestriction .yes) expectedAmount).established false ∧
    (liableDamage.owed acting .genuine refusal noPriority limited (.noEmergencyRestriction .yes) expectedAmount).established false ∧
    unresolved (liableDamage.owed acting .genuine refusal noPriority {limited with person := property.principal}
      (.noEmergencyRestriction .yes) expectedAmount) ∧
    ({liableDamage with damage := event "Ein zeitlich vor dem Beginn liegender Schaden" 410}.owed acting .genuine refusal noPriority
      adult (.noEmergencyRestriction .yes) expectedAmount).established false :=
  by decide +kernel

theorem danger_purpose_and_severe_fault_are_separate_tests :
    (severe.privilege acting start).established ∧
    ({severe with purposeWasToAvertThisUrgentDanger := .no}.privilege acting start).established false ∧
    (severe.answersForConduct acting start slight).established false ∧
    (severe.answersForConduct acting start grosser).established ∧
    (liableDamage.owed acting .genuine refusal noPriority adult (applied slight) expectedAmount).established false ∧
    (liableDamage.owed acting .genuine refusal noPriority adult (applied grosser) expectedAmount).established :=
  by decide +kernel

theorem only_a_qualified_will_assessment_can_determine_its_contents :
    (positive.favorsTakeover acting managementSource).established ∧
    (refusal.favorsTakeover acting managementSource).established false ∧
    unresolved ({refusal with mode := .actual .unknown}.favorsTakeover acting managementSource) ∧
    unresolved ({positive with mode := .actual .disputed}.opposesTakeover acting takeoverLiabilitySource) ∧
    ({positive with mode := .actual .disputed}.opposesTakeover acting takeoverLiabilitySource).gaps.any
      (·.evidence == Evidence.disputed) :=
  by decide +kernel

private def before := event "Vor dem tatsächlich erst später begonnenen Geschäft ausgeführte andere Handlung" 400
private def allegedEarlierRescue := {severe with act := before}

theorem a_proved_emergency_act_must_belong_to_the_uncommissioned_management_phase :
    (severe.privilege acting start).established ∧
    (allegedEarlierRescue.privilege acting before).established false ∧
    (severe.privilege specificallyMandated start).established false :=
  by decide +kernel

theorem the_management_privilege_does_not_apply_to_a_proved_belief_in_exclusively_own_business :
    (misunderstood.genuine emergencySource).established false ∧
    (severe.privilege acting start).established ∧
    (severe.privilege misunderstood start).established false :=
  by decide +kernel


/-- A concrete established priority under § 679 is sufficient with the other requirements of § 677. -/
theorem an_established_statutory_duty_does_not_depend_on_the_unknown_will :
    (emergencyDuty.applies acting start property.subject).established ∧
    (measure.owed acting .genuine positive (.duty emergencyDuty)).established ∧
    (measure.owed acting .genuine refusal (.duty emergencyDuty)).established ∧
    (measure.owed acting .genuine unexamined (.duty emergencyDuty)).established ∧
    unresolved (measure.owed acting .genuine unexamined noPriority) ∧
    unresolved (liableDamage.owed acting .genuine unexamined noPriority adult
      (.noEmergencyRestriction .yes) expectedAmount) :=
  by decide +kernel

#print axioms an_established_statutory_duty_does_not_depend_on_the_unknown_will
#print axioms actual_management_requires_the_foreign_matter_and_absence_of_an_independent_mandate
#print axioms actual_will_and_individually_confirmed_statutory_priority_give_different_grounds
#print axioms takeover_damage_is_bound_to_recognized_opposition_capacity_and_causation
#print axioms danger_purpose_and_severe_fault_are_separate_tests
#print axioms only_a_qualified_will_assessment_can_determine_its_contents
#print axioms a_proved_emergency_act_must_belong_to_the_uncommissioned_management_phase

#print axioms the_management_privilege_does_not_apply_to_a_proved_belief_in_exclusively_own_business

end GermanLegalLean.Verification.IndependentUncommissionedManagement

namespace GermanLegalLean.Verification.IndependentBusinessManagementSideDuties

open GermanLegalLean GermanLegalLean.BGB
open BusinessManagementWithoutMandate
open BusinessManagementSideDuties
open PerformanceBreach (Occurrence)

set_option maxRecDepth 14500
set_option maxHeartbeats 85000000

private def operation : Ref := ⟨"Übernommene Wasserabsperrung", "Tatsächliche Eigentümerin", "Verantwortliche Nachbarin", "Absicherung der Leitung"⟩
private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def point (name : String) (time : Tick) : Point := ⟨operation,event name time⟩
private def managed : Management :=
  ⟨operation,event "Tatsächliche Übernahme der Absicherung" 510,900,.objectivelyForeign .yes,
    ⟨.yes,.yes⟩,.forAnother (.found operation.principal) .yes,.yes⟩
private def feasible : NoticeOpportunity := ⟨operation,event "Erste nachgewiesene tunliche Mitteilungsmöglichkeit" 540,.yes,.unknown⟩
private def declareTo (origin target topic : String) (atTime : Tick) : Message :=
  ⟨operation,topic,origin,target,target,event ("Mitteilung " ++ topic ++ " von " ++ origin) atTime,.yes,.yes⟩
private def disclosure := declareTo operation.manager operation.principal operation.operation 545
private def planned := point "Anschließende Pumpenbestellung" 620
private def wait : Waiting := ⟨operation,planned.event.name,event "Phase der Entscheidung über die Pumpenbestellung" 560,.yes,.unknown⟩
private def decision := declareTo operation.principal operation.manager planned.event.name 601
private def afterStartSameTick := {decision with received := event decision.received.name 620}

private def needsReport : Information := ⟨operation,"Zwischenmeldung über Wasserdruck",.neededUpdate .yes⟩
private def query := declareTo operation.principal operation.manager "Konkrete Statusauskunft" 575
private def status : Information := ⟨operation,query.contentId,.statusDemand query⟩
private def finalReport : Information := ⟨operation,"Rechenschaft über die beendete Absicherung",.completed (point "Abschluss bestätigt" 700) .unknown⟩
private def tool : AssetReceipt := ⟨point "Geräteübergabe" 529,"Wasserpumpenwerkzeug",operation.manager,.receivedForExecution .yes,.unknown⟩
private def reversal : AssetReturn := ⟨point "Rückgabe der Geräte" 735,tool.asset,operation.principal,.yes,.unknown⟩
private def cash : AssetReceipt := {tool with asset := "Konkreter Bargeldbestand K1",obtained := point "Gebundenes Bargeld erhalten" 529}
private def personal : OwnUse := ⟨cash,point "Verwendung konkreter 35 Euro für eigene Rechnung" 592,
  "Teilbetrag des Bestands K1",cash.asset,operation.manager,.found 3500,.yes,.yes,.yes,.no,.unknown,.unknown,.yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def beforeFeasible := {disclosure with received := event disclosure.received.name 535}

theorem notification_and_waiting_have_different_triggers_and_recipient_bindings :
    (feasible.fulfilled managed .genuine disclosure .yes .unknown).established ∧
    (feasible.fulfilled managed .genuine {disclosure with forParty := "Andere Person"} .yes .unknown).established false ∧
    ({wait with noDangerFromDelayForThisStep := .no}.owed managed .genuine).established false ∧
    (feasible.owed managed .genuine).established ∧
    (wait.fulfilled managed .genuine (.actual planned decision .unknown)).established ∧
    (wait.fulfilled managed .genuine (.actual planned {decision with received := event decision.received.name 621} .unknown)).established false ∧
    !(wait.fulfilled managed .genuine (.actual planned afterStartSameTick .unknown)).established ∧
    (wait.fulfilled managed .genuine (.actual planned afterStartSameTick .yes)).established :=
  by decide +kernel

theorem updates_on_request_completion_and_return_pair_their_actual_objects :
    (needsReport.owed managed .genuine).established ∧
    (status.owed managed .genuine).established ∧
    (finalReport.owed managed .genuine).established ∧
    (status.fulfilled managed .genuine (declareTo operation.manager operation.principal status.topic 585) .unknown).established ∧
    (status.fulfilled managed .genuine (declareTo operation.manager operation.principal status.topic 568) .unknown).established false ∧
    (tool.owed managed .genuine).established ∧
    (reversal.fulfilled managed .genuine tool).established ∧
    ({reversal with asset := "Anderer Gegenstand"}.fulfilled managed .genuine tool).established false :=
  by decide +kernel

theorem interest_starts_at_the_proved_use_of_the_appointed_money :
    (personal.interestOwed managed .genuine).established ∧
    personal.interestStart managed .genuine = some 592 ∧
    ({personal with concretelyUsedForOneself := .no}.interestOwed managed .genuine).established false ∧
    ({personal with use := point "Vorher anderweitig verwendetes Geld" 528}.interestOwed managed .genuine).established false :=
  by decide +kernel

private def stage := point "Spätere konkret schadensrelevante Handlung" 680
private def sixteen : CapacityAt := ⟨operation.manager,stage.event.atTime,⟨some 16,.no,.no,.no,.no,.no⟩,.yes⟩

private def differentPerson := {sixteen with person := operation.principal}

theorem limited_capacity_on_the_relevant_date_does_not_establish_tort_or_enrichment_by_itself :
    (BusinessManagementSideDuties.CapacityAt.onlyTortOrEnrichment sixteen managed .genuine stage .unknown).established ∧
    !( BusinessManagementSideDuties.CapacityAt.onlyTortOrEnrichment differentPerson managed .genuine stage .unknown).established ∧
    (BusinessManagementSideDuties.CapacityAt.responsibleOnRestrictedGround sixteen managed .genuine stage .unknown (.tort "§ 823 Abs. 1 BGB" .no)).established false ∧
    (BusinessManagementSideDuties.CapacityAt.responsibleOnRestrictedGround sixteen managed .genuine stage .unknown (.enrichment "§ 812 Abs. 1 BGB" .yes)).established ∧
    (BusinessManagementSideDuties.CapacityAt.responsibleOnRestrictedGround sixteen managed .genuine stage .unknown .other).established false :=
  by decide +kernel

theorem a_notice_proved_earlier_than_its_alleged_first_opportunity_is_disputed :
    (feasible.fulfilled managed .genuine disclosure .yes .unknown).established ∧
    unresolved (feasible.fulfilled managed .genuine beforeFeasible .yes .unknown) ∧
    (feasible.fulfilled managed .genuine beforeFeasible .yes .unknown).gaps.any (·.evidence == Evidence.disputed) :=
  by decide +kernel

theorem interest_does_not_attach_to_a_separately_received_item :
    (personal.interestOwed managed .genuine).established ∧
    ({personal with previouslyReceived := tool}.interestOwed managed .genuine).established false ∧
    unresolved ({personal with usedPortionWasPartOfThisExactMoney := .unknown}.interestOwed managed .genuine) :=
  by decide +kernel

#print axioms notification_and_waiting_have_different_triggers_and_recipient_bindings
#print axioms updates_on_request_completion_and_return_pair_their_actual_objects
#print axioms interest_starts_at_the_proved_use_of_the_appointed_money
#print axioms limited_capacity_on_the_relevant_date_does_not_establish_tort_or_enrichment_by_itself
#print axioms a_notice_proved_earlier_than_its_alleged_first_opportunity_is_disputed
#print axioms interest_does_not_attach_to_a_separately_received_item

end GermanLegalLean.Verification.IndependentBusinessManagementSideDuties

namespace GermanLegalLean.Verification.IndependentBusinessManagementRoleProbe
open GermanLegalLean GermanLegalLean.BGB
open BusinessManagementWithoutMandate

set_option maxRecDepth 9500

private def parties : Ref := ⟨"Absicherung fremder Dachterrasse", "Inhaberin", "Verantwortlicher", "Befestigung des fremden Netzes"⟩
private def baseline : Management :=
  ⟨parties,⟨"Tatsächliche Übernahme",112,.yes⟩,170,.objectivelyForeign .yes,⟨.yes,.yes⟩,.forAnother (.found parties.principal) .yes,.yes⟩
private def supposedlyForOneself := {baseline with intention := .forAnother (.found parties.manager) .yes}
private def unnamedOther := {baseline with intention := .forAnother .unknown .yes}

theorem a_known_own_addressee_conflicts_with_a_positive_claim_of_foreign_purpose :
    (baseline.genuine managementSource).established ∧
    (unnamedOther.genuine managementSource).established ∧
    !(supposedlyForOneself.genuine managementSource).established ∧
    !(supposedlyForOneself.genuine managementSource).established false ∧
    (supposedlyForOneself.genuine managementSource).gaps.any (·.evidence == Evidence.disputed) := by decide +kernel

#print axioms a_known_own_addressee_conflicts_with_a_positive_claim_of_foreign_purpose

end GermanLegalLean.Verification.IndependentBusinessManagementRoleProbe
