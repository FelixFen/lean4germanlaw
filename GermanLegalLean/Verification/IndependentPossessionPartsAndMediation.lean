import GermanLegalLean.Statutes.BGB.PossessionMediation

namespace GermanLegalLean.BGB.IndependentPossessionPartsAndMediation

open Std.Time
open AvoidanceGrounds (Moment Observation)
open Possession
open PossessionPartsAndPursuit
open PossessionMediation
open ClaimReleaseAndAssignment (Assignment PartRef)

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

private def atDay (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2028 5 d,second⟩
private def observed (time : Moment) : Observation := .occurred time
private def stamp (time : Moment) : Tick := time.tick?.getD 0
private def openQuestion (g : Guard) : Bool := !g.established && !g.established false
private def held (rows : List (Branch String)) (id : String) (positive : Bool := true) : Bool :=
  rows.any (fun f => f.id == id && f.guard.established positive)
private def openFinding (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun f => f.id == id && openQuestion f.guard)

private def entire : Thing := ⟨"Gebäude R8",.land⟩
private def part : Thing := ⟨"Nordzimmer R8-B",.other⟩
private def parcel : Thing := ⟨"Obstwiese T4",.land⟩
private def box : Thing := ⟨"Werkzeugkoffer W19",.movable⟩
private def partialRoom : PartialPossession :=
  ⟨entire,part,"Roberto",atDay 11 36200,"durch abschließbare Tür abgetrennt",.yes,.yes⟩

private def incidentAt (object : Thing) (possessor attacker : String)
    (kind : InterferenceKind := .deprivation) : Interference :=
  ⟨object,possessor,attacker,atDay 23,observed (atDay 11 36200),kind,.yes,.no,.no,.yes⟩

private def protectionFor (i : Interference) : ProtectionFacts :=
  { incident := i
    opponentStillPossesses := .yes
    disturbancePersists := .yes
    furtherDisturbancesFeared := .yes
    ownPriorPossession := {defectRelation := .currentOpponent,faultyAgainstThisPerson := .no} }

private def restoration : ProtectionFacts :=
  protectionFor (incidentAt part partialRoom.holder "Elio")

private def ongoingClaim (facts : ProtectionFacts) (application := "Antrag R61")
    (remedy : Remedy := .restitution) : ExtinctionFacts :=
  ⟨facts,remedy,application,.ordinary .yes,[],.yes,[],.yes⟩

theorem part_possession_protects_only_the_proved_person_space_and_incident :
    let noPhysicalBoundary := {partialRoom with spatiallyBoundedPartOfThisThing := .no}
    let differentTime := {partialRoom with examinedAt := atDay 11 36201}
    let wrongActor := {restoration with incident.holder := "Andere Person"}
    (partialRoom.remedy restoration .restitution).supported &&
    (partialRoom.persisting (ongoingClaim restoration)).supported &&
    noPhysicalBoundary.scopeRule.guard.established false &&
    (noPhysicalBoundary.remedy restoration .restitution).guard.established false &&
    openQuestion (differentTime.remedy restoration .restitution).guard &&
    openQuestion (partialRoom.remedy wrongActor .restitution).guard &&
    openQuestion (partialRoom.remedy {restoration with incident.thing := entire} .restitution).guard :=
  by decide

theorem joint_possession_bars_only_an_internal_dispute_about_the_limit_of_use :
    let neighbour := "Elio"
    let i := incidentAt part partialRoom.holder neighbour .disturbance
    let coPoss : CoPossessionReview := ⟨part,partialRoom.holder,neighbour,partialRoom.examinedAt,.yes,.yes,.yes⟩
    let outsider := {coPoss with actorAlsoHeldThisJointPossession := .no}
    let substantial := {coPoss with concernsOnlyInternalUseLimits := .no}
    let privacy := protectionFor i
    (coPoss.useBoundaryBar i).established &&
    (coPoss.remedy privacy .removal).guard.established false &&
    (outsider.useBoundaryBar i).established false &&
    (outsider.remedy privacy .removal).supported &&
    (substantial.remedy privacy .removal).supported &&
    (coPoss.remedy restoration .restitution).supported &&
    openQuestion (coPoss.remedy {privacy with incident.actor := "Dritte Person"} .removal).guard :=
  by decide

private def pursuit : PursuitCase :=
  ⟨"Besitzverfolgung W3",box,parcel,"Ines","Arturo",atDay 23,
    observed (atDay 12 42800),.yes,.yes,.yes,.yes,⟨none,.yes⟩⟩
private def taking : InterveningTaking :=
  ⟨pursuit.id,box.id,"Dora",observed (atDay 14),.yes⟩

theorem pursuit_depends_on_actual_location_land_possession_and_intervening_taking :
    let current := {pursuit with taking := ⟨some taking,.yes⟩}
    let future := {pursuit with taking := ⟨some {taking with taken := observed (atDay 25)},.yes⟩}
    let unclearOrder := {pursuit with taking := ⟨some {taking with taken := pursuit.arrival},.yes⟩}
    let foreignClosed := {pursuit with taking := ⟨some {taking with thing := "Nicht verfolgte Sache"},.yes⟩}
    let foreignOpen := {pursuit with taking := ⟨some {taking with thing := "Nicht verfolgte Sache"},.unknown⟩}
    pursuit.permissionOwed.established &&
    current.permissionOwed.established false &&
    future.permissionOwed.established &&
    foreignClosed.permissionOwed.established &&
    openQuestion foreignOpen.permissionOwed &&
    openQuestion unclearOrder.permissionOwed &&
    ({pursuit with actualPursuitLocation := .no}.permissionOwed).established false &&
    ({pursuit with respondentPossessesLandAtReview := .no}.permissionOwed).established false :=
  by decide

private def damage : PursuitDamage :=
  ⟨pursuit.id,box.id,parcel.id,pursuit.landHolder,pursuit.formerPossessor,.search,
    observed (atDay 16),observed (atDay 17),.yes,.yes,.yes⟩

theorem historical_damage_depends_on_the_matching_search_or_removal_and_its_causation :
    let moved := {pursuit with actualPursuitLocation := .no}
    let afterSearchTaking := {pursuit with taking := ⟨some {taking with taken := observed (atDay 16 32000)},.yes⟩}
    let otherConduct := {damage with action := .other}
    let older := {damage with actionOccurred := observed (atDay 10)}
    (damage.claim pursuit).established &&
    (damage.claim moved).established &&
    (damage.claim afterSearchTaking).established &&
    (older.claim pursuit).established false &&
    (otherConduct.claim pursuit).established false &&
    (({damage with claimantPossessedParcelAtAction := .no}).claim pursuit).established false &&
    (({damage with acting := "Nadia"}).claim pursuit).established false &&
    openQuestion (({damage with compensableDamageCausedByThatAction := .unknown}).claim pursuit) :=
  by decide

private def deposit : PursuitSecurity :=
  ⟨pursuit.id,box.id,parcel.id,pursuit.landHolder,pursuit.examinedAt,.yes,.no,.no⟩

theorem damage_risk_supports_security_but_danger_from_delay_bars_withholding :
    let imminent := {deposit with delayWouldBeDangerous := .yes}
    let unclear := {deposit with delayWouldBeDangerous := .unknown}
    let paid := {deposit with securityAlreadyProvided := .yes}
    let noRisk := {deposit with damageFearedFromThisPursuit := .no}
    let wrong := {deposit with parcel := "Anderes Grundstück"}
    (deposit.requestBasis pursuit).established &&
    (deposit.mayWithhold pursuit).established &&
    (imminent.requestBasis pursuit).established &&
    (imminent.mayWithhold pursuit).established false &&
    openQuestion (unclear.mayWithhold pursuit) &&
    (paid.mayWithhold pursuit).established false &&
    (noRisk.mayWithhold pursuit).established false &&
    openQuestion (wrong.mayWithhold pursuit) :=
  by decide

private def direct : ImmediatePossession :=
  ⟨box,pursuit.formerPossessor,atDay 11 36200,.yes,.no⟩
private def custody : Mediation :=
  ⟨"Verwahrung V84",box,direct.holder,"Marla",.custody,observed (atDay 3),.absent,.yes,.no,.yes,.yes⟩
private def rental : Mediation :=
  ⟨"Miete M27",box,custody.forWhom,"Alain",.rental,observed (atDay 2),.absent,.yes,.yes,.no,.yes⟩
private def simple : PossessionChain := ⟨direct,[custody],custody.forWhom⟩
private def layered : PossessionChain := ⟨direct,[custody,rental],rental.forWhom⟩

theorem temporary_holding_requires_actual_possession_and_the_operative_link_for_the_other_person :
    let servant := {simple with direct.controlledSolelyAsPossessionServant := .yes}
    let noDutyOrRight := {simple with links := [{custody with timeLimitedDutyToPossess := .no}]}
    let ended := {simple with links := [{custody with ended := observed (atDay 10)}]}
    let laterEnd := {simple with links := [{custody with ended := observed (atDay 12)}]}
    let equalEnd := {simple with links := [{custody with ended := observed direct.checkedAt}]}
    let otherThing := {simple with links := [{custody with thing := parcel}]}
    simple.qualified.established &&
    servant.qualified.established false &&
    noDutyOrRight.qualified.established false &&
    ended.qualified.established false &&
    laterEnd.qualified.established &&
    openQuestion equalEnd.qualified &&
    otherThing.qualified.established false :=
  by decide

theorem a_further_mediator_requires_a_complete_chain_and_cannot_connect_the_holder_to_themself :
    let broken := {layered with links := [custody,{rental with holder := "Nicht beteiligte Person"}]}
    let loop := {layered with links := [custody,{rental with forWhom := direct.holder}],claimant := direct.holder}
    let empty := {layered with links := [],claimant := direct.holder}
    let unsupported := {layered with direct.actualControl := .no}
    layered.qualified.established &&
    held layered.classification "possession-mediation-additional-level-of-indirect-possession" &&
    broken.qualified.established false &&
    loop.qualified.established false &&
    empty.qualified.established false &&
    unsupported.qualified.established false :=
  by decide

private def theft := incidentAt box direct.holder "Rami"
private def returnProceeding := ongoingClaim (protectionFor theft) "Restitutionsverlangen V11"
private def resumption : ResumptionReview :=
  ⟨box.id,direct.holder,simple.claimant,returnProceeding.claim,theft.asOf,.yes,.yes⟩
private def claim : IndirectProtection := ⟨simple,returnProceeding,some resumption,.yes,.yes⟩

theorem the_indirect_holder_asserts_the_claim_and_recovery_to_themself_requires_unavailability :
    let previous := "possession-mediation-restoration-to-previous-holder"
    let own := "possession-mediation-restoration-to-indirect-holder"
    let available := claim.rules
    let unable := {claim with resumption := some {resumption with previousHolderCanResume := .no}}
    let unwilling := {claim with resumption := some {resumption with previousHolderWantsToResume := .no}}
    let otherRequest := {claim with resumption := some {resumption with
      request := "Anderes Rückgabeverlangen"
      previousHolderCanResume := .no }}
    let disturbanceClaim := ongoingClaim (protectionFor {theft with kind := .disturbance}) "Beseitigungsverlangen A11" .removal
    let disturbance := {claim with claim := disturbanceClaim}
    let laterOpponent : Possession.SuccessorFacts := ⟨"Nuria",observed (atDay 12),.yes,.no,.yes⟩
    let successor := {claim with claim.protection.opponent := .successor laterOpponent}
    claim.persists.established &&
    ((claim.claim.protection.opponent.person theft) == "Rami") &&
    held available previous &&
    held available own false &&
    held unable.rules own &&
    held unwilling.rules own &&
    openFinding otherRequest.rules own &&
    (successor.claim.protection.opponent.person theft == "Nuria") &&
    successor.persists.established &&
    disturbance.persists.established &&
    held disturbance.rules previous false :=
  by decide

private def followed : IndirectPursuit :=
  ⟨simple,pursuit,observed direct.checkedAt,.yes,
    some {resumption with request := pursuit.id,checkedAt := pursuit.examinedAt,previousHolderWantsToResume := .no}⟩

theorem indirect_pursuit_requires_the_same_loss_chain_location_and_unavailable_direct_possessor :
    let reengaged := {followed with resumption := some {resumption with request := pursuit.id,checkedAt := pursuit.examinedAt}}
    let taken := {followed with pursuit.taking := ⟨some taking,.yes⟩}
    let tooLate := {followed with leftImmediateControl := observed (atDay 13)}
    (followed.permissionOwed).established &&
    reengaged.permissionOwed.established false &&
    taken.permissionOwed.established false &&
    tooLate.permissionOwed.established false &&
    openQuestion ({followed with resumption := none}.permissionOwed) :=
  by decide

private def specificClaim : ReturnClaim :=
  ⟨custody.id,box,⟨"Anspruch auf Herausgabe H96",custody.id,direct.holder,simple.claimant⟩,simple.claimant,.yes⟩
private def provedAssignment : ReviewedAssignment :=
  ⟨"Abtretung U11",specificClaim.claim,box.id,simple.claimant,"Mina",direct.checkedAt,.yes⟩
private def acquired : MediatedTransfer :=
  ⟨simple,"Mina",specificClaim,atDay 23,observed direct.checkedAt,.yes,.reviewed provedAssignment⟩

private def statutoryAssignment (part : PartRef) : Assignment :=
  let time := stamp direct.checkedAt
  let party := acquired.assignee
  let owner := specificClaim.holderOfReturnClaim
  let contract := "Abtretungsvertrag S18"
  { claim := ⟨part,stamp (atDay 23),.yes,.yes⟩
    agreement := ⟨contract,owner,party,part,⟨"Abtretigung S18 abgeschlossen",time,.yes⟩,.yes,.yes⟩
    creditor := ⟨part,owner,time,.yes⟩
    life := .existing ⟨"Entstehung dieses Anspruchs",stamp (atDay 3),.yes⟩ .yes
    dischargeHistory := .none .yes
    content := some ⟨part,party,owner,time,.no⟩
    exclusion := .ruledOut .yes
    attachment := some ⟨part,contract,time,.ordinaryProperty,.yes⟩ }

theorem assignment_transfers_the_specific_return_claim_and_partial_assignment_needs_separate_review :
    let wrongClaim := {provedAssignment.claim with id := "Herausgabe Q66"}
    let mismatch := {acquired with assignment := .reviewed {provedAssignment with claim := wrongClaim}}
    let full := {acquired with assignment := .underSections398ff (statutoryAssignment ⟨specificClaim.claim,.whole⟩)}
    let partialAgreement := statutoryAssignment ⟨specificClaim.claim,.part "Teil P72"⟩
    let partOnly := {acquired with assignment := .underSections398ff partialAgreement}
    acquired.acquires.established &&
    full.acquires.established &&
    openQuestion partOnly.acquires &&
    openQuestion mismatch.acquires &&
    ({acquired with returnClaim.relation := "Nicht das Verwahrungsverhältnis"}.acquires).established false &&
    ({acquired with transfer := observed (atDay 12)}.acquires).established false :=
  by decide

theorem ownership_is_not_prerequisite_for_eigenbesitz_and_actual_holding_must_be_proved :
    let directOwner : OwnPossession := ⟨box,direct.holder,direct.checkedAt,.immediate direct,.yes⟩
    let indirectOwner : OwnPossession := ⟨box,simple.claimant,direct.checkedAt,.indirect simple,.yes⟩
    (directOwner.classifies).established &&
    (indirectOwner.classifies).established &&
    ({directOwner with holding := .none}.classifies).established false &&
    ({indirectOwner with holdsAsThoughThingBelongedToThisHolder := .no}.classifies).established false &&
    openQuestion ({directOwner with checkedAt := atDay 12}.classifies) &&
    openQuestion ({directOwner with holdsAsThoughThingBelongedToThisHolder := .unknown}.classifies) :=
  by decide

theorem the_indirect_claim_cannot_be_enforced_against_the_same_person_as_actual_defendant :
    let ownActor := {theft with actor := simple.claimant}
    let a := {claim with claim.protection.incident := ownActor}
    let successor : Possession.SuccessorFacts :=
      ⟨simple.claimant,observed (atDay 12),.yes,.no,.yes⟩
    let b := {claim with claim.protection.opponent := .successor successor}
    a.chain.claimant == a.claim.protection.opponent.person ownActor &&
    b.chain.claimant == b.claim.protection.opponent.person theft &&
    a.persists.established false &&
    b.persists.established false &&
    (Possession.persistingClaimRule a.claim).supported &&
    (Possession.persistingClaimRule b.claim).supported :=
  by decide

theorem the_possession_taking_is_compared_with_the_search_and_conflicts_are_unresolved :
    let alreadyTaken := {pursuit with taking := ⟨some taking,.yes⟩}
    let atAction := {alreadyTaken with examinedAt := atDay 16}
    let sameMark := {pursuit with taking := ⟨some {taking with taken := damage.actionOccurred},.yes⟩}
    let justAfter := {pursuit with taking := ⟨some {taking with taken := observed (atDay 16 1)},.yes⟩}
    let takingElsewhere := {pursuit with taking := ⟨some {taking with thing := "Nicht verfolgte Sache"},.yes⟩}
    let notProvedLegal := {damage with actionWasThisLegallyQualifiedPursuit := .unknown}
    (atAction.interveningTaking).established &&
    (atAction.permissionOwed).established false &&
    openQuestion (damage.claim alreadyTaken) &&
    (damage.claim alreadyTaken).gaps.any (fun p => p.evidence == .disputed) &&
    (notProvedLegal.claim alreadyTaken).established false &&
    openQuestion (damage.claim sameMark) &&
    (damage.claim justAfter).established &&
    (damage.claim takingElsewhere).established :=
  by decide

#print axioms part_possession_protects_only_the_proved_person_space_and_incident
#print axioms joint_possession_bars_only_an_internal_dispute_about_the_limit_of_use
#print axioms pursuit_depends_on_actual_location_land_possession_and_intervening_taking
#print axioms historical_damage_depends_on_the_matching_search_or_removal_and_its_causation
#print axioms damage_risk_supports_security_but_danger_from_delay_bars_withholding
#print axioms temporary_holding_requires_actual_possession_and_the_operative_link_for_the_other_person
#print axioms a_further_mediator_requires_a_complete_chain_and_cannot_connect_the_holder_to_themself
#print axioms the_indirect_holder_asserts_the_claim_and_recovery_to_themself_requires_unavailability
#print axioms indirect_pursuit_requires_the_same_loss_chain_location_and_unavailable_direct_possessor
#print axioms assignment_transfers_the_specific_return_claim_and_partial_assignment_needs_separate_review
#print axioms ownership_is_not_prerequisite_for_eigenbesitz_and_actual_holding_must_be_proved
#print axioms the_indirect_claim_cannot_be_enforced_against_the_same_person_as_actual_defendant
#print axioms the_possession_taking_is_compared_with_the_search_and_conflicts_are_unresolved

end GermanLegalLean.BGB.IndependentPossessionPartsAndMediation
