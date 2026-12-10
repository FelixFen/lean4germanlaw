import GermanLegalLean.Statutes.BGB.TestamentaryExecutorDuties

namespace GermanLegalLean.BGB.IndependentExecutorDuties

open TestamentaryExecutorDuties
open InheritanceAcceptance (Observed)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def establishedOpen (g : Guard) : Bool := !g.established && !g.established false
def context : TestamentaryExecutorAppointment.Context := {
  will := ⟨⟨"Erbverfahren E-118","",120,.yes⟩,"Testament C3","Elif",Observed.at 6⟩
  estate := "Nachlass E-118"
  clause := "Ernennung L"
  fall := 18
  death := Observed.at 18
  effectiveTestamentaryProvision := .yes
  probateCourt := "Nachlassgericht Oranienburg"
  competentCourtForThisEstate := .yes }
def holder : OfficeState := ⟨context,⟨context.key,"Lara","Bestellung 414",Observed.at 32,.yes⟩,89,.yes⟩
def legacy (o : OfficeState) : LastDisposition := ⟨o.ref,"Handschrift C2","Ziffer 3: Bibliothek",.yes,.yes⟩
def administrator (o : OfficeState) : Administration := ⟨o.ref,.entireEstate,.yes⟩
def asset (o : OfficeState) : EstateAsset := ⟨o.ref,"Familienbibliothek B-7",.yes,.yes⟩
def deal (o : OfficeState) (basis : DispositionBasis) : AssetDisposition := ⟨asset o,"Verfügung V96",basis,.no⟩

theorem operative_office_and_the_concreteness_of_the_testamentary_obligation :
    ((legacy holder).duty holder).established = true ∧
      ((legacy holder).duty {holder with atTime := 30}).established false = true ∧
      ((legacy holder).duty {holder with stillHoldsThisOfficeAtTime := .no}).established false = true ∧
      (({legacy holder with legallyOperativeInThisEstate := .no}).duty holder).established false = true ∧
      (({legacy holder with assignedToThisExecutorsImplementation := .no}).duty holder).established false = true ∧
      establishedOpen ((legacy holder).duty {holder with accepted.appointment := "andere Bestellung"}) = true := by decide

def estate : EstateInterimAdministration.Estate :=
  ⟨context.will.review.caseId,"",context.will.testator,context.estate,context.fall,context.asOf,.yes,.yes⟩
def resident (person : String) : EstateCommunity.Member :=
  ⟨person,.yes,18,120,.yes,.no,some ⟨1,2⟩,.yes⟩
def members : EstateCommunity.Community :=
  ⟨estate,[resident "Anja",resident "Blair"],.yes,.yes,.undividedThrough 120 .yes⟩
def division : EstatePartition.Demand :=
  ⟨⟨members,.entireEstate,"",.yes,.no⟩,
    ⟨[],some 120,.yes⟩,⟨[],some 120,.yes⟩,⟨[],some 120,.yes⟩,.no⟩
def task : PartitionTask := ⟨holder.ref,division,.yes⟩
def heard (name : String) (tick : Tick) (revision : String := "19b") : PlanHearing :=
  ⟨holder.ref,"Teilung E118",revision,name,s!"Abhörprotokoll {name}-{tick}",Observed.at tick,.yes,.incumbent .yes⟩
def plan : PartitionPlan :=
  ⟨task,"Teilung E118","19b",Observed.at 42,.yes,[heard "Anja" 53,heard "Blair" 62],.yes⟩
def oneHeir : EstateCommunity.Community := {members with members := [resident "Anja"]}
def blocked : EstatePartition.PendingShares :=
  ⟨"Erberwartung während Schwangerschaft",context.estate,.entireEstate,.expectedBirth,Observed.at 45,.yes,.pendingThrough 120 .yes⟩
def unborn : PartitionPlan := { plan with task.partitionReview.uncertainShares := ⟨[blocked],some 120,.yes⟩ }

theorem division_follows_the_proved_mandate_even_without_an_application_by_a_coheir :
    (plan.task.duty holder).established = true ∧
      (plan.ready holder).established = true ∧
      (({task with partitionReview.matter.community := oneHeir}).duty holder).established false = true ∧
      (({task with partitionAssignedInThisScope := .no}).duty holder).established false = true ∧
      division.support.established false = true := by decide

theorem pending_shares_and_legal_defects_limit_execution_separately_from_the_duty :
    (unborn.task.duty holder).established = true ∧
      (unborn.ready holder).established false = true ∧
      (({plan with conformsToSubstantivePartitionRules := .no}).ready holder).established false = true ∧
      establishedOpen (({plan with conformsToSubstantivePartitionRules := .unknown}).ready holder) = true := by decide

def contradictoryHearing : PlanHearing := {heard "Blair" 62 with heard := Observed.at 63}
def successorRoster : EstateCommunity.Community := {members with
  members := [
    resident "Anja",
    {resident "Blair" with through := 72},
    {resident "Cleo" with heirAtFall := .no, fromTime := 73}]}
def withSuccessor : PartitionPlan := {plan with task.partitionReview.matter.community := successorRoster}

theorem each_current_heir_requires_the_assigned_version_in_time_and_conflicts_remain_open :
    (plan.heardAllBefore holder).established = true ∧
      (({plan with hearings := [heard "Anja" 53,heard "Blair" 62 "18a"]}).heardAllBefore holder).established false = true ∧
      (({plan with hearings := [heard "Anja" 53,heard "Blair" 100]}).heardAllBefore holder).established false = true ∧
      establishedOpen (({plan with hearings := [heard "Anja" 53,heard "Blair" 89]}).heardAllBefore holder) = true ∧
      establishedOpen (({plan with hearings := plan.hearings ++ [contradictoryHearing]}).heardAllBefore holder) = true ∧
      (withSuccessor.heardAllBefore holder).established false = true ∧
      (({withSuccessor with hearings := withSuccessor.hearings ++ [heard "Cleo" 79]}).heardAllBefore holder).established = true := by decide

def theTestatorAsExecutor : OfficeState := {holder with accepted.person := context.will.testator}

theorem deceased_testator_cannot_act_as_his_own_executor :
    ((legacy theTestatorAsExecutor).duty theTestatorAsExecutor).established false = true ∧
      ((administrator theTestatorAsExecutor).duty theTestatorAsExecutor).established false = true ∧
      ((deal theTestatorAsExecutor .forValue).authorized (administrator theTestatorAsExecutor)
        theTestatorAsExecutor).established false = true := by decide

def premature : PartitionPlan := {plan with
  contentRecorded := Observed.at 24
  hearings := [heard "Anja" 26,heard "Blair" 29]}

def separatelyAuthorized : PartitionPlan := {premature with
  hearings := premature.hearings.map (fun h => {h with authority := .otherwiseAuthorized "Andere berechtigte Person" .yes})}
def authorityOpen : PartitionPlan := {premature with
  hearings := premature.hearings.map (fun h => {h with authority := .unknown})}

theorem earlier_hearings_require_a_separately_proved_authority :
    (premature.heardAllBefore holder).established false = true ∧
      (premature.ready holder).established false = true ∧
      (separatelyAuthorized.ready holder).established = true ∧
      establishedOpen (authorityOpen.ready holder) = true := by decide

def unnamedMember : EstateCommunity.Community := {members with members := members.members ++ [resident ""]}
def unnamedHeirPlan : PartitionPlan := {plan with task.partitionReview.matter.community := unnamedMember}

theorem another_unidentified_coheir_prevents_a_finding_that_everyone_was_heard :
    establishedOpen (unnamedHeirPlan.heardAllBefore holder) = true ∧
      establishedOpen (unnamedHeirPlan.ready holder) = true ∧
      let excluded := {unnamedMember with members := members.members ++ [{resident "" with
        heirAtFall := .no, memberDuringWindow := .no}]}
      (({unnamedHeirPlan with task.partitionReview.matter.community := excluded}).ready holder).established = true := by decide

def limited : Administration := ⟨holder.ref,.asset "Anderer Gegenstand H",.yes⟩

theorem the_property_powers_use_the_specific_asset_and_can_diverge_for_possession :
    ((asset holder).mayPossess (administrator holder) holder).established = true ∧
      ((asset holder).mayPossess limited holder).established false = true ∧
      (({asset holder with belongsToEstateAtReviewedTime := .no}).mayPossess (administrator holder)
        holder).established false = true ∧
      (({asset holder with canBeTakenIntoPossession := .no}).mayPossess (administrator holder)
        holder).established false = true ∧
      (({deal holder .forValue with asset.canBeTakenIntoPossession := .no}).authorized (administrator holder)
        holder).established = true ∧
      establishedOpen ((deal holder .forValue).authorized (administrator holder)
        {holder with stillHoldsThisOfficeAtTime := .unknown}) = true := by decide

theorem gifts_require_either_legally_qualified_ground_and_unknown_is_open :
    ((deal holder .forValue).authorized (administrator holder) holder).established = true ∧
      ((deal holder (.gratuitous .yes .no)).authorized (administrator holder) holder).established = true ∧
      ((deal holder (.gratuitous .no .yes)).authorized (administrator holder) holder).established = true ∧
      ((deal holder (.gratuitous .no .no)).authorized (administrator holder) holder).established false = true ∧
      establishedOpen ((deal holder (.gratuitous .no .unknown)).authorized (administrator holder) holder) = true := by decide

def manageLibrary : Administration := ⟨holder.ref,.asset (asset holder).id,.yes⟩

theorem testamentary_disposal_bar_preserves_administration_and_possession :
    (manageLibrary.duty holder).established = true ∧
      ((asset holder).mayPossess manageLibrary holder).established = true ∧
      ((deal holder .forValue).authorized manageLibrary holder).established = true ∧
      (({deal holder .forValue with restrictedByTestament := .yes}).authorized manageLibrary holder).established false = true ∧
      establishedOpen (({deal holder .forValue with restrictedByTestament := .unknown}).authorized manageLibrary holder) = true := by decide

#print axioms operative_office_and_the_concreteness_of_the_testamentary_obligation
#print axioms division_follows_the_proved_mandate_even_without_an_application_by_a_coheir
#print axioms pending_shares_and_legal_defects_limit_execution_separately_from_the_duty
#print axioms each_current_heir_requires_the_assigned_version_in_time_and_conflicts_remain_open
#print axioms deceased_testator_cannot_act_as_his_own_executor
#print axioms earlier_hearings_require_a_separately_proved_authority
#print axioms another_unidentified_coheir_prevents_a_finding_that_everyone_was_heard
#print axioms the_property_powers_use_the_specific_asset_and_can_diverge_for_possession
#print axioms gifts_require_either_legally_qualified_ground_and_unknown_is_open
#print axioms testamentary_disposal_bar_preserves_administration_and_possession

end GermanLegalLean.BGB.IndependentExecutorDuties
