import GermanLegalLean.Statutes.BGB.ConstructionContractScope

namespace GermanLegalLean.BGB.IndependentConstruction650a

open ConstructionContractScope
open WorkContracts (Review WorkRef)
open WorkContracts.Examples (day)

private def scope : WorkRef :=
  ⟨"V K-88","Wandbau Demir KG","Vereinsheim Süd","Arbeiten an Halle und Außentreppe West"⟩

private def review : Review :=
  ⟨scope,day 2029 7 29,.occurred (day 2029 7 3),.yes,.yes,.yes⟩

private def hall : Site := ⟨"Halle W9",.main .buildingOrStructure,.yes⟩

private def courtyard : Site := ⟨"Vorplatz W4",.main .outdoorFacility,.yes⟩

private def stair : Site :=
  ⟨"Stufen W4-2",.part "Vorplatz W4" .outdoorFacility .yes,.yes⟩

private def wall : Site :=
  ⟨"Ausgeschilderte Notausgangswand N17",.part "Halle W9" .buildingOrStructure .yes,.yes⟩

private def forklift : Site := ⟨"Austausch der Lenkung des Gabelstaplers",.main .other,.yes⟩

private def changed : WorkScope := ⟨scope,wall,.conversion,.yes⟩

private def upkeep : WorkScope := {changed with kind := .maintenance}

private def useOfHall : UpkeepImportance := ⟨scope,wall.id,hall.id,.no,.no,.yes⟩

private def unresolved (guard : Guard) : Bool := !guard.established && !guard.established false

theorem all_direct_alternatives_without_an_importance_trigger :
    ({changed with target := hall,kind := .creation}.directConstruction review).established ∧
    ({changed with target := courtyard,kind := .restoration}.directConstruction review).established ∧
    ({changed with target := stair,kind := .removal}.directConstruction review).established ∧
    (changed.directConstruction review).established ∧
    (changed.chapterApplies review {useOfHall with forIntendedUse := .no}).established := by decide

theorem work_object_and_contract_must_actually_match :
    ({changed with target := forklift}.directConstruction review).established false ∧
    ({changed with target.relation := .part hall.id .buildingOrStructure .no}.directConstruction review).established false ∧
    ({changed with target.formsThisContractTarget := .no}.directConstruction review).established false ∧
    ({changed with contract.work := "Andere geschuldete Leistung"}.directConstruction review).established false ∧
    ({changed with owedWorkIsThisActivity := .no}.directConstruction review).established false ∧
    (changed.directConstruction {review with legallyClassifiedAsWorkContract := .no}).established false ∧
    unresolved (changed.directConstruction {review with legallyClassifiedAsWorkContract := .unknown}) ∧
    unresolved ({changed with target.relation := .unknown}.directConstruction review) := by decide

theorem upkeep_distinguishes_all_three_alternatives_and_outdoor_facilities :
    (upkeep.maintenanceConstruction review useOfHall).established ∧
    (upkeep.maintenanceConstruction review {useOfHall with forConstruction := .yes,forIntendedUse := .no}).established ∧
    (upkeep.maintenanceConstruction review {useOfHall with forExistence := .yes,forIntendedUse := .no}).established ∧
    (upkeep.maintenanceConstruction review {useOfHall with forIntendedUse := .no}).established false ∧
    unresolved (upkeep.maintenanceConstruction review {useOfHall with forIntendedUse := .unknown}) ∧
    ({upkeep with target := courtyard}.maintenanceConstruction review {useOfHall with targetId := courtyard.id,mainStructureId := courtyard.id}).established false ∧
    ({upkeep with target := stair}.maintenanceConstruction review {useOfHall with targetId := stair.id,mainStructureId := courtyard.id}).established false ∧
    (upkeep.maintenanceConstruction review {useOfHall with targetId := "Fremde Notausgangswand"}).established false := by decide

theorem materiality_review_is_bound_to_its_main_structure_as_well_as_the_part :
    let alternative := {upkeep with target.relation := .part "Anderes Bauwerk L32" .buildingOrStructure .yes}
    (upkeep.maintenanceConstruction review useOfHall).established ∧
    (alternative.maintenanceConstruction review useOfHall).established false ∧
    (alternative.chapterApplies review useOfHall).established false ∧
    (alternative.chapterApplies review {useOfHall with mainStructureId := "Anderes Bauwerk L32"}).established ∧
    let whole := {upkeep with target := hall}
    (whole.maintenanceConstruction review {useOfHall with targetId := hall.id}).established ∧
    (whole.maintenanceConstruction review {useOfHall with targetId := hall.id,mainStructureId := "Fremde Halle"}).established false ∧
    unresolved ({upkeep with target.relation := .unknown}.chapterApplies review useOfHall) := by decide

#print axioms all_direct_alternatives_without_an_importance_trigger
#print axioms work_object_and_contract_must_actually_match
#print axioms upkeep_distinguishes_all_three_alternatives_and_outdoor_facilities
#print axioms materiality_review_is_bound_to_its_main_structure_as_well_as_the_part

end GermanLegalLean.BGB.IndependentConstruction650a
