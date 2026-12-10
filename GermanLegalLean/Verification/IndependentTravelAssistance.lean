import GermanLegalLean.Statutes.BGB.PackageTravelAssistance
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.Verification.IndependentTravelAssistance

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelAssistance
open PackageTravelLodging (ReturnObstacle)
open PackageTravelContractCases (event rider)
open PackageTravelUnilateralChangesCases (booking expedition day)

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def actualEmergency := event "Tatsächlicher Verlust des Zugangs zur ärztlichen Anlaufstelle" (36*day)
private def difficulty : PackageTravelAssistance.Situation :=
  ⟨rider.id,expedition.traveller,"Unerwartete Hilfelage H87",.other actualEmergency .yes,.yes⟩
private def measure : Measure :=
  ⟨difficulty.id,"Zugeordnete Fernkommunikation H87A",.remoteCommunication "Telefonhilfe zum örtlichen ärztlichen Dienst",.yes⟩
private def provided : ProvidedAssistance :=
  ⟨rider.id,difficulty.id,measure.id,rider.organiser,expedition.traveller,
    event "Die passende Unterstützung wurde ausgeführt" (36*day+600),.yes,.unknown,.yes⟩
private def expenses : Expenses :=
  ⟨rider.id,difficulty.id,measure.id,rider.organiser,event "Tatsächliche Aufwendung für die Hilfe" (36*day+799),
    .yes,.yes,.unknown,.found 3900,.found 1100,.yes⟩

private def returnObstacle : ReturnObstacle :=
  ⟨rider.id,expedition.traveller,"Geschuldete Rückbeförderung R05",
    .otherAgreedPlace "Behördlich erreichbarer vereinbarter anderer Bahnhof" .yes,
    event "Vereinbarte Rückbeförderung wegen bestätigter Sperre unmöglich" (40*day),
    ⟨rider.id,rider.organiser,event "Unvorhergesehene und trotz aller Maßnahmen unabwendbare Sperre" (40*day-200),
      .yes,.yes⟩,.yes,.yes,.yes⟩
private def returnSituation : PackageTravelAssistance.Situation :=
  ⟨rider.id,expedition.traveller,"Hilfe bei unmöglicher Rückbeförderung",.impededReturn returnObstacle,.yes⟩
private def needAlternative : Measure :=
  ⟨returnSituation.id,"Suche passender Alternative A97",.alternateTravelSearch "Fahrmöglichkeit für die Reisende",.yes⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 54000000

theorem the_statutorily_qualified_return_obstacle_and_other_actual_difficulty_both_support_assistance :
    (returnSituation.assistanceOwed booking expedition).established &&
    (difficulty.assistanceOwed booking expedition).established &&
    (needAlternative.leavesReplacementDutySeparate returnSituation booking expedition).established &&
    ({returnSituation with difficulty := .impededReturn {returnObstacle with returnWasIncludedInThisContract := .no}}
      |>.assistanceOwed booking expedition).established false &&
    opened ({returnSituation with difficulty := .impededReturn {returnObstacle with returnWasIncludedInThisContract := .unknown}}
      |>.assistanceOwed booking expedition) &&
    ({difficulty with difficulty := .none .yes}.assistanceOwed booking expedition).established false :=
  by decide +kernel

theorem appropriate_help_provided_for_this_difficulty_is_separate_from_timing_and_actual_culpable_cost :
    let sameMark := {provided with providedAt.atTime := actualEmergency.atTime}
    (provided.prompt measure difficulty booking expedition).established &&
    ({provided with situation := "Andere Hilfelage"}.prompt measure difficulty booking expedition).established false &&
    ({provided with legallyPromptForExactlyThisCircumstance := .no}.prompt measure difficulty booking expedition).established false &&
    opened (sameMark.prompt measure difficulty booking expedition) &&
    ({sameMark with provisionAfterOnsetAtSameTime := .yes}.prompt measure difficulty booking expedition).established &&
    expenses.amount measure difficulty booking expedition == some 1100 &&
    ({expenses with travellerCulpablyCausedExactCircumstances := .no}.reimbursable
      measure difficulty booking expedition).established false &&
    opened ({expenses with expenseActuallyIncurredForThisMeasure := .unknown}.reimbursable
      measure difficulty booking expedition) &&
    disputed ({expenses with reasonablePortionCents := .found 3901}.reimbursable measure difficulty booking expedition) :=
  by decide +kernel

#print axioms the_statutorily_qualified_return_obstacle_and_other_actual_difficulty_both_support_assistance
#print axioms appropriate_help_provided_for_this_difficulty_is_separate_from_timing_and_actual_culpable_cost

end GermanLegalLean.Verification.IndependentTravelAssistance
