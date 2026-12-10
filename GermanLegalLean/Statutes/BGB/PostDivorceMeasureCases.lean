import GermanLegalLean.Statutes.BGB.PostDivorceMeasure

namespace GermanLegalLean.BGB.PostDivorceMeasureCases

open PostDivorceMeasure
open PostDivorceCare (ClaimKey Review)
open PostDivorceEmployment (Employment QualificationDuty)
open PostDivorceNeed (AmountContext Ledger IncomeSlice)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe E12","Petra Roth","David Ebert"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung R21","Familiengericht",110,850,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Vollunterhalt im Teil U18"⟩
private def petition : DivorceRequirements.Petition := ⟨spouses,court.proceeding,"Antrag B17",spouses.second,.known 223,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidung S12",.known 300,.known 340,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,650,.unknown⟩
private def context : AmountContext := ⟨parties,650⟩
private def standard : LivingStandard := ⟨context,.yes⟩
private def named (id : String) (kind : CostKind) (cents : Nat) : Cost :=
  ⟨context,id,kind,some ⟨context,id,cents,.yes⟩⟩
private def ordinary : Cost := named "Lebenshaltung H17" (.ordinary "Genau geprüfte allgemeine Lebenshaltungskosten dieses Teils" .yes) 90000
private def health : Cost := named "Krankenversicherung K9" (.insurance .illness "Krankenpolice P5" .yes none) 9000
private def care : Cost := named "Pflegeversicherung P27" (.insurance .longTermCare "Pflegepolice P6" .yes none) 3500
private def underlying : ExistingGround := ⟨context,.employment,.yes⟩
private def trainingOnly : ExistingGround := {underlying with cause := .training}
private def qualifyingEntitlements : ExistingGroundReview := ⟨context,[underlying],.unknown⟩
private def closedTrainingOnly : ExistingGroundReview := ⟨context,[trainingOnly],.yes⟩
private def retirement : Cost := named "Altersversicherung A44" (.insurance .age "Altersversorgung V44" .yes (some qualifyingEntitlements)) 4500
private def incapacity : Cost := named "Versicherung bei Erwerbsminderung M51"
  (.insurance .reducedEarningCapacity "Erwerbsfähigkeitsversicherung V51" .yes (some qualifyingEntitlements)) 3800
private def retirementWithoutGround : Cost :=
  {retirement with kind := .insurance .age "Altersversorgung V44" .yes (some closedTrainingOnly)}
private def unreviewedOthers : Cost := {retirement with
  kind := .insurance .age "Altersversorgung V44" .yes (some ⟨context,[trainingOnly],.unknown⟩)}
private def alternativeGround : Cost := {retirement with
  kind := .insurance .age "Altersversorgung V44" .yes (some ⟨context,[trainingOnly,underlying],.unknown⟩)}
private def oldWork : Employment := ⟨parties,"Prognostizierter Beruf R8",650,⟨.no,.no,.yes,.yes,.yes⟩,⟨.yes,.yes,.no⟩⟩
private def course : QualificationDuty := ⟨parties,650,.retraining,"Umschulung K7",oldWork,.yes,.yes,.yes,.yes⟩
private def trainingGrounds : EducationCostReview := ⟨context,course.course,[.obligation course],.unknown⟩
private def education : Cost := named "Kosten der Umschulung K7" (.education trainingGrounds .yes) 2200
private def unrelatedEducation : Cost :=
  {education with kind := .education {trainingGrounds with course := "Andere Bildungsmaßnahme G70"} .yes}
private def noDuty : QualificationDuty := {course with necessaryForTakingUpThisAppropriateOccupation := .no}
private def vocationalSupport : PostDivorceTraining.EducationMaintenance :=
  ⟨⟨noDuty,.known 440,.yes,.yes,.yes⟩,
    .remedy "Ein konkret geprüfter ehebedingter Nachteil K51" .yes .yes,
    ⟨parties,course.course,440,750,.yes,.noneApplicable .yes⟩⟩
private def matchedTrainingAlternative : Cost := {education with
  kind := .education {trainingGrounds with legalGrounds := [.obligation noDuty,.maintenance vocationalSupport]} .yes}
private def lackingOtherTrainingAnalysis : Cost := {education with
  kind := .education {trainingGrounds with legalGrounds := [.obligation noDuty]} .yes}
private def unidentifiedPolicy : Cost := {health with kind := .insurance .illness "" .yes none}
private def measuredBudget : LivingNeed := ⟨standard,[ordinary,health,care,retirement,incapacity,education],.yes,.yes,.yes⟩
private def withCheckedExclusion : LivingNeed := {measuredBudget with costs := [ordinary,retirementWithoutGround]}
private def withUnreviewedGrounds : LivingNeed := {measuredBudget with costs := [ordinary,unreviewedOthers]}
private def cannotPriceAnUnidentifiedPolicy : LivingNeed := {measuredBudget with costs := [ordinary,unidentifiedPolicy]}
private def benefits : SocialBenefit :=
  ⟨context,"Verletzungsbedingte Ausgabe K6","Rechtlich zugeordnete Sozialleistung L29",.known 621,7500,.yes,.yes,.no⟩
private def injury : Cost :=
  ⟨context,benefits.expense,.injuryExpense "Geprüfte Gesundheitsschädigung H49" .yes (some benefits),none⟩
private def lowerDirectProof : Cost := {injury with price := some ⟨context,injury.position,5000,.yes⟩}
private def higherDirectProof : Cost := {injury with price := some ⟨context,injury.position,10000,.yes⟩}
private def unrelatedBenefit : Cost := {injury with
  kind := .injuryExpense "Gesundheitsschädigung H49" .yes (some {benefits with expense := "Fremde Kostenposition"})}
private def uncertainCounterProof : Cost := {injury with
  kind := .injuryExpense "Gesundheitsschädigung H49" .yes (some {benefits with legallySufficientCounterproofEstablished := .unknown})}
private def uncertainBudget : LivingNeed := {measuredBudget with costs := measuredBudget.costs ++ [injury]}
private def exactInjuryBudget : LivingNeed := {measuredBudget with costs := measuredBudget.costs ++ [lowerDirectProof]}
private def duplicatedBudget : LivingNeed := {measuredBudget with costs := measuredBudget.costs ++ [ordinary]}
private def wage : IncomeSlice := ⟨context,"Eigener Einkommensanteil G7","Rechtlich belegter Verdienst A9",50000,.yes,.ordinarilyCredited .yes⟩
private def resources : Ledger := ⟨context,0,.unknown,[.income wage],.yes,.yes,.yes⟩
private def otherFull : Ledger := {resources with fullMaintenanceCents := 118500,fullLegallyAssessed := .yes}
private def noReductionAssessment : LivingNeed := {measuredBudget with fullNeedIsApplicableToThisComparisonWithOwnResources := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 48000
set_option maxHeartbeats 300000000

theorem total_maintenance_integrates_distinct_qualified_costs :
    (standard.qualifies assessed).established ∧ measuredBudget.exact assessed = some 113000 ∧
    (health.category standard assessed).established ∧ (care.category standard assessed).established ∧
    (retirement.category standard assessed).established ∧ (incapacity.category standard assessed).established ∧
    (retirementWithoutGround.category standard assessed).established false ∧
    (retirementWithoutGround.accounting standard assessed).2 = some 0 ∧ withCheckedExclusion.exact assessed = some 90000 ∧
    openGuard (unreviewedOthers.category standard assessed) ∧ withUnreviewedGrounds.exact assessed = none ∧
    (alternativeGround.category standard assessed).established ∧ (education.category standard assessed).established ∧
    openGuard (unrelatedEducation.category standard assessed) ∧
    openGuard (lackingOtherTrainingAnalysis.category standard assessed) ∧
    (matchedTrainingAlternative.category standard {assessed with notAbleToSupportSelfInThisPortion := .yes}).established ∧
    openGuard (unidentifiedPolicy.category standard assessed) ∧ cannotPriceAnUnidentifiedPolicy.exact assessed = none ∧
    duplicatedBudget.exact assessed = none ∧ disputed (duplicatedBudget.exactGuard assessed) :=
  by decide

theorem the_social_benefit_establishes_at_most_a_rebuttable_floor :
    (injury.presumption standard assessed).2 = some 7500 ∧ (injury.exact standard assessed).2 = none ∧
    (lowerDirectProof.presumption standard assessed).1.established false ∧
    lowerDirectProof.minimum standard assessed = some 5000 ∧ higherDirectProof.minimum standard assessed = some 10000 ∧
    openGuard (unrelatedBenefit.presumption standard assessed).1 ∧ openGuard (uncertainCounterProof.presumption standard assessed).1 ∧
    uncertainBudget.verifiedMinimum assessed = some 120500 ∧ uncertainBudget.exact assessed = none ∧
    exactInjuryBudget.exact assessed = some 118000 :=
  by decide

theorem amounts_flow_into_the_real_resource_calculation_without_overwriting_a_conflict :
    measuredBudget.remainingAfterOwnResources resources assessed = some 63000 ∧
    exactInjuryBudget.remainingAfterOwnResources resources assessed = some 68000 ∧
    uncertainBudget.remainingAfterOwnResources resources assessed = none ∧
    disputed (measuredBudget.useForOwnResources otherFull assessed).1 ∧
    measuredBudget.remainingAfterOwnResources otherFull assessed = none ∧
    openGuard (noReductionAssessment.useForOwnResources resources assessed).1 :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase := ⟨"MASS-" ++ name,story,results,some 650,[],[]⟩

def cases : List PackageCase := [
  demo "EHELICHER-MASSSTAB-KRANKHEIT-PFLEGE-BILDUNG" "Die nach ehelichen Lebensverhältnissen bestimmten allgemeinen Kosten werden um rechtlich bestätigte angemessene Kranken- und Pflegeversicherung sowie die Kosten der konkreten Ausbildungsmaßnahme ergänzt. Zugeordnete Alters- und Erwerbsminderungsversicherung addieren sich bei gesetzlich geeignetem Unterhaltsgrund. Gesamtsumme 113.000 Cent."
    (measuredBudget.rules assessed ++ withCheckedExclusion.rules assessed ++ withUnreviewedGrounds.rules assessed ++
      unrelatedEducation.rules standard assessed ++ alternativeGround.rules standard assessed ++
      cannotPriceAnUnidentifiedPolicy.rules assessed ++ lackingOtherTrainingAnalysis.rules standard assessed ++
      matchedTrainingAlternative.rules standard {assessed with notAbleToSupportSelfInThisPortion := .yes}),
  demo "SOZIALLEISTUNG-UND-WIDERLEGBARE-UNTERGRENZE" "Aus der Sozialleistung von 7.500 Cent für den nachgewiesenen Gesundheitsschaden folgt eine vermutete Mindesthöhe der konkreten Kosten. Die übrigen bestätigten Positionen ergeben zusammen mit ihr mindestens 120.500 Cent. Ein nachgewiesener tatsächlicher Betrag von 5.000 Cent widerlegt die Vermutung. Fremde oder ungeklärte Belege bleiben offen."
    (uncertainBudget.rules assessed ++ lowerDirectProof.rules standard assessed ++ higherDirectProof.rules standard assessed ++
      unrelatedBenefit.rules standard assessed ++ uncertainCounterProof.rules standard assessed),
  demo "EIGENMITTEL-AUS-DEM-KONKRETEN-LEBENSBEDARF" "Geprüfte Bedarfsposten ergeben 113.000 Cent. Eine für diese Frage anwendbare Betragsprüfung nach § 1577 zieht 50.000 eigene Mittel ab und weist 63.000 Cent aus. Ein bereits bestätigter abweichender Vollbedarf ist als Konflikt der Angaben sichtbar. Eine bloße Mindesthöhe ersetzt den bestimmten Vollbedarf nicht."
    [measuredBudget.resourceRule resources assessed,exactInjuryBudget.resourceRule resources assessed,
      uncertainBudget.resourceRule resources assessed,measuredBudget.resourceRule otherFull assessed,
      noReductionAssessment.resourceRule resources assessed]]

def package : Package := ⟨"post-divorce-measure","Nachehelicher Lebensbedarf und Schadensaufwand nach §§ 1578–1578a BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceMeasureCases
