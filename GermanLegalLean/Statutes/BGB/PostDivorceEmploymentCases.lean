import GermanLegalLean.Statutes.BGB.PostDivorceEmployment

namespace GermanLegalLean.BGB.PostDivorceEmploymentCases

open PostDivorceEmployment
open PostDivorceCare (ClaimKey Review FormerClaimEnded)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe D5","Annika Bach","Ravi Neuhaus"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung A9","Familiengericht",100,810,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Unterhaltsteil T5"⟩
private def petition : DivorceRequirements.Petition := ⟨spouses,court.proceeding,"Scheidungsantrag K2",spouses.second,.known 240,.yes,.yes⟩
private def judgment : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidungsbeschluss S80",.known 300,.known 340,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,judgment,600,.yes⟩
private def work : Employment := ⟨parties,"Kaufmännische Stelle G7",600,⟨.yes,.yes,.yes,.yes,.yes⟩,⟨.yes,.yes,.no⟩⟩
private def unsuitable : Employment := {work with factors.correspondsToHealth := .no}
private def unfair : Employment := {work with marital.unfairUnderMaritalCircumstances := .yes}
private def unsorted : Employment := {work with marital.timeCaringForOrRaisingTheCommonChildConsidered := .unknown}
private def currentlyUnqualified : Employment := {work with
  factors.correspondsToTraining := .no
  factors.correspondsToSkills := .no}
private def course : QualificationDuty := ⟨parties,600,.retraining,"Umschulung X8",currentlyUnqualified,.yes,.yes,.yes,.yes⟩
private def uncertainCourse : QualificationDuty := {course with successfulCompletionCanReasonablyBeExpected := .unknown}
private def prohibitedEarlier : EarlierEntitlements := ⟨parties,600,.no,.no,.no⟩
private def earlierUnknown : EarlierEntitlements := {prohibitedEarlier with hasHealthMaintenanceForThisExtent := .unknown}
private def earlierEstablished : EarlierEntitlements := {prohibitedEarlier with hasAgeMaintenanceForThisExtent := .yes}
private def noJob : WorkSearch := ⟨parties,600,.yes⟩
private def unemployed : OrdinaryReview := ⟨prohibitedEarlier,some noJob,none⟩
private def wageLevel : LegalAmounts := ⟨parties,600,.currentEmployment work.job,160000,72000,.yes,.yes⟩
private def openDeficit : Shortfall := ⟨parties,600,.currentEmployment work.job,.yes,none⟩
private def deficit : Shortfall := ⟨parties,600,.currentEmployment work.job,.unknown,some wageLevel⟩
private def paid : CurrentWorkIncome := ⟨work,.yes,deficit⟩
private def fullSalary : CurrentWorkIncome := {paid with deficit.amounts := some {wageLevel with coveredCents := 160000}}
private def withWages : OrdinaryReview := {unemployed with search := none,currentIncome := some paid}
private def withoutAmounts : OrdinaryReview := {withWages with currentIncome := some {paid with deficit := openDeficit}}
private def wagesFromAnotherJob : OrdinaryReview := {withWages with
  currentIncome := some {paid with deficit.amounts := some {wageLevel with basis := .currentEmployment "Andere Stelle L"}}}
private def adequateWages : OrdinaryReview := {withWages with currentIncome := some fullSalary}
private def contradictoryWages : OrdinaryReview := {withWages with
  currentIncome := some {fullSalary with deficit.remainingShortfallEstablished := .yes}}
private def prior : FormerClaimEnded := ⟨parties,"Weggefallener Unterhalt nach § 1575",.training,.known 525,.yes,.yes⟩
private def wrongPrior : FormerClaimEnded := {prior with ground := .employment}
private def priorNotLost : FormerClaimEnded := {prior with legalConditionsOfThisGroundActuallyCeased := .no}
private def otherwiseLost : HistoricalIncomeLoss :=
  ⟨parties,{work with assessedAt := 435},435,.known 552,.yes,.yes,.yes,.yes,.nothing .yes,.yes,.unknown⟩
private def pastIncome : CoverageBasis := .sustainablySecured work.job 435 552
private def partialCoverage : HistoricalIncomeLoss := {otherwiseLost with
  sustained := .portion .yes ⟨parties,600,pastIncome,.yes,some {wageLevel with basis := pastIncome,coveredCents := 80000}⟩}
private def contradictoryPartial : HistoricalIncomeLoss := {partialCoverage with
  sustained := .portion .yes ⟨parties,600,pastIncome,.yes,some {wageLevel with basis := pastIncome,coveredCents := 0}⟩}
private def portionOpen : HistoricalIncomeLoss := {partialCoverage with sustained := .portion .yes {openDeficit with basis := pastIncome}}
private def foreignPastIncome : HistoricalIncomeLoss := {partialCoverage with
  sustained := .portion .yes ⟨parties,600,pastIncome,.yes,some wageLevel⟩}
private def failedEfforts : HistoricalIncomeLoss := {otherwiseLost with creditorTookLegallyRelevantEffortsToSecureMaintenance := .no}
private def futureLoss : HistoricalIncomeLoss := {otherwiseLost with lost := .known 601}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 36000
set_option maxHeartbeats 220000000

theorem employment_and_needed_qualification_have_separate_requirements :
    (work.appropriateAt assessed 600).established ∧ (unsuitable.appropriateAt assessed 600).established false ∧
    (unfair.appropriateAt assessed 600).established false ∧ openGuard (unsorted.appropriateAt assessed 600) ∧
    (currentlyUnqualified.appropriateAt assessed 600).established false ∧
    (course.obligation assessed).established ∧ openGuard (uncertainCourse.obligation assessed) ∧
    (({course with necessaryForTakingUpThisAppropriateOccupation := .no} : QualificationDuty).obligation assessed).established false :=
  by decide

theorem inability_to_find_work_needs_the_documented_uncovered_legal_extent :
    (unemployed.searchGround assessed).established ∧
    openGuard (({unemployed with earlier := earlierUnknown} : OrdinaryReview).searchGround assessed) ∧
    (({unemployed with earlier := earlierEstablished} : OrdinaryReview).searchGround assessed).established false ∧
    (({unemployed with search := some {noJob with unableToFindAppropriateEmploymentForThisExtent := .no}} : OrdinaryReview).searchGround assessed).established false :=
  by decide

theorem income_supplement_requires_appropriate_work_and_verified_difference :
    (withWages.differential assessed).established ∧ (withWages.differentialAmount assessed).established ∧
    withWages.amountCents assessed = some 88000 ∧ (adequateWages.differential assessed).established false ∧
    openGuard (wagesFromAnotherJob.differential assessed) ∧
    (withoutAmounts.differential assessed).established ∧ openGuard (withoutAmounts.differentialAmount assessed) ∧
    disputed (contradictoryWages.differential assessed) ∧
    (({withWages with currentIncome := some {paid with occupation := unsuitable}} : OrdinaryReview).differential assessed).established false :=
  by decide

theorem renewal_needs_a_qualifying_established_earlier_ground_that_actually_ended :
    (unemployed.renewed assessed prior false).established ∧ (withWages.renewed assessed prior true).established ∧
    (unemployed.renewed assessed wrongPrior false).established false ∧
    (unemployed.renewed assessed priorNotLost false).established false ∧
    openGuard (unemployed.renewed assessed {prior with ended := {}} false) :=
  by decide

theorem lost_income_and_sustainable_partial_support_are_checked_through_time :
    (otherwiseLost.noSustainedIncome assessed).established ∧ (otherwiseLost.partial assessed).established false ∧
    (failedEfforts.noSustainedIncome assessed).established false ∧ (futureLoss.noSustainedIncome assessed).established false ∧
    (partialCoverage.noSustainedIncome assessed).established false ∧ (partialCoverage.partial assessed).established ∧
    (partialCoverage.partialAmount assessed).established ∧
    partialCoverage.amountCents assessed = some 80000 ∧ disputed (contradictoryPartial.partial assessed) ∧
    (portionOpen.partial assessed).established ∧ openGuard (portionOpen.partialAmount assessed) ∧
    (foreignPastIncome.partial assessed).established ∧ openGuard (foreignPastIncome.partialAmount assessed) :=
  by decide

private def demo (id story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ERW-" ++ id,story,results,some 600,[],[]⟩

def cases : List PackageCase := [
  demo "ANGEMESSENE-TAETIGKEIT-UND-QUALIFIKATION" "Für die konkrete Arbeit werden Ausbildung, Fähigkeiten, beruflicher Hintergrund, Alter, Gesundheit und eheliche Verhältnisse abgeglichen. Unter den gesetzlichen Voraussetzungen ist eine zumutbare Qualifikation zu absolvieren. Eine ungeklärte Erfolgsprognose bleibt offen."
    ([employmentDuty assessed,work.rule assessed,unsuitable.rule assessed,unfair.rule assessed,unsorted.rule assessed,
      currentlyUnqualified.rule assessed,course.rule assessed,uncertainCourse.rule assessed]),
  demo "ARBEITSSUCHE-UND-UNGEDECKTER-TEIL" "Für einen bestimmt geprüften Unterhaltsteil findet die geschiedene Person nachweislich keine angemessene Tätigkeit. Vorrangiger Unterhalt ist belegt, ausgeschlossen oder unbekannt. Nur für den konkret anderweitig nicht gedeckten Teil greift die Regel."
    (unemployed.rules assessed ++
      ({unemployed with earlier := earlierUnknown} : OrdinaryReview).rules assessed ++
      ({unemployed with earlier := earlierEstablished} : OrdinaryReview).rules assessed),
  demo "ARBEITSEINKOMMEN-UND-AUFSTOCKUNG" "Angemessene Arbeit deckt bei 72.000 Cent anrechenbaren Einkünften und 160.000 Cent vollem Unterhalt noch nicht den ganzen Bedarf. Die Differenz beträgt 88.000 Cent. Bei vollständig gedecktem Bedarf ist sie ausgeschlossen, bei fehlender Höhe bleibt die Bezifferung offen."
    (withWages.rules assessed ++ withoutAmounts.rules assessed ++ adequateWages.rules assessed ++ contradictoryWages.rules assessed ++ wagesFromAnotherJob.rules assessed),
  demo "ANSCHLUSS-AN-WEGGEFALLENEN-UNTERHALT" "Ausbildungsunterhalt war konkret geschuldet und seine Voraussetzungen sind weggefallen. Fehlende Arbeit oder eine Einkommensdifferenz können Anschlussunterhalt tragen. Der Wegfall eines anderen Anspruchs ersetzt diesen Nachweis nicht."
    (unemployed.rules assessed (some prior) ++ withWages.rules assessed (some prior) ++
      unemployed.rules assessed (some wrongPrior) ++ unemployed.rules assessed (some priorNotLost)),
  demo "VERLUST-VORHERIGER-EINKUENFTE-UND-TEILDECKUNG" "Angemessenes Einkommen geht trotz nachgewiesener Bemühung verloren. Ein belegter bislang nicht nachhaltig gedeckter Bedarf und eine nur teilweise nachhaltige Deckung werden unterschieden. 80.000 Cent nachhaltige Deckung ergeben bei 160.000 Cent vollem Bedarf einen Unterschied von 80.000 Cent."
    (otherwiseLost.rules assessed ++ partialCoverage.rules assessed ++ failedEfforts.rules assessed ++
      portionOpen.rules assessed ++ contradictoryPartial.rules assessed ++ foreignPastIncome.rules assessed)]

def package : Package := ⟨"post-divorce-employment","Unterhalt bei Erwerbssuche, Einkommensdifferenz und Qualifikation nach §§ 1573–1574 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceEmploymentCases
