import GermanLegalLean.Statutes.BGB.PackageTravelLimitation
import GermanLegalLean.Statutes.BGB.PackageTravelDefectsCases

namespace GermanLegalLean.BGB.PackageTravelLimitationCases

open Std.Time
open Deadlines (Date)
open PackageTravelContracts (Trip caseFor finding)
open PackageTravelContractCases (rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking)
open PackageTravelDefectsCases (inaccessible confirmed)
open PackageTravelLimitation

def date := PlainDate.ofYearMonthDayClip
def agreedEnd := date 2031 9 15
def beforePossibleEnd := date 2033 9 14
def disputedEnd := date 2033 9 15
def afterBothEndings := date 2033 9 16
def modifiedFirstLateDay := date 2033 10 8

def beforeTrip : Trip := {expedition with asOf := 2010268800}
def boundaryTrip : Trip := {expedition with asOf := 2010355200}
def afterTrip : Trip := {expedition with asOf := 2010441600}
def calendar : Calendar := ⟨rider.id,.found agreedEnd,.yes,.found afterBothEndings,.yes,.openBasis,.other,[]⟩
def before : Calendar := {calendar with dayOfAssessment := .found beforePossibleEnd}
def atUncertainEdge : Calendar := {calendar with dayOfAssessment := .found disputedEnd}
def damage : Claim := ⟨rider.id,"Ersatz notwendiger Mehrkosten S14",inaccessible,.damages,.yes⟩
def usualHistory : Adjustments := .regularEndUnchanged .yes
def suspended : Adjustments := .assessedModifiedBoundary (.found modifiedFirstLateDay) .yes

set_option maxRecDepth 4096
set_option maxHeartbeats 38000000

theorem statutory_period_is_two_years_for_asserted_remedy_claims_including_wasted_expenses :
    durationYears = 2 ∧
    (damage.specialPeriodApplies booking afterTrip).established ∧
    ({damage with kind := .wastedExpenses}.specialPeriodApplies booking afterTrip).established ∧
    ({damage with kind := .powerToTerminate}.specialPeriodApplies booking afterTrip).established false ∧
    ({damage with kind := .reductionByOperationOfLaw}.specialPeriodApplies booking afterTrip).established false ∧
    ({damage with defect := confirmed}.specialPeriodApplies booking afterTrip).established false ∧
    openIssue ({damage with actuallyArisesForThisDefect := .unknown}.specialPeriodApplies booking afterTrip) := by decide

theorem scheduled_end_controls_and_the_two_start_readings_disagree_only_at_this_boundary :
    (calendar.startDayIdentified booking).established ∧
    ({calendar with dayOfAssessment := .unknown,assessmentDayLegallyMappedToReferenceTime := .unknown}.startDayIdentified
      booking).established ∧
    ({calendar with startReading := .endDayExcluded}.regularFirstDayAfter agreedEnd) = some afterBothEndings ∧
    ({calendar with startReading := .endDayCountedFromStart}.regularFirstDayAfter agreedEnd) = some disputedEnd ∧
    (damage.elapsed calendar usualHistory booking afterTrip).established ∧
    openIssue (damage.elapsed atUncertainEdge usualHistory booking boundaryTrip) ∧
    (damage.elapsed {atUncertainEdge with startReading := .endDayExcluded} usualHistory booking boundaryTrip).established false ∧
    (damage.elapsed {atUncertainEdge with startReading := .endDayCountedFromStart} usualHistory booking boundaryTrip).established ∧
    (damage.elapsed before usualHistory booking beforeTrip).established false := by decide

theorem no_record_is_not_no_tolling_and_a_changed_boundary_remains_distinct :
    openIssue (damage.elapsed calendar .unknown booking afterTrip) ∧
    (damage.elapsed calendar suspended booking afterTrip).established false ∧
    (damage.elapsed {calendar with dayOfAssessment := .found modifiedFirstLateDay} suspended booking
      {afterTrip with asOf := 2012342400}).established ∧
    openIssue (damage.elapsed {calendar with workingDayTreatment := .unknown} usualHistory booking afterTrip) ∧
    openIssue (damage.elapsed {calendar with scheduledFinalDay := .unknown} usualHistory booking afterTrip) := by decide

private def reviewCase (id description : String) (t : Trip) (c : Calendar) (history : Adjustments := usualHistory)
    (q : Claim := damage) : PackageCase := caseFor t id description [
  finding t "two-year-period-applies" [durationSource]
    "Auf diesen festgestellten Anspruch wegen Reisemangels findet die Zweijahresfrist Anwendung." (q.specialPeriodApplies booking t),
  finding t "scheduled-end-day-of-package-identified" [startSource]
    "Der vertraglich vorgesehene letzte Reisetag ist der gesetzliche Ausgangstag." (c.startDayIdentified booking),
  finding t "two-year-period-expired" [startSource,durationSource]
    "Die konkret geprüfte Frist ist unter Berücksichtigung bekannter Friständerungen abgelaufen." (q.elapsed c history booking t)]

def cases : List PackageCase := [
  reviewCase "651j-ZWEI-JAHRE-AB-VERTRAGLICHEM-REISEENDE" "Das vereinbarte Reiseende und das Ablaufdatum sind trotz früherer Rückkehr anhand der Vertragsdaten geprüft."
    afterTrip calendar,
  reviewCase "651j-VOR-FRISTABLAUF" "Die Frist ist unter beiden Berechnungsannahmen noch nicht abgelaufen."
    beforeTrip before,
  reviewCase "651j-GRENZTAG-BERECHNUNGSANNAHME-OFFEN" "Die Lesarten zum Umgang mit dem Ausgangstag führen am Grenztag zu unterschiedlichen Ergebnissen."
    boundaryTrip atUncertainEdge,
  reviewCase "651j-GRENZTAG-VERGLEICHSPROFIL-EREIGNISTAG" "Die Vergleichsannahme rechnet den Ausgangstag nicht mit."
    boundaryTrip {atUncertainEdge with startReading := .endDayExcluded},
  reviewCase "651j-GRENZTAG-VERGLEICHSPROFIL-TAGESANFANG" "Die Vergleichsannahme rechnet den Ausgangstag als ersten Tag mit."
    boundaryTrip {atUncertainEdge with startReading := .endDayCountedFromStart},
  reviewCase "651j-FRISTEINFLUSS-OFFEN" "Enddatum und Standardzeitraum sind belegt. Ob der konkrete Ablauf beeinflusst wurde, bleibt offen."
    afterTrip calendar .unknown,
  reviewCase "651j-GEAENDERTER-FRISTABLAUF" "Für genau diesen Anspruch bestimmt ein gesondert belegter Fristeinfluss eine spätere Ablaufgrenze."
    afterTrip calendar suspended,
  reviewCase "651j-VERGEBLICHE-AUFWENDUNGEN" "Der anhand des Reisemangels entstandene Anspruch auf vergebliche Aufwendungen fällt unter die Sonderfrist."
    afterTrip calendar usualHistory {damage with kind := .wastedExpenses},
  reviewCase "651j-KUENDIGUNGSGESTALTUNGSRECHT" "Geprüft wird die Kündigung als Gestaltung und kein aus ihr folgender Anspruch."
    afterTrip calendar usualHistory {damage with kind := .powerToTerminate}]

def package : Package := ⟨"package-travel-limitation","Sonderverjährung bei Reisemängeln nach § 651j BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelLimitationCases
