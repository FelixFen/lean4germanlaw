import GermanLegalLean.Statutes.BGB.PostDivorceTraining

namespace GermanLegalLean.BGB.PostDivorceTrainingCases

open PostDivorceTraining
open PostDivorceCare (ClaimKey Review)
open PostDivorceEmployment (Employment QualificationDuty EarlierEntitlements LegalAmounts Shortfall CurrentWorkIncome OrdinaryReview)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe P3","Ida Hoff","Halim Leitner"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung H8","Familiengericht",110,820,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Unterhaltsteil P10"⟩
private def petition : DivorceRequirements.Petition := ⟨spouses,court.proceeding,"Antrag A04",spouses.first,.known 210,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Beschluss B27",.known 300,.known 340,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,600,.yes⟩
private def work : Employment := ⟨parties,"Arbeit Q8",600,⟨.no,.no,.yes,.yes,.yes⟩,⟨.yes,.yes,.no⟩⟩
private def qualification : QualificationDuty :=
  ⟨parties,600,.education,"Berufsausbildung K34",work,.unknown,.yes,.yes,.yes⟩
private def training : Program := ⟨qualification,.known 431,.yes,.yes,.yes⟩
private def omission : InterruptedEducation :=
  ⟨parties,"Ursprünglich geplante Ausbildung R4",.vocational,.notStarted (.known 108),.expectingThisMarriage .yes,.yes,.unknown⟩
private def interruption : InterruptedEducation := {omission with
  action := .abandoned (.known 171)
  phase := .duringThisMarriage .unknown}
private def finish : CourseLimit := ⟨parties,qualification.course,431,650,.yes,.noneApplicable .yes⟩
private def school : EducationMaintenance := ⟨training,.initial omission,finish⟩
private def restarted : EducationMaintenance := {school with route := .initial interruption}
private def badTiming : EducationMaintenance := {school with route := .initial {omission with action := .notStarted (.known 171)}}
private def initialAlternativeDate : Review := {assessed with claimedAt := 675}
private def atDate (e : EducationMaintenance) (t : Tick) : EducationMaintenance :=
  {e with program.qualification.assessedAt := t, program.qualification.occupation.assessedAt := t}
private def delayed : EducationMaintenance := {atDate school 675 with limit.delay := .adjusted 690 .yes .yes}
private def badAdjustment : EducationMaintenance := {delayed with limit.delay := .adjusted 640 .yes .yes}
private def uncertainDelay : EducationMaintenance := {delayed with limit.delay := .adjusted 690 .yes .unknown}
private def restoring : EducationMaintenance := {school with
  route := .remedy "Ehebedingter Wegfall einer nachgewiesenen Berufsperspektive" .yes .yes
  program.qualification.planned := .furtherEducation}
private def retraining : EducationMaintenance := {restoring with program.qualification.planned := .retraining}
private def wrongCause : EducationMaintenance := {retraining with route := .remedy "Anders begründeter Nachteil" .no .yes}
private def subsequent : SubsequentEmployment :=
  ⟨parties,qualification.course,.known 580,"Neuer Abschluss N27",.yes,.yes,.yes,.unknown,work.job,.yes,.yes⟩
private def sameTick : SubsequentEmployment := {subsequent with ended := .known 600}
private def earlier : EarlierEntitlements := ⟨parties,600,.no,.no,.no⟩
private def wages : LegalAmounts := ⟨parties,600,.currentEmployment work.job,170000,125000,.yes,.yes⟩
private def deficit : Shortfall := ⟨parties,600,.currentEmployment work.job,.yes,some wages⟩
private def income : CurrentWorkIncome := ⟨work,.yes,deficit⟩
private def supplemental : OrdinaryReview := ⟨earlier,none,some income⟩
private def otherEmployment : OrdinaryReview := {supplemental with currentIncome := some {income with occupation.job := "Fremde Arbeit X"}}
private def hardship : OtherHardship := ⟨parties,600,"Außergewöhnlicher konkret rechtlich geprüfter Grund N26",.yes,.yes,.no,.yes,.yes⟩
private def purelyDivorce : OtherHardship := {hardship with reasonReliedOnSolelyBecauseItCausedMarriageBreakdown := .yes}
private def weighsUnknown : OtherHardship := {hardship with interestsOfBothSpousesWereCompared := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 39000
set_option maxHeartbeats 250000000

theorem ordinary_training_qualification_needs_the_actual_marriage_link_and_prompt_start :
    (school.applies assessed).established ∧ (restarted.applies assessed).established ∧
    (badTiming.applies assessed).established false ∧
    (({school with program.startedAsSoonAsLegallyPossible := .no} : EducationMaintenance).applies assessed).established false ∧
    openGuard (({school with program.qualification.successfulCompletionCanReasonablyBeExpected := .unknown} :
      EducationMaintenance).applies assessed) :=
  by decide

theorem duration_can_extend_for_proved_marriage_delay_and_is_not_guessed :
    ((atDate school 675).applies initialAlternativeDate).established false ∧ (delayed.applies initialAlternativeDate).established ∧
    hasDispute (badAdjustment.applies initialAlternativeDate) ∧ openGuard (uncertainDelay.applies initialAlternativeDate) :=
  by decide

theorem remedial_training_has_separate_marriage_cause_and_suitable_measure :
    (restoring.applies assessed).established ∧ (retraining.applies assessed).established ∧
    (wrongCause.applies assessed).established false ∧
    (({restoring with program.qualification.planned := .education} : EducationMaintenance).applies assessed).established false :=
  by decide

theorem new_qualification_changes_only_the_designated_subsequent_1573_assessment :
    (supplemental.differential assessed).established false ∧
    (subsequent.excludesHigherLevel assessed).established ∧
    (subsequent.supplement supplemental assessed).established ∧
    subsequent.supplementAmount supplemental assessed = some 45000 ∧
    openGuard (subsequent.supplement otherEmployment assessed) ∧
    (({subsequent with supportActuallyRequestedUnder1573 := .no} : SubsequentEmployment).supplement supplemental assessed).established false ∧
    openGuard (sameTick.excludesHigherLevel assessed) ∧
    (({sameTick with requestedAfterEndingWithinSameTick := .yes} : SubsequentEmployment).excludesHigherLevel assessed).established :=
  by decide

theorem another_serious_reason_does_not_follow_merely_from_marital_breakdown :
    (hardship.ground assessed).established ∧ (purelyDivorce.ground assessed).established false ∧
    openGuard (weighsUnknown.ground assessed) ∧
    (({hardship with denyingSupportWouldBeGrosslyInequitable := .no} : OtherHardship).ground assessed).established false :=
  by decide

private def demo (name story : String) (results : List (Branch String)) (date : Tick := 600) : PackageCase :=
  ⟨"AUS-" ++ name,story,results,some date,[],[]⟩

def cases : List PackageCase := [
  demo "RECHTZEITIGE-AUFNAHME-DER-AUSBILDUNG" "Eine bereits in Erwartung der Ehe nicht begonnene oder während der Ehe abgebrochene Ausbildung wird so bald wie möglich aufgenommen. Ein zu spät als vorehelich beschriebenes Ereignis und die günstig erwartete Beendigung der Maßnahme werden getrennt geprüft."
    (school.rules assessed ++ restarted.rules assessed ++ badTiming.rules assessed ++
      ({school with program.qualification.successfulCompletionCanReasonablyBeExpected := .unknown} : EducationMaintenance).rules assessed),
  demo "UEBLICHE-DAUER-UND-EHEBEDINGTE-VERZOEGERUNG" "Die Fallakte nennt das rechtlich bestimmte gewöhnliche Ende 650 und das ggf. berücksichtigte spätere Ende 690. An Marke 675 trägt nur eine belegte berücksichtigte Verlängerung. Fehlerhaft behauptete und ungewisse Verzögerungen bleiben sichtbar."
    ((atDate school 675).rules initialAlternativeDate ++ delayed.rules initialAlternativeDate ++
      badAdjustment.rules initialAlternativeDate ++ uncertainDelay.rules initialAlternativeDate) 675,
  demo "FORTBILDUNG-UND-UMSCHULUNG-ZUM-NACHTEILSAUSGLEICH" "Fortbildung und Umschulung gleichen eine konkret als ehebedingt beurteilte Benachteiligung aus. Ein anderer Nachteil erfüllt diese Voraussetzung auch bei positiver Abschlussprognose nicht."
    (restoring.rules assessed ++ retraining.rules assessed ++ wrongCause.rules assessed),
  demo "FOLGEANSPRUCH-OHNE-NEUEN-AUSBILDUNGSSTAND" "Beim späteren Aufstockungsbegehren bleibt der neu erreichte Ausbildungsstand der konkret abgeschlossenen Maßnahme außer Betracht. Nach der so angepassten Prüfung sind 45.000 Cent Aufstockungsunterhalt ausgewiesen. Die gewöhnliche Prüfung und eine fremde Arbeitsakte ergeben andere Befunde."
    (supplemental.rules assessed ++ subsequent.rules work assessed ++
      [subsequent.supplementRule supplemental assessed,subsequent.supplementRule otherEmployment assessed] ++
      sameTick.rules work assessed),
  demo "SONSTIGER-SCHWERWIEGENDER-GRUND-UND-BEIDERSEITIGE-BELANGE" "Der gesetzlich andere schwerwiegende Grund und das unter beiderseitigen Belangen grob unbillige Versagen sind getrennte Voraussetzungen. Eine Einordnung lediglich als Auslöser des Scheiterns trägt diesen Unterhalt nicht."
    (hardship.rules assessed ++ purelyDivorce.rules assessed ++ weighsUnknown.rules assessed)]

def package : Package := ⟨"post-divorce-training-and-hardship","Ausbildungsunterhalt und sonstige schwerwiegende Gründe nach §§ 1575–1576 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceTrainingCases
