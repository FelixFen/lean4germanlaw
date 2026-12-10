import GermanLegalLean.Statutes.BGB.PostDivorceEmployment

namespace GermanLegalLean.BGB.PostDivorceTraining

open FamilySupport
open PostDivorceCare (ClaimKey Review TrainingKind)
open PostDivorceEmployment (Employment QualificationDuty)
open KinshipAndParentage (Event)

abbrev educationSource := "bgb.1575.1.1.education-omitted-in-expectation-of-or-during-marriage"
abbrev durationSource := "bgb.1575.1.2.limit-to-ordinary-training-period-considering-marital-delays"
abbrev remedySource := "bgb.1575.2.1.corresponding-training-to-remedy-disadvantages-caused-by-marriage"
abbrev subsequentSource := "bgb.1575.3.1.disregard-new-higher-level-when-assessing-appropriate-work-for-subsequent-1573-claim"
abbrev hardshipSource := "bgb.1576.1.other-serious-reasons-and-gross-inequity-of-denial"
abbrev breakdownSource := "bgb.1576.2.reason-not-sufficient-solely-for-causing-marital-breakdown"

inductive EarlierCourseKind where
  | school | vocational
  deriving Repr

inductive GapAction where
  | notStarted (whenOpportunityWasOmitted : Event)
  | abandoned (whenProgramWasAbandoned : Event)
  deriving Repr

def GapAction.event : GapAction → Event
  | .notStarted e | .abandoned e => e

inductive MaritalPhase where
  | expectingThisMarriage (legallyInExpectationOfIt : Evidence)
  | duringThisMarriage (legallyWithinMarriageAtSameTemporalBoundary : Evidence)
  deriving Repr

structure InterruptedEducation where
  subject : ClaimKey
  previousCourse : String
  kind : EarlierCourseKind
  action : GapAction
  phase : MaritalPhase
  resumedCourseCorrespondsToOmittedOrAbandonedEducation : Evidence := .unknown
  interruptionPrecedesResumptionWithinSameTick : Evidence := .unknown
  deriving Repr

def InterruptedEducation.qualified (h : InterruptedEducation) (r : Review) (newStart : Tick) : Guard :=
  if h.subject != r.key then gap educationSource "Früherer Bildungsweg, seine Unterbrechung und das gegenwärtige Begehren gehören zu derselben Person und Ehe"
  else .all [
    .check "Die damals nicht aufgenommene oder abgebrochene Schul- oder Berufsausbildung ist konkret bezeichnet"
      !h.previousCourse.isEmpty,
    h.action.event.byCutoff educationSource "Die konkrete Ausbildung wurde zum belegten Zeitpunkt nicht aufgenommen oder abgebrochen"
      r.claimedAt,
    fact educationSource "Die jetzt aufgenommene Ausbildung setzt die frühere fort oder entspricht ihr rechtlich"
      h.resumedCourseCorrespondsToOmittedOrAbandonedEducation,
    match h.action.event.time,r.ruling.legallyEffectiveFinality.time with
    | some interrupted,some marriageEnds => .all [
      (if interrupted == newStart then fact educationSource "Die Unterbrechung liegt innerhalb derselben Marke vor der Wiederaufnahme"
          h.interruptionPrecedesResumptionWithinSameTick
       else .check "Die frühere Unterbrechung liegt vor der tatsächlichen Aufnahme der Ausbildung" (interrupted < newStart)),
      match h.phase with
      | .expectingThisMarriage confirmed => .all [
        .check "Die Unterbrechung in Erwartung der konkreten Ehe liegt zeitlich vor ihrer Eheschließung" (interrupted ≤ r.divorce.marriageBegan),
        fact educationSource "Die frühere Ausbildung wurde in rechtlich begründeter Erwartung der später geschlossenen konkreten Ehe unterbrochen"
          confirmed]
      | .duringThisMarriage sameBoundary => .all [
        .check "Der konkret bezeichnete Zeitpunkt liegt zwischen dem Beginn dieser Ehe und der Rechtskraft der Scheidung"
          (r.divorce.marriageBegan ≤ interrupted && interrupted ≤ marriageEnds),
        if interrupted == r.divorce.marriageBegan || interrupted == marriageEnds then
          fact educationSource "Die Bildungsunterbrechung liegt rechtlich innerhalb desselben Ehebestands an der gemeinsamen Zeitmarke" sameBoundary
        else .top]]
    | _,_ => gap educationSource "Datum der Unterbrechung und ihre Lage zum Bestand derselben Ehe sind belegt"]

structure Program where
  qualification : QualificationDuty
  began : Event
  activeAtClaimTime : Evidence := .unknown
  startedAsSoonAsLegallyPossible : Evidence := .unknown
  aimsAtAppropriateEmploymentSustainablySupportingThisSpouse : Evidence := .unknown
  deriving Repr

def Program.inProgress (p : Program) (r : Review) (source : String) : Guard := .all [
  r.need,p.qualification.projectedAppropriate r,
  p.began.byCutoff source "Die konkret bezeichnete Ausbildung, Fortbildung oder Umschulung ist tatsächlich aufgenommen" r.claimedAt,
  fact source "Die konkret bezeichnete Maßnahme wird im geprüften Unterhaltszeitraum tatsächlich durchgeführt" p.activeAtClaimTime,
  fact source "Die Maßnahme ist so bald aufgenommen worden, wie dies in der Lage der Eheperson rechtlich möglich war"
    p.startedAsSoonAsLegallyPossible,
  fact source "Die Maßnahme zielt auf die konkret angemessene und den Unterhalt nachhaltig sichernde Erwerbstätigkeit"
    p.aimsAtAppropriateEmploymentSustainablySupportingThisSpouse,
  fact source "Ein erfolgreicher Abschluss gerade dieser Maßnahme ist nach der geprüften Prognose zu erwarten"
    p.qualification.successfulCompletionCanReasonablyBeExpected]

inductive Delay where
  | noneApplicable (absenceOfQualifyingMaritalDelayEstablished : Evidence)
  | adjusted (extendedUntil : Tick) (marriageCausedThisSpecificDelay : Evidence) (adjustedEndLegallyCalculated : Evidence)
  | unknown | disputed
  deriving Repr

structure CourseLimit where
  subject : ClaimKey
  program : String
  beganAt : Tick
  customaryCompletionUntil : Tick
  endOfOrdinaryCompletionPeriodLegallyCalculated : Evidence := .unknown
  delay : Delay := .unknown
  deriving Repr

def CourseLimit.within (l : CourseLimit) (p : Program) (r : Review) : Guard :=
  if l.subject != r.key || l.program != p.qualification.course || p.began.time != some l.beganAt then
    gap durationSource "Ausbildungszeit und mögliche ehebedingte Verzögerung gehören zur konkret aufgenommenen Maßnahme"
  else if l.endOfOrdinaryCompletionPeriodLegallyCalculated == .yes && l.customaryCompletionUntil ≤ l.beganAt then
    fact durationSource "Das eingegebene Ende der gewöhnlichen Bildungszeit widerspricht dem konkreten Ausbildungsbeginn" .disputed
  else
    let ordinary := if l.endOfOrdinaryCompletionPeriodLegallyCalculated == .yes then .all [
      fact durationSource "Die übliche Ausbildungsdauer ist für diese Maßnahme rechtlich ermittelt" .yes,
      .check "Der Prüfzeitpunkt liegt noch vor dem rechtlich bestimmten Ende der üblichen Dauer"
        (r.claimedAt < l.customaryCompletionUntil)]
      else fact durationSource "Die übliche Ausbildungsdauer ist als zeitliche Obergrenze rechtlich ermittelt"
        (if l.endOfOrdinaryCompletionPeriodLegallyCalculated == .disputed then .disputed else .unknown)
    let extended := match l.delay with
      | .noneApplicable evidence => fact durationSource "Eine weitere berücksichtigungsfähige ehebedingte Verzögerung bleibt möglich"
          (absentEvidence evidence)
      | .adjusted lastAllowed married proved =>
        if lastAllowed ≤ l.beganAt ||
            (l.endOfOrdinaryCompletionPeriodLegallyCalculated == .yes && lastAllowed < l.customaryCompletionUntil) then
          fact durationSource "Der behauptete berücksichtigte Verzögerungszeitraum endet vor dem gewöhnlichen Ausbildungsende" .disputed
        else .all [
          fact durationSource "Die für dieselbe Ausbildung angesetzte Verzögerung wurde durch die Ehe verursacht" married,
          if proved == .yes then .all [
            fact durationSource "Die rechtlich berücksichtigte ehebedingte Verzögerung ist in das spätere Ende eingerechnet" .yes,
            .check "Der geprüfte Zeitpunkt liegt vor dem rechtlich angepassten Höchstende" (r.claimedAt < lastAllowed)]
          else fact durationSource "Die gesetzlich zulässige verlängerte Höchstdauer ist ermittelt"
            (if proved == .disputed then .disputed else .unknown)]
      | .unknown => gap durationSource "Ob nach gewöhnlicher Ausbildungsdauer weitere ehebedingte Verzögerungen zu berücksichtigen sind"
      | .disputed => fact durationSource "Die auf dieselbe Ausbildung bezogene ehebedingte Verzögerung ist streitig" .disputed
    .all [.check "Die beanspruchte Ausbildungszeit liegt seit Beginn derselben Maßnahme" (l.beganAt ≤ r.claimedAt),
      .any [ordinary,extended]]

inductive EducationRoute where
  | initial (history : InterruptedEducation)
  | remedy (concreteDisadvantage : String) (sufferedBecauseOfThisMarriage : Evidence) (thisMeasureCompensatesThatDisadvantage : Evidence)
  deriving Repr

def EducationRoute.qualified (a : EducationRoute) (p : Program) (r : Review) : Guard :=
  match a,p.qualification.planned with
  | .initial history,.education =>
    match p.began.time with
    | some started => history.qualified r started
    | none => gap educationSource "Rechtlich rechtzeitige Aufnahme gerade dieser Ausbildung ist zeitlich zugeordnet"
  | .remedy reason causal suits,.furtherEducation | .remedy reason causal suits,.retraining => .all [
    .check "Der durch die Ehe entstandene konkrete Nachteil ist benannt" !reason.isEmpty,
    fact remedySource "Der bezeichnete Nachteil ist rechtlich auf genau diese Ehe zurückzuführen" causal,
    fact remedySource "Diese Fortbildung oder Umschulung dient dem Ausgleich dieses konkret zugeordneten Nachteils" suits]
  | _,_ => .bottom

def EducationRoute.source : EducationRoute → String
  | .initial _ => educationSource
  | .remedy .. => remedySource

structure EducationMaintenance where
  program : Program
  route : EducationRoute
  limit : CourseLimit
  deriving Repr

def EducationMaintenance.applies (a : EducationMaintenance) (r : Review) : Guard := .all [
  a.program.inProgress r a.route.source,a.route.qualified a.program r,a.limit.within a.program r]

def EducationMaintenance.rules (a : EducationMaintenance) (r : Review) : List (Branch String) :=
  let qualifiers := [a.route.source,durationSource,PostDivorceCare.limitedSource,
    PostDivorceEmployment.qualificationSource,PostDivorceEmployment.suitableSource]
  [emit "post-divorce-education-maintenance-at-qualifying-training" r.key.portion
      "Der rechtlich zugeordnete Ausbildungsgrund trägt den nachehelichen Unterhalt innerhalb der geprüften Höchstdauer."
      qualifiers (a.applies r) (some r.claimedAt),
   emit "post-divorce-education-maintenance-time-cap" a.program.qualification.course
      "Die gewöhnliche Dauer einschließlich konkret berücksichtigter ehebedingter Verzögerung lässt den geprüften Zeitpunkt zu."
      [durationSource] (a.limit.within a.program r) (some r.claimedAt)]

structure SubsequentEmployment where
  subject : ClaimKey
  course : String
  ended : Event
  higherEducationAttainedThroughThisCourse : String
  legallyHigherLevelActuallyAttained : Evidence := .unknown
  completionConcernedQualifyingEducationTrainingOrRetraining : Evidence := .unknown
  supportActuallyRequestedUnder1573 : Evidence := .unknown
  requestedAfterEndingWithinSameTick : Evidence := .unknown
  jobAssessedWithoutHigherLevel : String := ""
  assessedTrainingFitWithoutNewHigherLevel : Evidence := .unknown
  assessedSkillsFitWithoutCountingNewHigherLevel : Evidence := .unknown
  deriving Repr

def SubsequentEmployment.excludesHigherLevel (s : SubsequentEmployment) (r : Review) : Guard :=
  if s.subject != r.key then gap subsequentSource "Abgeschlossene Bildung, höherer Ausbildungsstand und Unterhaltsbegehren betreffen denselben Sachverhalt"
  else .all [r.scope subsequentSource,
    .check "Konkrete beendete Maßnahme und dadurch erreichter höherer Ausbildungsstand sind bezeichnet"
      (!s.course.isEmpty && !s.higherEducationAttainedThroughThisCourse.isEmpty),
    s.ended.byCutoff subsequentSource "Die Ausbildung, Fortbildung oder Umschulung wurde vor dem maßgeblichen Folgebegehren beendet" r.claimedAt,
    (match s.ended.time with
     | some ended =>
       if ended == r.claimedAt then
         fact subsequentSource "Das Folgebegehren liegt innerhalb derselben Marke nach der Beendigung der konkreten Bildungsmaßnahme"
           s.requestedAfterEndingWithinSameTick
       else .check "Die tatsächliche Maßnahme ist vor dem unterhaltsrechtlich relevanten Folgebegehren beendet" (ended < r.claimedAt)
     | none => gap subsequentSource "Reihenfolge zwischen Beendigung und konkret geprüftem Folgebegehren"),
    fact subsequentSource "Die konkret benannte Maßnahme war rechtlich einschlägige Ausbildung, Fortbildung oder Umschulung"
      s.completionConcernedQualifyingEducationTrainingOrRetraining,
    fact subsequentSource "Durch genau diese Ausbildung ist der bezeichnete höhere Ausbildungsstand tatsächlich erreicht"
      s.legallyHigherLevelActuallyAttained,
    fact subsequentSource "Für den konkreten Umfang geht es um das anschließende gesetzliche Unterhaltsbegehren nach § 1573"
      s.supportActuallyRequestedUnder1573]

def SubsequentEmployment.revisedOccupation (s : SubsequentEmployment) (e : Employment) : Employment :=
  { e with factors := {e.factors with
    correspondsToTraining := s.assessedTrainingFitWithoutNewHigherLevel
    correspondsToSkills := s.assessedSkillsFitWithoutCountingNewHigherLevel} }

def SubsequentEmployment.appropriateWithoutHigherLevel (s : SubsequentEmployment) (e : Employment) (r : Review) : Guard :=
  if s.jobAssessedWithoutHigherLevel != e.job then
    gap subsequentSource "Die Beurteilung anhand des früheren Ausbildungsstands betrifft gerade die bezeichnete Erwerbstätigkeit"
  else .all [s.excludesHigherLevel r,(s.revisedOccupation e).appropriateAt r r.claimedAt]

def SubsequentEmployment.revisedIncome (s : SubsequentEmployment) (o : PostDivorceEmployment.OrdinaryReview) :
    PostDivorceEmployment.OrdinaryReview :=
  {o with currentIncome := o.currentIncome.map fun w => {w with occupation := s.revisedOccupation w.occupation}}

def SubsequentEmployment.supplement (s : SubsequentEmployment) (o : PostDivorceEmployment.OrdinaryReview) (r : Review) : Guard :=
  match o.currentIncome with
  | some w => .all [s.appropriateWithoutHigherLevel w.occupation r,(s.revisedIncome o).differential r]
  | none => gap subsequentSource "Die konkrete Einkommensaufstockung nach § 1573 Absatz 2 wird nach Abschluss der Bildung beurteilt"

def SubsequentEmployment.supplementAmount (s : SubsequentEmployment) (o : PostDivorceEmployment.OrdinaryReview)
    (r : Review) : Option Nat :=
  if (s.supplement o r).established then (s.revisedIncome o).amountCents r else none

def SubsequentEmployment.rules (s : SubsequentEmployment) (e : Employment) (r : Review) : List (Branch String) :=
  [emit "post-divorce-do-not-count-higher-training-in-1573-follow-up" r.key.portion
      "Der in der beendeten Maßnahme erreichte höhere Ausbildungsstand zählt bei der Angemessenheit der Erwerbstätigkeit für dieses §-1573-Begehren nicht."
      [subsequentSource] (s.excludesHigherLevel r) (some r.claimedAt),
   emit "post-divorce-follow-up-work-appropriate-without-new-higher-training" e.job
      "Bei Prüfung dieses §-1573-Begehrens ist die bezeichnete Erwerbstätigkeit ohne Anrechnung des neu erreichten höheren Ausbildungsstands angemessen."
      [subsequentSource,PostDivorceEmployment.suitableSource,PostDivorceEmployment.circumstancesSource]
      (s.appropriateWithoutHigherLevel e r) (some r.claimedAt)]

def SubsequentEmployment.supplementRule (s : SubsequentEmployment) (o : PostDivorceEmployment.OrdinaryReview)
    (r : Review) : Branch String :=
  let outcome := match s.supplementAmount o r with
    | some cents => s!"Der unter Berücksichtigung von § 1575 Absatz 3 geprüfte Aufstockungsbetrag beträgt {cents} Cent."
    | none => "Der Aufstockungsgrund wird unter Berücksichtigung von § 1575 Absatz 3 geprüft."
  emit "post-divorce-supplement-after-disregarding-new-higher-training" r.key.portion outcome
    [subsequentSource,PostDivorceEmployment.differentialSource] (s.supplement o r) (some r.claimedAt)

structure OtherHardship where
  subject : ClaimKey
  atTime : Tick
  reason : String
  seriousOtherReasonLegallyEstablished : Evidence := .unknown
  employmentCannotBeExpectedDueToThisReasonForClaimedExtent : Evidence := .unknown
  reasonReliedOnSolelyBecauseItCausedMarriageBreakdown : Evidence := .unknown
  interestsOfBothSpousesWereCompared : Evidence := .unknown
  denyingSupportWouldBeGrosslyInequitable : Evidence := .unknown
  deriving Repr

def OtherHardship.reasonGuard (h : OtherHardship) (r : Review) : Guard :=
  if h.subject != r.key || h.atTime != r.claimedAt then gap hardshipSource "Grund, Erwerbserwartung und Billigkeit sind für dieselbe Unterhaltsfrage geprüft"
  else .all [
    .check "Der konkret geprüfte sonstige Grund ist bezeichnet" !h.reason.isEmpty,
    .deny (fact breakdownSource "Der Grund wird allein deshalb herangezogen, weil er zum Scheitern der Ehe geführt hat"
      h.reasonReliedOnSolelyBecauseItCausedMarriageBreakdown),
    fact hardshipSource "Der bezeichnete sonstige Grund ist nach der konkreten Bewertung schwerwiegend" h.seriousOtherReasonLegallyEstablished,
    fact hardshipSource "Aus genau diesem Grund kann gegenwärtig im konkret beanspruchten Umfang keine Erwerbstätigkeit erwartet werden"
      h.employmentCannotBeExpectedDueToThisReasonForClaimedExtent]

def OtherHardship.ground (h : OtherHardship) (r : Review) : Guard := .all [
  r.need,h.reasonGuard r,
  fact hardshipSource "Die Belange beider geschiedener Ehegatten sind bei der konkreten Lage berücksichtigt"
    h.interestsOfBothSpousesWereCompared,
  fact hardshipSource "Unter Berücksichtigung der beiderseitigen Belange wäre die Versagung dieses Unterhalts grob unbillig"
    h.denyingSupportWouldBeGrosslyInequitable]

def OtherHardship.rules (h : OtherHardship) (r : Review) : List (Branch String) :=
  [emit "post-divorce-other-serious-ground-independent-of-marital-breakdown" h.reason
      "Der gewichtige Grund für fehlende Erwerbserwartung ist unabhängig von seiner etwaigen Ursache für das Scheitern der Ehe gerechtfertigt."
      [hardshipSource,breakdownSource] (.all [r.scope hardshipSource,h.reasonGuard r]) (some r.claimedAt),
   emit "post-divorce-support-if-denial-grossly-inequitable-on-other-serious-ground" r.key.portion
      "Der geprüfte schwerwiegende Grund und die grob unbillige Versagung tragen nachehelichen Unterhalt im betrachteten Umfang."
      [hardshipSource,breakdownSource,PostDivorceCare.limitedSource] (h.ground r) (some r.claimedAt)]

end GermanLegalLean.BGB.PostDivorceTraining
