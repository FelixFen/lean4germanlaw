import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorceCareCases

open PostDivorceCare
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe R12","Mina König","Rico Dube"⟩
private def caseBefore : DivorceRequirements.Case := ⟨spouses,"Scheidung J9","Familiengericht",110,760,.no,.yes⟩
private def claimId : ClaimKey := ⟨spouses,caseBefore.proceeding,spouses.first,spouses.second,"Anspruchsteil S28"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,caseBefore.proceeding,"Antrag A8",spouses.second,.known 240,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨spouses,caseBefore.proceeding,caseBefore.familyCourt,petition.petition,
  "Scheidungsbeschluss B9",.known 309,.known 340,.yes,.unknown,.unknown⟩
private def at430 : Review := ⟨claimId,caseBefore,petition,ruling,430,.yes⟩
private def later : Review := {at430 with claimedAt := 570}
private def beforeDivorce : Review := {at430 with claimedAt := 330}
private def canSupportSelf : Review := {at430 with notAbleToSupportSelfInThisPortion := .no}
private def noKnownFinality : Review := {at430 with ruling.legallyEffectiveFinality := {}}
private def child : Child := ⟨claimId,"Gemeinschaftliches Kind L8",.known 210,.yes⟩
private def care : CareFacts := ⟨child,430,.yes,.no,.yes⟩
private def laterCare : CareFacts := {care with assessedAt := 570,creditorActuallyCaresForThisChild := .no,creditorActuallyRaisesThisChild := .yes}
private def window : ThreeYearPeriod := ⟨child.child,claimId,210,500,.yes⟩
private def childBase : ChildCareReview := ⟨care,window,none,none⟩
private def childInterest : ChildEquity := ⟨child.child,claimId,570,.yes,.yes,.yes⟩
private def parentsInterest : MaritalEquity := ⟨claimId,child.child,570,.yes,.yes,.yes,.yes⟩
private def childLater : ChildCareReview := ⟨laterCare,window,some childInterest,none⟩
private def parentsLater : ChildCareReview := {childLater with
  childEquity := some {childInterest with ongoingExtensionForThisExtentEquitable := .no}
  maritalEquity := some parentsInterest}
private def noJustification : ChildCareReview := {parentsLater with
  maritalEquity := some {parentsInterest with furtherExtensionForThisExtentEquitable := .no}}
private def careEnd : CareEnded := ⟨child,.known 470,.yes⟩
private def trainingEnd : TrainingEnded := ⟨claimId,"Ende der Umschulung X92",.retraining,.known 480,.yes⟩
private def unemploymentClaimEnd : FormerClaimEnded := ⟨claimId,"Früherer Anspruch G7",.employment,.known 490,.yes,.yes⟩
private def illnessClaimEnd : FormerClaimEnded := {unemploymentClaimEnd with ground := .illness}
private def oldAge : AgeMaintenance := ⟨claimId,.divorce,340,570,.yes,.yes⟩
private def ageAfterCare : AgeMaintenance := {oldAge with anchor := .childcare careEnd,inabilityFoundAt := 470}
private def ageAfterWork : AgeMaintenance := {oldAge with anchor := .earlier unemploymentClaimEnd,inabilityFoundAt := 490}
private def ageAfterIllness : AgeMaintenance := {ageAfterWork with anchor := .earlier illnessClaimEnd}
private def ageAfterTraining : AgeMaintenance := {oldAge with anchor := .training trainingEnd,inabilityFoundAt := 480}
private def ill : HealthMaintenance := ⟨claimId,.divorce,340,570,.illness,"Rechtlich eingeordnete Krankheit J25",.yes⟩
private def illAfterCare : HealthMaintenance := {ill with anchor := .childcare careEnd,inabilityFoundAt := 470}
private def illAfterTraining : HealthMaintenance := {ill with anchor := .training trainingEnd,inabilityFoundAt := 480}
private def illAfterWork : HealthMaintenance := {ill with anchor := .earlier unemploymentClaimEnd,inabilityFoundAt := 490}
private def illAfterIllness : HealthMaintenance := {illAfterWork with anchor := .earlier illnessClaimEnd}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 35000
set_option maxHeartbeats 200000000

theorem statutory_self_responsibility_and_need_start_at_final_divorce :
    (at430.scope selfSource).established ∧ at430.need.established ∧
    (canSupportSelf.scope selfSource).established ∧ canSupportSelf.need.established false ∧
    (beforeDivorce.scope selfSource).established false ∧ openGuard noKnownFinality.need :=
  by decide

theorem basic_support_applies_only_to_the_same_common_child_after_divorce :
    (childBase.minimum at430).established ∧ (childBase.minimum canSupportSelf).established false ∧
    (({childBase with facts.child.legallyCommonChild := .no} : ChildCareReview).minimum at430).established false ∧
    (({childBase with facts.needForThisPortionLegallyDueToCareOrEducation := .no} : ChildCareReview).minimum at430).established false ∧
    openGuard (({childBase with facts.needForThisPortionLegallyDueToCareOrEducation := .unknown} : ChildCareReview).minimum at430) ∧
    openGuard (({childBase with period.dateLegallyCalculated := .no} : ChildCareReview).minimum at430) ∧
    openGuard (({childBase with period.child := "Fremdes Kind"} : ChildCareReview).minimum at430) ∧
    (childLater.minimum later).established false :=
  by decide

theorem childcare_extension_has_two_independent_equity_routes :
    (childLater.childExtension later).established ∧ (parentsLater.maritalExtension later).established ∧
    (parentsLater.childExtension later).established false ∧ (parentsLater.ground later).established ∧
    (noJustification.ground later).established false ∧
    openGuard (({childLater with childEquity := some {childInterest with child := "Fremde Prüfung"}} : ChildCareReview).childExtension later) ∧
    openGuard (({childLater with childEquity := some {childInterest with actuallyExistingCareOptionsTakenIntoAccount := .unknown}} :
      ChildCareReview).childExtension later) :=
  by decide

theorem age_maintenance_follows_the_three_precise_anchoring_events :
    (oldAge.ground later).established ∧ (ageAfterCare.ground later).established ∧
    (ageAfterWork.ground later).established ∧ (ageAfterIllness.ground later).established ∧
    (ageAfterTraining.ground later).established false ∧
    (({oldAge with workNoLongerReasonablyExpectedDueToAgeAtEntry := .no} : AgeMaintenance).ground later).established false ∧
    openGuard (({oldAge with inabilityFoundAt := 345} : AgeMaintenance).ground later) :=
  by decide

theorem illness_maintenance_needs_continuity_and_appropriate_former_claim :
    (ill.ground later).established ∧ (illAfterCare.ground later).established ∧
    (illAfterTraining.ground later).established ∧ (illAfterWork.ground later).established ∧
    (illAfterIllness.ground later).established false ∧
    (({ill with provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment := .no} : HealthMaintenance).ground later).established false ∧
    openGuard (({ill with provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment := .unknown} : HealthMaintenance).ground later) :=
  by decide

private def demo (name story : String) (findings : List (Branch String)) (reviewAt : Tick) : PackageCase :=
  ⟨"NU-" ++ name,story,findings,some reviewAt,[],[]⟩

def cases : List PackageCase := [
  demo "EIGENVERANTWORTUNG-UND-SCHEIDUNGSRECHTSKRAFT" "Bei rechtskräftiger Scheidung gilt der Grundsatz der Eigenverantwortung. Ein nicht selbst deckbarer Unterhaltsteil eröffnet nur die gesetzlichen Einzelgründe. Vor Rechtskraft und bei nicht geklärter Rechtskraft werden unterschiedliche Befunde ausgewiesen."
    (at430.selfRules ++ canSupportSelf.selfRules ++ beforeDivorce.selfRules ++ noKnownFinality.selfRules) 430,
  demo "BETREUUNG-IN-GESETZLICHER-MINDESTZEIT" "Nach Rechtskraft der Scheidung betreut der ehemalige Ehegatte sein gemeinschaftliches Kind. Bewertungsmarke 430 liegt innerhalb des ausdrücklich für diese Geburt berechneten Mindestzeitraums. Das Familienrecht setzt für diesen Zweig keine pauschale Arbeitszeitgrenze."
    (childBase.rules at430 ++ ({childBase with facts.child.legallyCommonChild := .no} : ChildCareReview).rules at430 ++
      ({childBase with facts.needForThisPortionLegallyDueToCareOrEducation := .no} : ChildCareReview).rules at430 ++
      ({childBase with facts.needForThisPortionLegallyDueToCareOrEducation := .unknown} : ChildCareReview).rules at430 ++
      ({childBase with period.dateLegallyCalculated := .unknown} : ChildCareReview).rules at430) 430,
  demo "KINDERBEZOGENE-UND-EHEBEZOGENE-VERLAENGERUNG" "Nach dem Mindestzeitraum kann die Billigkeit eine weitere Bezugszeit rechtfertigen. Belegte Betreuungsmöglichkeiten und Kindesbelange oder die frühere Aufteilung von Erwerbs- und Betreuungsarbeit mit geprüfter Ehedauer tragen eigene Schlusswege."
    (childLater.rules later ++ parentsLater.rules later ++ noJustification.rules later) 570,
  demo "ALTER-ZUM-MASSGEBLICHEN-EINSATZZEITPUNKT" "Die altersbedingte Unzumutbarkeit wird zum Zeitpunkt der Scheidung, des Betreuungsendes oder nach Ende eines hierfür qualifizierten früheren Anspruchs beurteilt. Eine Ausbildung oder ein erst später vorliegender altersbezogener Befund ersetzt den erforderlichen Zeitpunkt nicht."
    ([oldAge,ageAfterCare,ageAfterWork,ageAfterIllness,ageAfterTraining,{oldAge with inabilityFoundAt := 345}].map (·.rule later)) 570,
  demo "GESUNDHEITLICHE-EINSCHRAENKUNG-DURCHGAENGIG-SEIT-EINTRITT" "Die bezeichnete körperliche oder geistige Einschränkung wird von der jeweiligen Scheidung, dem Ende der Betreuung, dem Ende einer Ausbildung oder dem Wegfall der Voraussetzungen des § 1573 bis zum Zeitpunkt des geltend gemachten Unterhalts bewertet."
    ([ill,illAfterCare,illAfterTraining,illAfterWork,illAfterIllness,
      {ill with provesInabilityToWorkUnderThisConditionFromEntryAndThroughAssessment := .unknown}].map (·.rule later)) 570]

def package : Package := ⟨"post-divorce-care-age-health","Eigenverantwortung, Betreuung, Alter und Krankheit nach §§ 1569–1572 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceCareCases
