import GermanLegalLean.Statutes.BGB.ContinuedCommunityUnworthiness
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlementCases

namespace GermanLegalLean.BGB.ContinuedCommunityUnworthinessCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunityUnworthiness
open ContinuedCommunitySettlementCases (child interest oldPool)
open InheritanceUnworthinessGrounds (Matter Conduct LifeOffence PersonalWrong)

private def first := oldPool.review.death
private def trialMatter : Matter := ⟨
  ⟨"Erbfall vor Fortsetzung C2","Ursprünglicher tatsächlicher Todesfall",first.whoDied,first.estateId,410,640,.yes,.yes,.yes⟩,
  child,⟨"Originaler Todesfall V8",410,.yes⟩⟩
private def conduct : Conduct := ⟨trialMatter.key,child,⟨"Gerichtlich gewürdigte Verfehlung H2",375,.yes⟩,.yes⟩
private def lifeCondition : LifeOffence := ⟨first.whoDied,(⟨.yes,.yes⟩ : PersonalWrong),.no,.yes⟩
private def wrongdoing : InheritanceUnworthinessGrounds.Review :=
  ⟨trialMatter,.attemptedKilling conduct lifeCondition,none⟩
private def originalClaim : OriginalShare := ⟨oldPool,interest,.known 410,.yes,.yes⟩

private def wrongFirstDate : OriginalShare := {originalClaim with oldEntitlementAttached := .known 411}
private def disputedMembership : OriginalShare := {originalClaim with participant.heldThisShareAtTime := .no}
private def incorrectCommonChild : OriginalShare := {originalClaim with participant.person := "Kind aus anderer Beziehung T7"}
private def actualReplacement : OriginalShare := {
  originalClaim with
  participant := ⟨oldPool.continuedPool,"Nachgerückte Enkelin A4","Anteil J6",.earlierReplacement "Anteil J6" (.known 435) .yes,.yes⟩
  oldEntitlementAttached := .known 435}
private def wrongReplacementDate : OriginalShare := {actualReplacement with oldEntitlementAttached := .known 436}

def pleading : ShareChallenge := {
  grounds := wrongdoing
  mass := oldPool.continuedPool
  share := interest.share
  claimant := "In Ersatzposition begünstigte Person H7"
  court := "Zuständiges Gericht G6"
  caseNumber := "Akte J15"
  pleading := "Klage G8"
  filed := .known 455
  served := .known 475
  correspondingCourtCompetent := .yes
  actionDulyRaisedAgainstThisAcquisition := .yes
  seeksDeclarationOfUnworthinessForThisShare := .yes
  legallyBenefitsFromLossOfThisShare := .yes
  otherRemovalIfNeededIsLegallyIncluded := .yes
  knowledge := .known 430
  operativeProceduralDeadlineAction := .known 475
  deadlineActionBindingToThisPleading := .yes
  annualLegalEndAt := some 510
  absoluteLegalEndAt := some 830
  periodsAndExtensionsIndependentlyDetermined := .yes
  forgivenForThisWrong := .no}

private def judgment : ShareJudgment := ⟨child,oldPool.continuedPool,interest.share,pleading.pleading,
  pleading.court,pleading.caseNumber,.known 518,.known 565,.unknown,.yes,.yes,.unknown⟩
private def operative : UnworthyShare := ⟨originalClaim,.correspondingProceeding pleading (some judgment)⟩
private def pendingJudgment : ShareJudgment := {judgment with finality := ⟨.no,none⟩}
private def unrelatedJudgment : ShareJudgment := {judgment with share := "Fremder Anteil C4"}
private def notYetFinal : UnworthyShare := {operative with accountability := .correspondingProceeding pleading (some pendingJudgment)}
private def foreignDecision : UnworthyShare := {operative with accountability := .correspondingProceeding pleading (some unrelatedJudgment)}
private def forgiveness : ShareChallenge := {pleading with forgivenForThisWrong := .yes}
private def lacksBenefit : ShareChallenge := {pleading with legallyBenefitsFromLossOfThisShare := .no}
private def deadlineEndsHere : ShareChallenge := {pleading with annualLegalEndAt := some 475}
private def claimantKnowsWithCertaintyLater : ShareChallenge := {pleading with knowledge := .known 485}
private def applicationTooEarly : ShareChallenge := {pleading with
  filed := .known 390
  served := .known 400
  operativeProceduralDeadlineAction := .known 400}
private def sameTimeAsShare : ShareChallenge := {pleading with filed := .known 409, served := .known 410}
private def considerationByOtherAct : ShareChallenge := {pleading with grounds.matter.affectedPerson := "Fremde Person X9"}
private def independentlyBindingWrongPardoned : UnworthyShare := {operative with
  accountability := .correspondingProceeding forgiveness (some judgment)}
private def replacement : ReplacementAsIfAbsent :=
  ⟨pleading.claimant,interest.share,oldPool.continuedPool,410,.yes⟩
private def wrongRetroDate : ReplacementAsIfAbsent := {replacement with benefitDate := 565}
private def missingReplacement : ReplacementAsIfAbsent := {replacement with otherwiseReceivesThisPreciselyIdentifiedPosition := .unknown}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 60000
set_option maxHeartbeats 225000000

theorem historical_membership_and_its_correct_date_are_both_required :
    originalClaim.bound.established ∧ wrongFirstDate.bound.established false ∧ openGuard disputedMembership.bound ∧
    openGuard incorrectCommonChild.bound ∧ actualReplacement.bound.established ∧ wrongReplacementDate.bound.established false :=
  by decide

theorem same_share_requires_a_substantive_ground_standing_and_the_proper_time_limit :
    wrongdoing.qualified.established ∧ (pleading.meritorious originalClaim).established ∧
    (claimantKnowsWithCertaintyLater.timely originalClaim).established ∧
    (lacksBenefit.meritorious originalClaim).established false ∧ (forgiveness.meritorious originalClaim).established false ∧
    (applicationTooEarly.bound originalClaim).established false ∧ (deadlineEndsHere.timely originalClaim).established false ∧
    openGuard (sameTimeAsShare.bound originalClaim) ∧ openGuard (considerationByOtherAct.bound originalClaim) :=
  by decide

theorem finality_of_the_same_proceeding_changes_participation_without_rewriting_its_history :
    operative.operative.established ∧ operative.finalDate = some 565 ∧
    originalClaim.oldEntitlementAttached.time = some 410 ∧
    notYetFinal.operative.established false ∧ foreignDecision.operative.established false ∧
    independentlyBindingWrongPardoned.operative.established ∧ (forgiveness.meritorious originalClaim).established false :=
  by decide

theorem replacement_is_bound_to_the_counterfactual_earlier_accrual_and_exact_share :
    (replacement.succeeds operative).established ∧ (wrongRetroDate.succeeds operative).established false ∧
    openGuard (missingReplacement.succeeds operative) ∧ (replacement.succeeds notYetFinal).established false :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGUW-" ++ id,story,branches,some oldPool.review.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "UNWUERDIGKEIT-MIT-RECHTSKRAFT-FUER-DENSELBEN-ANTEIL" "Der gemeinschaftliche Abkömmling erhielt im tatsächlichen Ausgang den Anteil an Marke 410. Die zugeordnete Anfechtung wurde erhoben. Das Urteil wird an Marke 565 rechtskräftig."
    (operative.rules replacement),
  demo "HISTORISCHER-ANFALL-UND-GEMEINSCHAFTLICHER-ABKOEMMLING" "Der ursprüngliche Zeitpunkt und die alte rechtliche Stellung sind geprüft. Abweichende Anfallzeiten und eine gegenüber der alten Anteilsakte widersprüchliche Zuordnung tragen die Unwürdigkeit nicht."
    [originalClaim.rule,wrongFirstDate.rule,disputedMembership.rule,incorrectCommonChild.rule,actualReplacement.rule,wrongReplacementDate.rule],
  demo "ERSATZBERUFUNG-RUECKBEZOGEN-AUF-ALTE-MARKE" "Die konkret geprüfte Ersatzperson erhält im Modell die Anfangsposition nach dem hypothetischen Wegfall. Das Entscheidungsergebnis wird weiterhin an der tatsächlichen Rechtskraft festgestellt."
    (operative.rules wrongRetroDate ++ operative.rules missingReplacement),
  demo "URTEIL-NOCH-NICHT-RECHTSKRAEFTIG-ODER-FREMD" "Verglichen werden ein nur ergangenes, noch nicht rechtskräftiges Urteil und eine gerichtliche Entscheidung über einen anderen Anteilsgegenstand."
    (notYetFinal.rules replacement ++ foreignDecision.rules replacement),
  demo "VERZEIHUNG-ODER-FEHLENDER-VORTEIL-SPERREN-ANFECHTUNG" "In einer Variante ist Verzeihung der konkret belegten Verfehlung in der Akte bestätigt. In der anderen ist der rechtliche Vorteil des Klägers ausgeschlossen."
    ({operative with accountability := .correspondingProceeding lacksBenefit none}.rules replacement ++
     independentlyBindingWrongPardoned.rules replacement),
  demo "ANFECHTUNG-VOR-ANFALL-ODER-NACH-FRISTGRENZE" "Verglichen werden eine vor dem konkret zugeordneten Anfall erhobene Klage und die nach den Belegen erste Marke nach Ablauf der Jahresfrist."
    ({operative with accountability := .correspondingProceeding applicationTooEarly none}.rules replacement ++
     {operative with accountability := .correspondingProceeding deadlineEndsHere none}.rules replacement)]

def package : Package :=
  ⟨"continued-community-unworthiness","Unwürdigkeit des Anteils und entsprechende Anfechtung (§ 1506 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityUnworthinessCases
