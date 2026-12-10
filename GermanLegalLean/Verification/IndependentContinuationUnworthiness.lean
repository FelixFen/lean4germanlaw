import GermanLegalLean.Statutes.BGB.ContinuedCommunityUnworthiness

namespace GermanLegalLean.Verification.IndependentContinuationUnworthiness

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
open ContinuedCommunitySuccession

private def compatible : ContinuationReview :=
  {localReview with roster.candidates := [common,onlyDecedent,otherCommon]}
private def inForce : ActiveContinuation := {continuing with proceeding.continuation := compatible}
private def departing : ContinuedInterest := ⟨inForce.continuedPool,common.person,"Anteil der Linie Karim",.atFirstDeath,.yes⟩
private def further : ContinuedInterest := ⟨inForce.continuedPool,otherCommon.person,"Anteil der Linie Ursula",.atFirstDeath,.yes⟩
private def activeRoster : InterestRoster := ⟨[further],.yes⟩
private def exit : DescendantExit := ⟨inForce,departing,.known 409,.yes,.no,activeRoster⟩
private def potential : SubstituteDescendant := ⟨remote.person,departing.person,.yes,.yes,.yes⟩
open ContinuedCommunityUnworthiness
open InheritanceUnworthinessGrounds
open PerformanceBreach (Occurrence)

private def old : OriginalShare := ⟨inForce,departing,.known 369,.yes,.yes⟩
private def matter : Matter := ⟨⟨"Ursprünglicher Erbfall für Formakte M19","Älterer Ehegattennachlass",
  spouses.first,lost.estateId,369,560,.yes,.yes,.yes⟩,departing.person,⟨"Nachgewiesener erster Todesfall D18",369,.yes⟩⟩
private def conduct : Conduct := ⟨matter.key,departing.person,⟨"Im Fall festgestellte arglistige Bestimmung N82",300,.yes⟩,.yes⟩
private def clause : DispositionRef := ⟨matter.key.estate,spouses.first,"Testament W37","Ziffer 6","Einsetzung des betreffenden Abkömmlings"⟩
private def induced : InducedAct := ⟨clause,.make,⟨"Die so bewirkte Errichtung der Verfügung T99",314,.yes⟩,.deception .yes,.yes⟩
private def noEarlierLoss : EffectReview :=
  ⟨matter.key,conduct.occurrence.name,clause,.actualLoss,matter.opening.name,.excludedThroughOpening .yes⟩
private def wrong : Review := ⟨matter,.influenced conduct induced,some noEarlierLoss⟩
private def challenge : ShareChallenge := {
  grounds := wrong
  mass := inForce.continuedPool
  share := departing.share
  claimant := otherCommon.person
  court := "Das für die Klage zuständige Gericht G27"
  caseNumber := "2 O 418/26"
  pleading := "Ausdrücklich angefochten wird der Erwerb des bestimmten Anteils"
  filed := .known 400
  served := .known 409
  correspondingCourtCompetent := .yes
  actionDulyRaisedAgainstThisAcquisition := .yes
  seeksDeclarationOfUnworthinessForThisShare := .yes
  legallyBenefitsFromLossOfThisShare := .yes
  otherRemovalIfNeededIsLegallyIncluded := .yes
  knowledge := .known 391
  operativeProceduralDeadlineAction := .known 400
  deadlineActionBindingToThisPleading := .yes
  annualLegalEndAt := some 548
  absoluteLegalEndAt := some 710
  periodsAndExtensionsIndependentlyDetermined := .yes
  forgivenForThisWrong := .no
}
private def decision : ShareJudgment := {
  person := departing.person
  mass := inForce.continuedPool
  share := departing.share
  claim := challenge.pleading
  court := challenge.court
  caseNumber := challenge.caseNumber
  verdict := .known 411
  finality := .known 423
  declaresThisPersonsUnworthinessForThisShare := .yes
  trulyFinalInThisExtent := .yes
}
private def file : UnworthyShare := ⟨old,.correspondingProceeding challenge (some decision)⟩
private def succession : ReplacementAsIfAbsent := ⟨otherCommon.person,old.participant.share,inForce.continuedPool,369,.yes⟩
private def earlyEffect : EffectReview := {noEarlierLoss with consequence := .actual ⟨"Vorgezogene festgestellte Unwirksamkeit Q4",355,.yes⟩ .yes}
private def onlyOneSpouse : OriginalShare :=
  {old with participant.person := onlyDecedent.person}
private def inventedLateAttach : OriginalShare := {old with oldEntitlementAttached := .known 405}
private def wrongCandidate : ContinuedInterest := {departing with heldThisShareAtTime := .no}

theorem operative_removal_needs_the_same_position_and_final_decision_and_its_historical_effect_is_distinct :
    (challenge.meritorious old).established ∧ file.operative.established ∧ file.finalDate = some 423 ∧
    (succession.succeeds file).established ∧
    ({succession with benefitDate := 423}.succeeds file).established false ∧
    ({decision with person := onlyDecedent.person}.effect challenge old).established false ∧
    ({decision with finality := .known 440}.effect challenge old).established false ∧
    openIssue ({file with accountability := .correspondingProceeding challenge none}.operative) :=
  by decide

theorem the_material_exception_and_forgiveness_are_checked_independently_from_an_existing_judgment :
    ({wrong with effect := some earlyEffect}.exception).established ∧
    ({challenge with grounds.effect := some earlyEffect}.meritorious old).established false ∧
    ({challenge with forgivenForThisWrong := .yes}.meritorious old).established false ∧
    ({file with accountability := .correspondingProceeding {challenge with forgivenForThisWrong := .yes} (some decision)}.operative).established :=
  by decide

theorem the_actual_historical_arrival_limits_retroactivity_and_inconsistent_participation_is_open :
    ({succession with benefitDate := 405}.succeeds {file with claim := inventedLateAttach}).established false ∧
    hasDispute ({old with participant := wrongCandidate}.bound) ∧
    hasDispute onlyOneSpouse.bound ∧
    (inForce.participant onlyDecedent.person excludesShareSource).established false :=
  by decide

private def replaced : OriginalShare :=
  {old with oldEntitlementAttached := .known 402,
            participant.origin := .earlierReplacement old.participant.share (.known 402) .yes}

theorem a_separately_proved_later_acquisition_uses_its_own_effective_date :
    replaced.bound.established ∧
    (succession.succeeds {file with claim := replaced}).established false ∧
    ({succession with benefitDate := 402}.succeeds {file with claim := replaced}).established ∧
    openIssue ({replaced with participant.origin := .unknown}.bound) :=
  by decide

#print axioms operative_removal_needs_the_same_position_and_final_decision_and_its_historical_effect_is_distinct
#print axioms the_material_exception_and_forgiveness_are_checked_independently_from_an_existing_judgment
#print axioms the_actual_historical_arrival_limits_retroactivity_and_inconsistent_participation_is_open
#print axioms a_separately_proved_later_acquisition_uses_its_own_effective_date

end GermanLegalLean.Verification.IndependentContinuationUnworthiness
