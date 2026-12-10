import GermanLegalLean.Verification.IndependentInheritanceChallenge
import GermanLegalLean.Statutes.BGB.InheritanceContractRightLimits

namespace GermanLegalLean.Verification.IndependentInheritanceRightLimits
open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.Verification.IndependentInheritanceChallenge (baseline confirmation date moment ticks testator occurrence assessmentDate opened disputed file error)
open InheritanceContractRightLimits
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)

private def matter := baseline.matter
private def estate := "Eigenständig bezeichneter Nachlass zum Erbvertrag EC41"
private def firstErbfall := occurrence "Tatsächlicher Erbfall K71" (ticks (date 2028 5 29))
private def op : TestamentaryDesignations.Gift :=
  let doc := matter.agreement.document
  let reviewed : TestamentaryDesignations.Evaluation := ⟨doc.caseId,"Anfechtung desselben Erbvertrags nach Erbfall",doc.asOf,.yes⟩
  let will : TestamentaryDesignations.Will := ⟨reviewed,doc.id,testator,Observed.at doc.concluded.atTime⟩
  ⟨will,matter.disposition.clause,estate,firstErbfall.atTime,.yes,.yes,.unknown,.unknown⟩

private def foreignChallenger : TestamentaryAvoidance.Standing.Facts :=
  ⟨"Unmittelbar betroffene Dritte N18",op.will.id,op.clause,matter.affectedPart,matter.groundId,.yes,.notLimitedToOnePerson .yes⟩
private def choice : ThirdPartyChallenge :=
  ⟨matter.agreement,matter.disposition,⟨op,matter.groundId,matter.affectedPart,.yes⟩,
    .error ⟨.content,.yes,.yes,.yes⟩,foreignChallenger,firstErbfall,.yes⟩

private def presentDeal : LifetimeTransaction :=
  ⟨matter.agreement,.first,testator,"Tatsächlicher Empfänger einer lebzeitigen Übertragung",
    "Eigener bezeichnete Vermögensgegenstand K82",occurrence "Bewirkte lebzeitige Übertragung K82" (ticks (date 2028 3 10)),.transferOfAsset,.yes,.yes⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 80000000

theorem the_exact_material_ground_and_third_partys_legitimate_standing_remain_separate_from_extinction :
    let same := ExtinctionAtOpening.personallyConfirmed confirmation
    let later := ExtinctionAtOpening.personallyConfirmed
      {confirmation with act.atTime := firstErbfall.atTime + 5,capacity.atConclusion := firstErbfall.atTime + 5}
    let wrongPart := ExtinctionAtOpening.personallyConfirmed {confirmation with matter.affectedPart := "Andere Vertragsposition"}
    let wrongPerson := {choice with challenger.immediatelyBenefitsFromRemovingThisPart := .no}
    let exclusiveTarget := TestamentaryAvoidance.Standing.ErrorTarget.onlyOnePerson
      "Vorrangig betroffene Person P67" .yes .no .yes .yes
    let preempting := {choice with challenger.errorTarget := exclusiveTarget}
    let continued := ExtinctionAtOpening.separatelyAdjudicated "Gesicherter Fortbestand am Erbfall" .yes .no
    choice.qualifiedBy2080.established && (choice.barred same).established &&
    (choice.barred later).established false && (choice.barred wrongPart).established false &&
    wrongPerson.qualifiedBy2080.established false && preempting.qualifiedBy2080.established false &&
    !(choice.barred continued).established && continued.continued.established &&
    opened (choice.barred .unknown) :=
  by decide +kernel

theorem omission_is_available_only_to_the_right_compulsory_share_holder :
    let holder := "Beim Erbfall geschützte und übergangene Person P13"
    let omission : TestamentaryAvoidance.Grounds.Omission := {
      protectedHeir := holder
      legallyPresentAtInheritanceOpening := .yes
      compulsoryShareEntitlementAtOpening := .yes
      passedOverByThisDisposition := .yes
      existenceKnownAtExecution := .no
      wouldMakeSameDispositionIfAware := .no }
    let stranger := {choice with proposedGround := .omission omission}
    let rightPerson := {stranger with challenger.person := holder}
    let noGround := {rightPerson with proposedGround := .omission {omission with compulsoryShareEntitlementAtOpening := .no}}
    stranger.qualifiedBy2080.established false &&
    rightPerson.qualifiedBy2080.established &&
    noGround.qualifiedBy2080.established false :=
  by decide +kernel

open InheritanceContractChallengePeriod (Window)

private def yearAccount (knowledge : Deadlines.Date) (madeItsAct : Bool) : Window :=
  let raw := file baseline.issued.atTime baseline.receipt.atTime firstErbfall.atTime
  let actorCase := if madeItsAct then raw else {raw with issued.established := .no,receipt.established := .no}
  let trigger : InheritanceContractChallengePeriod.Trigger :=
    ⟨actorCase.id,actorCase.matter.groundId,"Erste gesetzlich maßgebliche Kenntnis",.relevantKnowledge,
       .occurred (moment knowledge),.yes⟩
  {attempt := actorCase,ground := error,trigger,assessment := moment (date 2028 5 29),capacityProtection := .noProtection .yes,
   completeHistoryThroughAssessment := .yes,legallyNormalizedWholeDays := .yes,place := some "Ort Nord",
   reviewOfApplicablePlace := .yes,holidays := [⟨date 2028 4 18,"Ort Nord",.no⟩,⟨date 2028 6 15,"Ort Nord",.no⟩]}

theorem expiry_requires_the_exact_clock_at_death_and_distinguishes_proven_timely_exercise :
    let expired := yearAccount (date 2027 4 18) false
    let futureLimit := yearAccount (date 2027 6 15) false
    let alreadyExercised := yearAccount (date 2027 4 18) true
    (choice.barred (.periodExpired expired .yes)).established &&
    (choice.barred (.periodExpired futureLimit .yes)).established false &&
    opened (choice.barred (.periodExpired expired .unknown)) &&
    alreadyExercised.timelyAttempt.established &&
    disputed (choice.barred (.periodExpired alreadyExercised .yes)) :=
  by decide +kernel

theorem the_exact_lifetime_disposition_remains_available_the_testament_and_foreign_asset_are_separate :
    presentDeal.freedom.established &&
    ({presentDeal with nature := .testamentaryDisposition}.freedom).established false &&
    ({presentDeal with assetBelongsToGrantorsPropertyAtRelevantTime := .no}.freedom).established false &&
    opened ({presentDeal with actingWhileAlive := .unknown}.freedom) &&
    disputed (choice.qualifiedBy2080 |> fun _ =>
      {choice with grantorsDeath.name := matter.agreement.document.concluded.name}.qualifiedBy2080) :=
  by decide +kernel

#print axioms the_exact_material_ground_and_third_partys_legitimate_standing_remain_separate_from_extinction
#print axioms omission_is_available_only_to_the_right_compulsory_share_holder
#print axioms expiry_requires_the_exact_clock_at_death_and_distinguishes_proven_timely_exercise
#print axioms the_exact_lifetime_disposition_remains_available_the_testament_and_foreign_asset_are_separate
end GermanLegalLean.Verification.IndependentInheritanceRightLimits
