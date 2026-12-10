import GermanLegalLean.Statutes.BGB.ContinuedCommunityEnding

namespace GermanLegalLean.Verification.IndependentContinuationEnding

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
open ContinuedCommunityEnding

private def closedReview : ActiveContinuation := {
  inForce with
  proceeding.continuation.death.assessedAt := 700
  continuedPoolStillExistsAtAssessment := .no
}
private def context : EndContext := ⟨closedReview,spouses.second,.known 490,.yes,.unknown⟩
private def act : SurvivorTerminationDeclaration :=
  ⟨"Aufhebungserklärung AA8",spouses.second,lost.estateId,"Nachlassgericht L23",.known 490,.yes,.yes,.yes,.unknown⟩
private def declaration : SurvivorTermination := ⟨context,.declaration act,.personally .yes⟩
private def guarded : SurvivorTermination :=
  {declaration with representation := .carer "Norbert Veit" .yes none .unknown}
private def terminationContract : SurvivorTerminationContract := {
  id := "Aufhebungsvertrag A36",mass := inForce.continuedPool,concluded := .known 490,
  roster := ⟨[departing,further],.yes⟩,signatures := [⟨departing.person,"Aufhebungsvertrag A36",489,"Antragsurkunde AE8",.yes⟩,
    ⟨further.person,"Aufhebungsvertrag A36",490,"Annahmeurkunde KL7",.yes⟩],survivorLegallyAssented := .yes,notarialInstrumentsSufficient := .yes
}
private def signed : SurvivorTermination := {declaration with choice := .contract terminationContract}
private def beforeDeath : SurvivorTermination := {declaration with choice := .declaration {act with delivered := .known 350}}
private def intention : RemarriageIntent :=
  ⟨closedReview,departing,spouses.second,"Konkreter Wiederheiratsplan W4",.known 448,.yes,.yes,.minor .yes "Familiengericht P71"⟩
private def delay : DefermentOrder :=
  ⟨intention.recipient,"Gerichtliche Gestattung A9",intention.plan,.known 456,.known 458,.yes,.yes,.yes,.no⟩
private def registration : MarriageRegistration :=
  ⟨closedReview,spouses.second,"Standesamt W11","Anmeldung W4",.known 470,.yes,.yes⟩
private def union : LaterUnion := ⟨{context with effectsAt := .known 570},.remarries "Rechtlich wirksame Eheschließung P9" .yes⟩
private def partnership : LaterUnion := {union with route := .partnership "Rechtlich wirksamer Auslandsfall P3" .yes}
private def expectedDeath : SurvivorDeath := ⟨{context with effectsAt := .known 565},.observedDeath .yes⟩
private def actualDecision : MissingPersonDecision :=
  ⟨"Amtsgericht D10","Beschluss L3",spouses.second,.known 616,.known 630,565,.declaredDead,.yes,.no⟩
private def judicialDeath : SurvivorDeath := {expectedDeath with basis := .judicialMissingPerson actualDecision}
private def result (rows : List (Branch String)) (id : String) : Bool := rows.any (fun b => b.id == id && b.supported)

theorem the_four_communicating_and_formal_roles_differ_from_binding_termination :
    declaration.ends.established ∧ openIssue guarded.ends ∧
    (guarded.notification (.participant departing)).supported ∧
    (guarded.notification (.familyCourt "Familiengericht O14" departing .yes)).supported ∧
    !(guarded.notification (.familyCourt "Familiengericht O14" departing .no)).supported ∧
    (guarded.notification (.supervisoryCourt "Betreuungsgericht B3" .yes)).supported ∧
    !(guarded.notification (.supervisoryCourt "Betreuungsgericht B3" .no)).supported ∧
    signed.ends.established ∧
    openIssue ({signed with choice := .contract {terminationContract with signatures := terminationContract.signatures.take 1}}.ends) ∧
    !((signed.notification (.participant departing)).supported) := by decide

theorem an_effective_notification_cannot_precede_the_original_death_in_the_same_probate_matter :
    beforeDeath.recordedDeclaration.established false ∧ beforeDeath.ends.established false ∧
    !(beforeDeath.notification (.participant departing)).supported ∧
    (beforeDeath.notification (.participant departing)).eventAt = none ∧
    (let coarse := {declaration with choice := .declaration {act with delivered := .known 369}};
      openIssue coarse.recordedDeclaration ∧ !(coarse.notification (.participant departing)).supported) ∧
    (let determined := {declaration with choice := .declaration {act with delivered := .known 369,followsFirstDeathWithinSameTick := .yes}};
      determined.recordedDeclaration.established ∧ (determined.notification (.participant departing)).supported) := by decide

theorem actual_intention_administrative_notification_and_completed_remarriage_are_different_rules :
    intention.protected.established ∧
    result (intention.rules (some delay)) "absicht-der-wiederverheiratung-an-zustaendiges-gericht-anzeigen" ∧
    result (intention.rules (some delay)) "verzeichnis-des-fortgesetzten-gesamtguts-einreichen" ∧
    result (intention.rules (some delay)) "gericht-gestattet-aufhebung-bis-zur-eheschliessung-aufzuschieben" ∧
    !result (intention.rules (some delay)) "gericht-gestattet-spaetere-auseinandersetzung" ∧
    ({intention with protection := .adultInCare .yes "Betreuungsgericht Z6"}.protected).established ∧
    ({intention with protection := .neither .yes}.protected).established false ∧
    registration.rule.supported ∧ ({registration with registered := ⟨.no,none⟩}.rule).guard.established false ∧
    union.ends.established ∧ partnership.ends.established ∧
    ({union with route := .remarries "Frühere Anmeldung ohne Eheschließung" .no}.ends).established false := by decide

theorem actual_and_judicial_death_use_the_different_effect_and_court_decision_times :
    expectedDeath.ends.established ∧ judicialDeath.ends.established ∧ judicialDeath.rule.eventAt = some 565 ∧
    ({judicialDeath with basis := .judicialMissingPerson {actualDecision with kind := .fixedTimeOfDeath}}.ends).established ∧
    ({judicialDeath with basis := .judicialMissingPerson {actualDecision with becameOperative := .known 705}}.ends).established false ∧
    ({judicialDeath with basis := .judicialMissingPerson {actualDecision with determinedDeathAt := 615}}.ends).established false ∧
    openIssue ({judicialDeath with basis := .judicialMissingPerson {actualDecision with evidenceAgainstThePresumedTime := .unknown}}.ends) := by decide

#print axioms the_four_communicating_and_formal_roles_differ_from_binding_termination
#print axioms an_effective_notification_cannot_precede_the_original_death_in_the_same_probate_matter
#print axioms actual_intention_administrative_notification_and_completed_remarriage_are_different_rules
#print axioms actual_and_judicial_death_use_the_different_effect_and_court_decision_times

end GermanLegalLean.Verification.IndependentContinuationEnding
