import GermanLegalLean.Statutes.BGB.CompulsoryShareElections

namespace GermanLegalLean.Verification.IndependentCompulsoryShareElections

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics CompulsoryShareElections
open InheritanceAcceptance (Observed Ground)
open PerformanceBreach (Occurrence)
open TestamentaryLegacyAllocation (Legacy)
open Std.Internal (mkRat)
open TestamentaryLegacyElection (ElectiveGift Declaration Choice)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def probate : IntestateSuccession.Context := ⟨"Unabhängiges Pflichtteilsverfahren K305","Drei erbfähige Stämme",
  "Erblasser E310","Konkreter Nachlass N315",170,550,.yes,.yes,.no⟩
private def living (p : String) : IntestateSuccession.Person := ⟨p,{atFall := .living}⟩
private def stem (p : String) : IntestateSuccession.Tree := .line p .yes .yes []
private def recipient := "Pflichtteilsberechtigtes Kind J317"
private def other := "Andere eingesetzte Person B318"
private def alternative := "Weitere eingesetzte Miterbin B319"
private def family : IntestateSuccession.Family := {
  people := [living recipient,living other,living alternative]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[stem recipient,stem other,stem alternative],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}}
private def familyFacts : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
private def claimant : EligibleClaimant := ⟨probate,living recipient,.descendant 1 .yes,.no,.no,.no⟩
private def heir : LiableHeir := ⟨estateKey probate,other,.yes⟩
private def secondHeir : LiableHeir := ⟨estateKey probate,alternative,.yes⟩
private def quote : QuotaBasis := .fromIntestate familyFacts .yes .yes
private def valued : Valuation := ⟨claimant.key,probate.fallAt,60003,"EUR",.yes⟩
private def removed : ExclusionByDisposition := ⟨claimant.key,"Tatsächliches Testament K323","Ausschluss Klausel K324",.yes⟩
private def clause : GiftOfCompulsoryShare := ⟨claimant.key,removed.instrument,"Ausdrückliche Pflichtteilszuwendung K325",.yes,.yes⟩
private def retained : RetainedInheritanceShare := ⟨claimant.key,removed.instrument,"Hinterlassenes Zwölftel K326",mkRat 1 12,.yes,.yes⟩

private def burden : BurdenedAppointment := ⟨claimant.key,removed.instrument,"Erbeinsetzung in Klausel T329",
  "Zugeordneter Berufungsgrund T331","Ein bestimmter belasteter Erbteil", "Testamentsvollstreckerbestellung T332",.namesExecutor,.yes⟩
private def boundKnowledge : BurdenKnowledge := ⟨claimant.key,burden.callingGround,burden.instrument,burden.burdenClause,
  burden.affectedExtent,⟨"Belegte tatsächliche Kenntnis T333",240,.yes⟩,.yes⟩
private def electionContext : InheritanceAcceptance.Context := ⟨probate.id,"Unabhängige Ausschlagungsakte",probate.decedent,
  probate.estate,claimant.beneficiary.id,probate.fallAt,probate.asOf,.yes,.yes⟩
private def ground (starts boundary : Tick) : Ground := {
  id := burden.callingGround
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at 177
  knewBasis := .at 183
  courtNotificationOfThisDisposition := .at 187
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some starts
  deadline := {
    appliesFrom := some starts
    period := some .sixWeeks
    firstAfterRegularEnd := some boundary
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no}}
private def renounces : InheritanceAcceptance.ActionEvent := {
  id := "Zur Niederschrift erklärte Ausschlagung T334"
  estate := probate.estate
  heir := recipient
  kind := .disclaim
  declaredAt := 221
  time := 225
  scope := .specified [burden.callingGround]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes}
private def hearing (clock : Ground) : InheritanceAcceptance.Facts :=
  ⟨electionContext,[clock],.yes,.no,[renounces],.yes⟩
private def acceptedBeforeEarliestTime : HeirElection := ⟨claimant,burden,hearing (ground 240 410),boundKnowledge,renounces.id⟩
private def earlyButWithoutProofOfKnowledge : HeirElection := {acceptedBeforeEarliestTime with
  hearing := hearing (ground 187 340)
  knowledge.legallyRelevantKnowledgeOfThisBurden := .unknown}

private def will : TestamentaryDesignations.Will :=
  ⟨⟨probate.id,"Pflichtteil und separat festgestelltes Vermächtnis",probate.asOf,.yes⟩,removed.instrument,probate.decedent,Observed.at 100⟩
private def testamentaryGift : TestamentaryDesignations.Gift :=
  ⟨will,"Unabhängige Vermächtnisklausel T337",probate.estate,probate.fallAt,.yes,.yes,.unknown,.unknown⟩
private def legacy : Legacy := ⟨⟨testamentaryGift,"Tatsächlich vermachte Retabelsammlung","Gesamtes Vermächtnis",.yes⟩,.yes⟩
private def grantFile : ElectiveGift := ⟨legacy,recipient,.yes⟩
private def m : Legatee := ⟨claimant,grantFile,.ordinary removed⟩
private def bearer (person : String) (t : Tick) : TestamentaryLegacyAllocation.Burden.Facts :=
  let dated := {legacy with scope.gift.will.review.asOf := t}
  ⟨dated,person,⟨legacy.scope.key,person,.heir,t,.yes⟩,
    .noOtherInstruction ⟨legacy.scope.key,"Ausschluss einer abweichenden Beschwerzuweisung",.yes⟩⟩
private def choice (k : Choice) (name : String) (issued received : Tick) : Declaration := {
  key := grantFile.key
  id := name
  actor := grantFile.original
  to := heir.person
  choice := k
  extent := .whole
  authority := .original .yes
  uttered := .at issued
  received := .at received
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some (bearer heir.person received)}
private def effectiveRefusal : TestamentaryLegacyElection.Facts :=
  ⟨grantFile,choice .renunciation "Ausdrückliche Ausschlagung T339" 275 284,
    some ⟨grantFile.key,"Ausdrückliche Ausschlagung T339",284,[],.yes⟩,none,none⟩
private def acceptance : TestamentaryLegacyElection.Facts :=
  ⟨grantFile,choice .acceptance "Tatsächliche Annahme T340" 265 280,none,none,none⟩
private def successorRefusesHalf : TestamentaryLegacyElection.Facts := {effectiveRefusal with
  declaration := {effectiveRefusal.declaration with
    actor := "Miterbe des nach dem Erbfall verstorbenen Bedachten R44"
    extent := .part ⟨1,2⟩
    authority := .successor ⟨grantFile.key,"Miterbe des nach dem Erbfall verstorbenen Bedachten R44",Observed.at 260,.yes,.yes,
      .coheir ⟨1,2⟩ .yes⟩}}
private def asked : LegacyRequest := ⟨grantFile.key,bearer heir.person 202,recipient,
  ⟨"Zurechenbare Aufforderung zur Vermächtnisannahme T344",202,.yes⟩,
  ⟨"Rechtlicher Zugang der Aufforderung T345",210,.yes⟩,.yes,.yes,.yes⟩
private def limit : LegacyDeadline := ⟨grantFile.key,asked.issued.name,asked.received.name,210,320,.yes⟩
private def checkedWindow : AcceptanceWindow := ⟨grantFile.key,asked.issued.name,320,.yes⟩
private def response : RequestFile := ⟨asked,limit,checkedWindow⟩
private def fictional : ElectionFile := {request := some response}
private def cost : LegacyValue := ⟨grantFile.key,probate.fallAt,"EUR",6000,.yes⟩

set_option maxRecDepth 27000
set_option maxHeartbeats 84000000

theorem actual_share_calculation_and_the_bare_claim_have_their_own_evidence_and_remain_exact :
    quote.statutoryQuota claimant = some (mkRat 1 3) ∧
    claimant.halfValue quote valued = some (mkRat 20001 2) ∧
    (claimant.claimAgainst removed heir).established ∧
    (claimant.claimAgainst removed {heir with person := recipient}).established false ∧
    ( {claimant with legallyEffectiveWaiverUnder2346 := .yes}.claimAgainst removed heir).established false ∧
    unresolved ({claimant with effectiveDeprivationOrUnworthiness := .unknown}.claimAgainst removed heir) ∧
    (claimant.halfValue quote {valued with atDeath := valued.atDeath+1}) = none := by decide +kernel

theorem testamentary_designation_of_the_compulsory_share_means_no_heirship_only_while_intent_is_doubtful :
    (clause.presumption claimant).established ∧
    ( {clause with stillDoubtfulWhetherHeirAppointment := .no}.presumption claimant).established false ∧
    unresolved ({clause with stillDoubtfulWhetherHeirAppointment := .unknown}.presumption claimant) ∧
    ( {clause with claim.beneficiary := "Andere bedachte Person"}.presumption claimant).established false := by decide +kernel

theorem small_retained_shares_use_the_exact_unburdened_difference_and_have_their_own_debtor :
    (retained.claimAgainst claimant heir quote).established ∧
    retained.difference claimant quote valued = some (mkRat 20001 4) ∧
    ( {retained with actualShare := mkRat 1 6}.claimAgainst claimant heir quote).established false ∧
    ( {retained with assessmentUsesShareWithout2306Burden := .unknown}.difference claimant quote valued) = none ∧
    (retained.claimAgainst claimant {heir with person := recipient} quote).established false := by decide +kernel

theorem heir_election_with_an_actually_proved_later_start_is_independent_of_the_burden_category :
    acceptedBeforeEarliestTime.regularStart = some 187 ∧
    acceptedBeforeEarliestTime.adaptedStart = some 240 ∧
    (acceptedBeforeEarliestTime.claim heir).established ∧
    ( {acceptedBeforeEarliestTime with appointment.kind := .isAppointedAsSubsequentHeir}.appointment.subsequentEquivalent claimant).established ∧
    ( {acceptedBeforeEarliestTime with appointment.kind := .other}.claim heir).established false ∧
    ( {acceptedBeforeEarliestTime with hearing.events := [{renounces with form := .other}]}.claim heir).established false := by decide +kernel

theorem a_completed_disclaimer_before_the_ordinary_boundary_survives_missing_burden_knowledge :
    renounces.time < 340 ∧
    earlyButWithoutProofOfKnowledge.hearing.replay.any (fun result => result.event.id == renounces.id && result.enabled.established) ∧
    unresolved earlyButWithoutProofOfKnowledge.clock ∧
    (earlyButWithoutProofOfKnowledge.claim heir).established := by decide +kernel

theorem true_disclaimer_and_retained_value_use_distinct_rules_with_appropriate_claim_value :
    (m.compulsoryClaimBeforeLegacy heir quote).established ∧
    (ElectionFile.disclaimed {actualRenunciation := some effectiveRefusal} m).established ∧
    (cost.offsets m {actualAcceptance := some acceptance} heir quote valued).established ∧
    cost.remaining m quote valued = some (mkRat 8001 2) ∧
    ( {cost with grossFor2307OfTheExactBenefit := 20000}.remaining m quote valued) = some 0 ∧
    unresolved (cost.offsets m {} heir quote valued) ∧
    ( {cost with gift.original := "Anderer Bedachter"}.remaining m quote valued) = none := by decide +kernel

theorem the_heir_who_is_actually_burdened_can_only_trigger_a_fiction_through_a_valid_notice_and_closed_history :
    (fictional.fictiveDisclaimer m).established ∧
    ( {fictional with actualAcceptance := some acceptance}.fictiveDisclaimer m |> disputed) ∧
    unresolved ({fictional with request := some {response with window.noAcceptanceBeforeTheBoundary := .unknown}}.fictiveDisclaimer m) ∧
    ( {fictional with request := some {response with deadline.receiptAt := 211}}.fictiveDisclaimer m).established false ∧
    ( {asked with adequateDeadline := .no}.permitted m).established false := by decide +kernel

theorem one_successors_valid_disclaimer_of_half_does_not_cover_the_whole_legacy :
    (successorRefusesHalf.heirsShareRenunciation).established ∧
    let file : ElectionFile := {actualRenunciation := some successorRefusesHalf}
    unresolved (file.disclaimed m) ∧
    !((m.findings file heir cost quote valued).any (fun row =>
      row.id == "2307-effective-disclaimer-of-this-legacy-permits-claiming-the-compulsory-share" && row.guard.established)) := by decide +kernel

theorem the_alternative_claim_identifies_the_actual_debtor_and_provision :
    let outside : Legatee := {m with entitlement := .fromAnotherProvision claimant.key heir.person "Geprüfte Sondergrundlage im konkreten Erbfall" 1990 "EUR" .yes}
    heir.person ≠ secondHeir.person ∧
    (outside.compulsoryClaimBeforeLegacy heir quote).established ∧
    (outside.compulsoryClaimBeforeLegacy secondHeir quote).established false := by decide +kernel

theorem a_transient_stay_abroad_does_not_supply_the_same_lower_boundary_as_a_last_foreign_domicile :
    let formallyRecorded := {renounces with declaredAt := 430,time := 450}
    let stayBased := {ground 187 520 with
      heirAbroadAtStart := .yes
      deadline := {(ground 187 520).deadline with period := some .sixMonths}}
    let residenceBased := {stayBased with decedentLastDomicileOnlyAbroad := .yes}
    let proofOfStay := {earlyButWithoutProofOfKnowledge with
      hearing := {hearing stayBased with events := [formallyRecorded]}}
    let proofOfResidence := {earlyButWithoutProofOfKnowledge with
      hearing := {hearing residenceBased with events := [formallyRecorded]}}
    proofOfStay.hearing.replay.any (fun result => result.event.id == formallyRecorded.id && result.enabled.established) ∧
    unresolved (proofOfStay.claim heir) ∧
    (proofOfResidence.claim heir).established := by decide +kernel

theorem confirming_a_later_start_preserves_a_disclaimer_before_the_proved_earliest_boundary :
    let stillEarly := {renounces with declaredAt := 270,time := 280}
    let certainty := {earlyButWithoutProofOfKnowledge with
      hearing := {earlyButWithoutProofOfKnowledge.hearing with events := [stillEarly]}}
    let laterKnown := {certainty with knowledge := boundKnowledge}
    boundKnowledge.learned.atTime < stillEarly.time ∧
    stillEarly.time < 340 ∧
    (certainty.claim heir).established ∧
    laterKnown.adaptedStart = some 240 ∧
    (laterKnown.withinEarliestRegularBoundary).established ∧
    (laterKnown.claim heir).established := by decide +kernel

#print axioms confirming_a_later_start_preserves_a_disclaimer_before_the_proved_earliest_boundary
#print axioms a_transient_stay_abroad_does_not_supply_the_same_lower_boundary_as_a_last_foreign_domicile
#print axioms actual_share_calculation_and_the_bare_claim_have_their_own_evidence_and_remain_exact
#print axioms testamentary_designation_of_the_compulsory_share_means_no_heirship_only_while_intent_is_doubtful
#print axioms small_retained_shares_use_the_exact_unburdened_difference_and_have_their_own_debtor
#print axioms heir_election_with_an_actually_proved_later_start_is_independent_of_the_burden_category
#print axioms a_completed_disclaimer_before_the_ordinary_boundary_survives_missing_burden_knowledge
#print axioms true_disclaimer_and_retained_value_use_distinct_rules_with_appropriate_claim_value
#print axioms the_heir_who_is_actually_burdened_can_only_trigger_a_fiction_through_a_valid_notice_and_closed_history
#print axioms one_successors_valid_disclaimer_of_half_does_not_cover_the_whole_legacy
#print axioms the_alternative_claim_identifies_the_actual_debtor_and_provision

end GermanLegalLean.Verification.IndependentCompulsoryShareElections
