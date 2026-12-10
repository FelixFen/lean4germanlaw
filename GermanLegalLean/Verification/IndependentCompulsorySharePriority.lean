import GermanLegalLean.Statutes.BGB.CompulsoryShareDisclaimerAvoidance
import GermanLegalLean.Statutes.BGB.CompulsorySharePriority

namespace GermanLegalLean.Verification.IndependentCompulsorySharePriority

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics CompulsoryShareElections
open InheritanceAcceptance (Observed Ground)
open PerformanceBreach (Occurrence)
open TestamentaryLegacyAllocation (Legacy)
open Std.Internal (mkRat)
open CompulsoryShareDisclaimerAvoidance (LegacyDisclaimer OriginalDisclaimer BurdenRemoval LegacyNotice)
open CompulsorySharePriority (Proximity RightToCompulsoryShare AcceptedBenefit CompleteReview)
open InheritanceAvoidance.Avoidance (RelativeClock)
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

private def legacyDisclaimer : LegacyDisclaimer :=
  ⟨m,{actualRenunciation := some effectiveRefusal},effectiveRefusal.declaration.id,false,284⟩
private def reconsider (d : OriginalDisclaimer) (burdenName : String) (kind : BurdenKind) (baseTime : Tick) :
    CompulsoryShareDisclaimerAvoidance.Review :=
  let b : BurdenRemoval := ⟨d.person.key,d.legalInstrument,d.legalSubject,d.extent,burdenName,kind,
    ⟨"Wirksame Beseitigung derselben Belastung T401",baseTime-9,.yes⟩,.yes,.yes,.no⟩
  let discoveredAt := baseTime+15
  let clock : RelativeClock := {
    decedentLastDomicileOnlyAbroad := .no
    personAbroadAtStart := .no
    stayAssessedAt := some discoveredAt
    calendarStart := some discoveredAt
    calendarPeriod := some .sixWeeks
    regularFirstAfterEnd := some (baseTime+110)
    regularKnown := .yes
    forceMajeureProtection := .no
    capacityProtection := .no
    estateProtection := .no}
  ⟨d,b,⟨d.person.key,d.act,b.removal.name,⟨"Gesicherte neue Kenntnis des konkreten Wegfalls T402",discoveredAt,.yes⟩,.yes⟩,
    clock,⟨some baseTime,some 5000,.yes⟩⟩
private def reconsiderHeir := reconsider (.inheritance earlyButWithoutProofOfKnowledge) burden.burdenClause .namesExecutor renounces.time
private def reconsiderLegacy := reconsider (.legacy legacyDisclaimer) "Die vermachte Sammlung betreffende Auflage" .imposesOtherCharge 284
private def timelyProbate : InheritanceAcceptance.ActionEvent := {renounces with
  id := "Tatsächlich protokollierte Anfechtung T405"
  declaredAt := 261
  time := 264}
private def timelyBearers : LegacyNotice := ⟨claimant.key,legacyDisclaimer.event,recipient,heir.person,
  ⟨"Gegenüber dem konkreten Beschwerten erklärte Anfechtung T407",315,.yes⟩,
  ⟨"Rechtlicher Zugang der Anfechtung T408",319,.yes⟩,bearer heir.person 319,.yes,.yes,.yes⟩

private def parent : EligibleClaimant := {claimant with
  beneficiary := living "Rechtlich festgestellter Elternteil R410"
  relation := .parent .yes}
private def grandchild : EligibleClaimant := {claimant with
  beneficiary := living "Rechtlich festgestellte Enkelin desselben Stamms R412"
  relation := .descendant 2 .yes}
private def tree : IntestateSuccession.Family := {family with
  people := living parent.beneficiary.id :: living grandchild.beneficiary.id :: family.people
  descendants := ⟨[.line recipient .yes .yes [stem grandchild.beneficiary.id],stem other,stem alternative],.yes⟩}
private def complete : IntestateSuccession.Facts := {familyFacts with family := tree}
private def declaredClaim : RightToCompulsoryShare := .ordinary removed heir
private def relationTo (a : EligibleClaimant) (childPath : Option (List String)) : Proximity :=
  ⟨a,claimant,complete,[recipient],childPath,.yes⟩
private def scopeFor (a : EligibleClaimant) (benefit : String) (all : Evidence := .yes) : CompulsorySharePriority.Extent :=
  ⟨a.key,claimant.key,benefit,"Konkret ausgeschlossener eigener Anspruchsumfang R415",.yes,all⟩
private def nearerToGrandchild : CompulsorySharePriority.Review := ⟨relationTo grandchild (some [recipient,grandchild.beneficiary.id]),
  scopeFor grandchild declaredClaim.benefit,declaredClaim,.unknown⟩
private def admitted : InheritanceAcceptance.ActionEvent := {renounces with
  id := "Rechtswirksame Annahme des konkret Hinterlassenen R417"
  kind := .accept
  mistakeAsToGround := .no}
private def acceptsLink : InheritanceAvoidance.Link :=
  ⟨electionContext,{hearing (ground 187 340) with events := [admitted]},burden.callingGround,.yes⟩
private def actualAcceptance : AcceptedBenefit := .inheritance acceptsLink admitted.id
private def nearerToParent : CompulsorySharePriority.Review := ⟨relationTo parent none,
  scopeFor parent actualAcceptance.benefit,.unknown,actualAcceptance⟩

set_option maxRecDepth 27500
set_option maxHeartbeats 100000000

theorem an_unknown_removed_burden_can_support_a_timed_heir_challenge_after_the_valid_early_disclaimer :
    (earlyButWithoutProofOfKnowledge.claim heir).established ∧
    reconsiderHeir.cause.established ∧
    (reconsiderHeir.heirAvoidance timelyProbate .yes .yes).established ∧
    (reconsiderHeir.heirAvoidance {timelyProbate with toProbateCourt := .no} .yes .yes).established false ∧
    ( {reconsiderHeir with removal.knewAboutThisRemovalAtDisclaimer := .yes}.cause).established false ∧
    ( {reconsiderHeir with removal.removal.atTime := 227}.cause).established false := by decide +kernel

theorem the_legacy_challenge_uses_the_concrete_bearer_and_independent_relative_and_absolute_limits :
    reconsiderLegacy.cause.established ∧
    (reconsiderLegacy.legacyAvoidance timelyBearers).established ∧
    (reconsiderLegacy.legacyAvoidance {timelyBearers with addressee := "Nur das Nachlassgericht"}).established false ∧
    ( {reconsiderLegacy with absolute.firstAfterThirtyYears := some 310}.legacyAvoidance timelyBearers).established false ∧
    unresolved (reconsiderLegacy.legacyAvoidance {timelyBearers with authorizedToChallenge := .unknown}) := by decide +kernel

theorem confirmed_preexisting_knowledge_of_the_removal_is_disputed_in_the_ground_and_clock :
    let contradictory := {reconsiderLegacy with discovery.knowing.atTime := 279}
    disputed (contradictory.discovery.bound contradictory.original contradictory.removal) ∧
    unresolved contradictory.cause ∧ disputed contradictory.cause := by decide +kernel

theorem unknown_or_absent_monetary_entitlement_does_not_block_the_legacy_challenge :
    let independentlyChosen := {legacyDisclaimer with legatee.entitlement := .unknown}
    let legallyReview := {reconsiderLegacy with original := .legacy independentlyChosen}
    let stillNamedHeir := {legacyDisclaimer with legatee.entitlement := .ordinary {removed with
      effectiveExclusionFromSuccessionForThisPerson := .no}}
    let againstWord := {reconsiderLegacy with original := .legacy stillNamedHeir}
    (independentlyChosen.legatee.claimant.eligible).established ∧
    (independentlyChosen.file.actualDisclaimer independentlyChosen.legatee).established ∧
    legallyReview.cause.established ∧ (legallyReview.legacyAvoidance timelyBearers).established ∧
    againstWord.cause.established ∧ (againstWord.legacyAvoidance timelyBearers).established := by decide +kernel

theorem the_actual_near_claim_and_actual_acceptance_supply_distinct_types_of_scoped_priority :
    nearerToGrandchild.byRight.established ∧ nearerToParent.byAcceptance.established ∧
    ( {nearerToGrandchild with relationship.remotePath := some [alternative,grandchild.beneficiary.id]}.byRight).established false ∧
    ( {nearerToParent with scope.nearBenefit := "Andere Verfügung"}.byAcceptance).established false ∧
    (CompleteReview.fullBar ⟨grandchild,[nearerToGrandchild],.yes⟩).established ∧
    unresolved (CompleteReview.fullBar ⟨grandchild,[{nearerToGrandchild with scope.wholeRemoteClaim := .no}],.yes⟩) := by decide +kernel

theorem a_proved_deprivation_disputes_external_compulsory_entitlement_but_not_the_separate_actual_acceptance :
    let deprived := {claimant with effectiveDeprivationOrUnworthiness := .yes}
    let outside : RightToCompulsoryShare := .other deprived.key "Anders begründeter behaupteter Prüfungsvorrang" .yes
    let combined : CompulsorySharePriority.Review := ⟨{nearerToGrandchild.relationship with nearer := deprived},
      scopeFor grandchild outside.benefit,outside,.unknown⟩
    let inheritanceAcceptance := {nearerToParent with relationship.nearer := deprived}
    deprived.eligible.established false ∧ unresolved combined.byRight ∧ disputed combined.byRight ∧
    disputed (CompleteReview.fullBar ⟨grandchild,[combined],.yes⟩) ∧ inheritanceAcceptance.byAcceptance.established := by decide +kernel

#print axioms an_unknown_removed_burden_can_support_a_timed_heir_challenge_after_the_valid_early_disclaimer
#print axioms the_legacy_challenge_uses_the_concrete_bearer_and_independent_relative_and_absolute_limits
#print axioms confirmed_preexisting_knowledge_of_the_removal_is_disputed_in_the_ground_and_clock
#print axioms unknown_or_absent_monetary_entitlement_does_not_block_the_legacy_challenge
#print axioms the_actual_near_claim_and_actual_acceptance_supply_distinct_types_of_scoped_priority
#print axioms a_proved_deprivation_disputes_external_compulsory_entitlement_but_not_the_separate_actual_acceptance

end GermanLegalLean.Verification.IndependentCompulsorySharePriority
