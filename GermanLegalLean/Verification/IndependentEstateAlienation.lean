import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingBenefitAndLiability

namespace GermanLegalLean.Verification.IndependentEstateAlienation

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleAgreement InheritanceSaleDelivery
open InheritanceSaleAnalogies (Assessment Concealment earlierSaleSource)
open InheritanceSaleCorrespondingBenefitAndLiability
open InheritanceSaleInternalAccounts (Transfer Outlay)
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 30000
set_option maxHeartbeats 120000000

private def e (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def isDispute (g : Guard) : Bool := isOpen g && g.gaps.any (·.evidence == Evidence.disputed)
private def estate : IntestateSuccession.Context :=
  ⟨"N-717","Genau beurteilte Nachlasszuordnung eines Drei-Personen-Nachlasses","Diana Sattler","Nachlass Sattler",100,700,.yes,.yes,.no⟩

private def agreed (deed seller buyer : String) (kind : DispositionKind) (t : Tick) (title : Title) : Agreement :=
  ⟨estate,deed,seller,buyer,.shareInTheEstate (mkRat 1 3),kind,e ("Wirksamer Vertrag: " ++ deed) t,
    e "Konkret festgestellter Tod der Erblasserin" 100,title,.yes,.yes,.yes⟩
private def recorded (a : Agreement) : Review :=
  ⟨a,.recorded ⟨a.key,"Notarielle Urkunde zu " ++ a.deed,e ("Verkäufererklärung " ++ a.deed) (a.agreedAt.atTime - 3),
    e ("Käufererklärung " ++ a.deed) (a.agreedAt.atTime - 1),{declarations := .bilateral {} {},jointNotarialRecording := .yes},.yes⟩⟩
private def outgoing (kind : DispositionKind) : Assessment :=
  ⟨recorded (agreed "Urkunde über Anteil A-8" "Bruno Haag" "Ceyda Demir" kind 410
    (.acquiredUnderEarlierAgreement (e "Tatsächlich vollzogener Erwerb des Erbanteils A-8 durch Bruno" 230)
      "Früherer Kaufvertrag A-8" .yes)),.sameNotarialStandard,.yes⟩
private def subsequent : TransferEffectReview := ⟨outgoing .sale,[]⟩
private def basisForGift : TransferEffectReview :=
  let assessment := outgoing .gift
  let preliminary : TransferEffectReview := ⟨assessment,[]⟩
  let grounds : List InheritanceSaleCorrespondingEffects.Question := [.estateAdvantage,.retainedPart,.replacement,.defectWarranty,.mergedRelation,.expenses]
  ⟨assessment,grounds.map (fun q => ⟨preliminary.key,q,"Genau geprüfter Ansatz der entsprechenden Erbschaftswirkung für diese wirksame Schenkung",.yes⟩)⟩

private def benefit (b : TransferEffectReview) (event : Occurrence) (kind : BenefitKind) : Benefit :=
  ⟨b.key.agreement,"Der Vorteil im erworbenen ursprünglichen Erbanteil A-8",event,kind,.yes⟩
private def beforeAcquired := benefit subsequent (e "Wegfall ursprünglich bezeichnetes Vermächtnis vor dem früheren Erwerb" 190)
  (.legacyLapse "Vermächtnis VX-7" .yes)
private def benefitPassed : EarlierBenefit := ⟨subsequent.key,beforeAcquired.affectedPortion,beforeAcquired.event.name,
  beforeAcquired.event.atTime,"Früherer Kaufvertrag A-8",230,.yes⟩
private def afterAcquired := benefit subsequent (e "Auflage des betroffenen Erbteils fällt nachweislich weg" 310)
  (.chargeLapse "Auflage AX-3" .yes)

private def laterShare (b : TransferEffectReview) : Part := ⟨b.key.agreement,"Anderes später bei Bruno angefallenes Erbteil Z7",
  .laterCoheirLapse "Früherer Miterbe Walter Sander" .yes,.some (e "Anderer Nachlassanteil fällt bei Bruno an" 470),.noClearCoverageAfterInterpretation⟩
private def familyPaper (b : TransferEffectReview) : Part := ⟨b.key.agreement,"Gebundenes Familienbuch aus dem Haushalt",.familyPapers .yes,
  none,.noClearCoverageAfterInterpretation⟩

private def lost (b : TransferEffectReview) (kind : DepletionKind) (time : Tick) : Depletion :=
  ⟨⟨b.key.agreement,"Ein gesondert erfasstes Vermögensstück","Nachgewiesener Rechtsträger und genau zugeordnete Vermögensposition"⟩,
    e "Einzelner vorvertraglicher Vermögensvorgang für genau diese Sache" time,kind,.yes,.yes,.yes⟩
private def due (b : TransferEffectReview) (d : Depletion) (accepted : Evidence) : Replacement :=
  ⟨d,⟨d.key,b.key.agreement.buyer,b.key.effectiveAt,accepted⟩,
    some ⟨d.key,410,.yes,⟨42000,"EUR"⟩,some ⟨31500,"EUR"⟩,.yes⟩⟩
private def listedFault (b : TransferEffectReview) : LegalDefect :=
  ⟨b.key.agreement,"Reell geprüfter Pflichtteilsanspruch LP-9",b.key.effectiveAt,
    .coveredBurden .compulsoryShareBurden "Vorgang zur konkret festgestellten Pflichtteilslast" .yes⟩
private def hidden : Concealment := ⟨basisForGift.key.agreement,listedFault basisForGift,"Bruno Haag","Ceyda Demir",
  e "Rechtlich festgestelltes Arglistverhalten hinsichtlich LP-9" 405,.yes,e "Kausal entstandener Schaden LP-9" 457,
  ⟨23100,"EUR"⟩,.yes⟩

private def historical : Transfer :=
  let title := Title.inheritedByDisposition "Von Diana Sattler eröffnetes Testament" "Alice erbt den ursprünglichen Anteil A-8" .yes
  .purchase (recorded (agreed "Früherer Kaufvertrag A-8" "Alice Mohr" "Bruno Haag" .sale 205 title))
private def originalDebt (b : TransferEffectReview) : MergedRelation := ⟨b.key.agreement,"Reale frühere Forderung aus Vertrag V-7",
  "Alte gesicherte Forderung V-7",estate.decedent,"Alice Mohr",e "Erlöschen konkret durch Vereinigung beim wirklichen Erbfall" 100,
  .rightAndDebt,.yes,.yes⟩
private def historicalRelation : EarlierMerger :=
  ⟨subsequent.key,(originalDebt subsequent).relation,(originalDebt subsequent).assetOrClaim,historical,.yes⟩
private def invoice (b : TransferEffectReview) : Outlay :=
  ⟨b.key.agreement,"Anfall einer gesonderten notwendigen Sicherungsaufwendung",.yes,"Bruno Haag",e "Tatsächliche Sicherungskosten bezahlt" 338,
    ⟨70000,"EUR"⟩,.yes,.necessary .yes⟩

private def brunosOtherHeirship : Agreement :=
  agreed "Hypothetische andere Abrede über Brunos eigenen testamentarischen Anteil B4" "Bruno Haag" "Ceyda Demir" .sale 410
    (.inheritedByDisposition "Dianas von der Eröffnung erfasstes Testament"
      "Bruno hat separat den eigenen Erbteil B4 neben Alice und Walter erhalten" .yes)
private def equalization (person : String) : Benefit :=
  benefit subsequent (e "Ausgleichungspflicht wird für den tatsächlich übertragenen Anteil A-8 wirksam festgestellt" 340)
    (.coheirEqualization person "Nachgewiesene Ausgleichung eines Miterben für den gerade getrennten geerbten und weiterveräußerten Anteil A-8" .yes)

theorem derivatives_carry_contractual_effects_without_inventing_inheritance :
    subsequent.assessment.resale.established ∧
    (subsequent.context.review.contract.vestedInheritance earlierSaleSource).established false ∧
    (advantageOwed subsequent afterAcquired).established ∧
    (advantageOwed subsequent {afterAcquired with contract.deed := "Nicht genau derselbe Weiterverkauf"}).established false ∧
    isOpen (advantageOwed subsequent beforeAcquired) ∧
    (advantageOwed subsequent beforeAcquired (some benefitPassed)).established ∧
    (advantageOwed subsequent beforeAcquired (some {benefitPassed with passedWithTheVerifiedEarlierContractInThisExtent := .no})).established false := by decide +kernel

theorem later_shares_and_family_papers_follow_the_bound_presumption :
    (retainedPart subsequent (laterShare subsequent)).established ∧
    (retainedPart subsequent {laterShare subsequent with occurred := some (e "Früherer Anfall liegt vor Vertragsabschluss" 280)}).established false ∧
    (retainedPart subsequent {laterShare subsequent with interpretation := .explicitlyIncluded}).established false ∧
    (retainedPart subsequent (familyPaper subsequent)).established ∧
    isOpen (retainedPart subsequent {familyPaper subsequent with interpretation := .unknown}) := by decide +kernel

theorem loss_quantification_respects_kind_knowledge_and_the_separate_gift_exceptions :
    let loss := lost subsequent .gratuitouslyEncumbered 312
    let gift := lost basisForGift .gratuitouslyEncumbered 312
    replacementAmount subsequent (due subsequent loss .no) == some ⟨10500,"EUR"⟩ ∧
    (replacementExcludedByAwareness subsequent (due subsequent loss .yes)).established ∧
    isOpen (replacementOwed subsequent (due subsequent loss .unknown)) ∧
    (residualLossExclusion subsequent (lost subsequent .otherwiseDestroyed 317)).established ∧
    (InheritanceSaleAnalogies.GiftLoss.qualifies gift basisForGift.assessment).established ∧
    (replacementOwed basisForGift (due basisForGift gift .no)).established false ∧
    (InheritanceSaleAnalogies.GiftLoss.qualifies (lost basisForGift .otherwiseDestroyed 312) basisForGift.assessment).established false ∧
    (InheritanceSaleAnalogies.GiftLoss.qualifies (lost basisForGift .consumed 421) basisForGift.assessment).established false := by decide +kernel

theorem the_gift_title_exception_leaves_individual_causal_fraud_damages_possible :
    (limitedTitleWarranty subsequent (listedFault subsequent)).established ∧
    (limitedTitleWarranty basisForGift (listedFault basisForGift)).established false ∧
    (InheritanceSaleAnalogies.GiftTitleDefect.qualifies (listedFault basisForGift) basisForGift.assessment).established ∧
    (hidden.damagesOwed basisForGift.assessment).established ∧
    ({hidden with causallyIncurredDamageDueToThisSpecificConcealment := .no}.damagesOwed basisForGift.assessment).established false ∧
    ({hidden with concealment.atTime := 435}.damagesOwed basisForGift.assessment).established false := by decide +kernel

theorem former_merger_is_demonstrated_through_the_exact_historical_heir_and_legal_relationship :
    (mergerContinuation subsequent (originalDebt subsequent) (some historicalRelation)).established ∧
    (mergerRestoration subsequent (originalDebt subsequent) (some historicalRelation)).established ∧
    isOpen (mergerContinuation subsequent (originalDebt subsequent)) ∧
    (mergerContinuation subsequent {originalDebt subsequent with debtorOrBurdenHolderBeforeFall := "Bruno Haag"}
      (some historicalRelation)).established false ∧
    (mergerRestoration subsequent {originalDebt subsequent with separatelyNecessaryToRestoreBetweenTheseParties := .no}
      (some historicalRelation)).established false := by decide +kernel

theorem a_confirmed_seven_hundred_euro_outlay_survives_the_other_direction_of_the_gift_exceptions :
    (InheritanceSaleAnalogies.GiftLoss.qualifies (lost basisForGift .consumed 300) basisForGift.assessment).established ∧
    basisForGift.expenseAmount (invoice basisForGift) == some ⟨70000,"EUR"⟩ ∧
    (basisForGift.expenseOwed {invoice basisForGift with paidBy := "Fremde Person"}).established false ∧
    isOpen (basisForGift.expenseOwed {invoice basisForGift with amountIsConfirmed := .unknown}) := by decide +kernel

theorem genuinely_transferring_only_a_single_asset_does_not_establish_the_analogy :
    let a := outgoing .sale
    let different : Assessment := {a with transfer := recorded {a.transfer.contract with subject := .assetOnly "Nur ein einzelner Gegenstand A32"}}
    different.resale.established false := by decide +kernel

private def separateRole : ConcurrentCoheir :=
  let checked := equalization "Bruno Haag"
  ⟨subsequent.key,checked.affectedPortion,"Bruno Haag",
    "Nachgewiesene Ausgleichung eines Miterben für den gerade getrennten geerbten und weiterveräußerten Anteil A-8",
    checked.event.name,checked.event.atTime,"Brunos eigenständig testamentarisch erhaltener Anteil B4",
    mkRat 1 2,brunosOtherHeirship.title,.yes⟩

theorem separate_verified_capacity_qualifies_while_unbound_or_overlapping_capacity_stays_unsustained :
    (brunosOtherHeirship.vestedInheritance earlierSaleSource).established ∧
    (subsequent.context.review.contract.previouslyAcquired earlierSaleSource).established ∧
    isOpen (advantageOwed subsequent (equalization "Bruno Haag")) ∧
    (advantageOwed subsequent (equalization "Bruno Haag") none (some separateRole)).established ∧
    isOpen (advantageOwed subsequent (equalization "Bruno Haag") none (some {separateRole with debtor := "Walter Sander"})) ∧
    isOpen (advantageOwed subsequent (equalization "Bruno Haag") none (some {separateRole with atTime := 341})) ∧
    !(advantageOwed subsequent (equalization "Bruno Haag") none (some {separateRole with inheritedFraction := mkRat 3 4})).established ∧
    (advantageOwed subsequent (equalization "Walter Sander")).established := by decide +kernel

#print axioms derivatives_carry_contractual_effects_without_inventing_inheritance
#print axioms later_shares_and_family_papers_follow_the_bound_presumption
#print axioms loss_quantification_respects_kind_knowledge_and_the_separate_gift_exceptions
#print axioms the_gift_title_exception_leaves_individual_causal_fraud_damages_possible
#print axioms former_merger_is_demonstrated_through_the_exact_historical_heir_and_legal_relationship
#print axioms a_confirmed_seven_hundred_euro_outlay_survives_the_other_direction_of_the_gift_exceptions
#print axioms genuinely_transferring_only_a_single_asset_does_not_establish_the_analogy
#print axioms separate_verified_capacity_qualifies_while_unbound_or_overlapping_capacity_stays_unsustained

end GermanLegalLean.Verification.IndependentEstateAlienation
