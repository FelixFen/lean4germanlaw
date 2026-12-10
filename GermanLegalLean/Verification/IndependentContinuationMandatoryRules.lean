import GermanLegalLean.Statutes.BGB.ContinuedCommunityMandatoryRules
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationMandatoryRules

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

open ContinuedCommunityRefusal ContinuedCommunityAssets ContinuedCommunitySuccession
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def inForce : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩

open ContinuedCommunityExclusion ContinuedCommunityTestamentaryConsent ContinuedCommunityDescendantExclusion
open ContinuedCommunityEnding ContinuedCommunitySettlement ContinuedCommunityDistribution
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

private def testatorAct : Occurrence := ⟨"Eigener Errichtungsakt F52",331,.yes⟩
private def baseDocument := "Testament Z16"
private def will : FamilyWill :=
  ⟨spouses,contract.id,lost.estateId,"Nachlassakte K58",spouses.first,baseDocument,"Klausel Q9",testatorAct,
    .anotherTestamentaryForm "Rechtlich geprüftes wirksames Testament" baseDocument spouses.first testatorAct.name 331 .yes,.yes,.unknown⟩
private def individual : IndividualClause := ⟨will,.excludeDescendant,common.person,.yes⟩
private def notarialAct : Occurrence := ⟨"Eigenes Zustimmungshandeln V33",339,.yes⟩
private def ownConsent : ConsentInstrument :=
  ⟨.willClause individual.key,spouses.second,"Zustimmungsurkunde T80",.spousePersonally spouses.second,notarialAct,
    .notarized ⟨"Zustimmungsurkunde T80",spouses.second,notarialAct.name,339,"Zuständige Notarin","UR 23/26",.yes⟩,
    .known 343,.yes,.unknown,.yes⟩
private def realRoute : TestamentaryRoute := .individual (.documented ⟨ownConsent,.unknown,.unknown⟩)
private def twoChildReview : ContinuationReview :=
  {localReview with death.assessedAt := 700,roster.candidates := [common,otherCommon]}
private def twoCommon : ActiveContinuation :=
  {inForce with proceeding.continuation := twoChildReview, continuedPoolStillExistsAtAssessment := .no}
private def matter : TestamentaryMatter :=
  ⟨twoCommon,.noneProvedAfterCompleteReview .yes,individual,realRoute,.yes⟩
private def exclusion : ExclusionOrder := ⟨matter,common.person,.yes,.yes⟩
private def unsupportedExclusion : ExclusionOrder :=
  {exclusion with matter.route := .individual (.noneAfterExaminingThisClause .yes)}

private def actualEstate : IntestateSuccession.Context :=
  ⟨"Nur für die gesetzliche Quote ohne Fortsetzung","Bezug auf ursprüngliches Gesamtgut",spouses.first,lost.estateId,369,700,.yes,.yes,.yes⟩
private def marriedSurvivor : IntestateSuccession.Spouse :=
  ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
private def realQuota : IntestateSuccession.Facts := {
  context := actualEstate
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving otherCommon.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [],.line otherCommon.person .yes .yes []],.yes⟩
  }
  spouse := some marriedSurvivor
  spouseHistoryClosed := .yes
}
private def wrongSeparation : IntestateSuccession.Facts :=
  {realQuota with spouse := some {marriedSurvivor with separationOfProperty := .yes}}
private def wrongAdjustment : IntestateSuccession.Facts :=
  {realQuota with spouse := some {marriedSurvivor with adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2)}}
private def claimant : CompulsoryShareBasics.EligibleClaimant :=
  ⟨actualEstate,namedLiving common.person,.descendant 1 .yes,.no,.no,.no⟩
private def valuation : CompulsoryShareBasics.Valuation := ⟨claimant.key,369,200000,"EUR",.yes⟩
private def quota : HypotheticalShare :=
  ⟨contract.id,claimant,.fromIntestate realQuota .yes .yes,valuation,.yes,.yes,.unknown⟩
private def claim : ExclusionClaim := ⟨exclusion,"Persönlicher §1511-II-Anspruch P17",quota⟩

private def paid : ExclusionPayment :=
  ⟨"Konkret bewirkte Zahlung S77",claim.id,twoCommon.continuedPool,common.person,.known 404,.yes,.yes,.unknown,15000,.yes,none,.unknown⟩
private def excessPaid : ExclusionPayment := {paid with cents := 40000}
private def onlyPart := {excessPaid with attributablePartCents := some 15000,attributionOfThisPartVerified := .yes}
private def closing : EndContext := ⟨twoCommon,spouses.second,.known 520,.yes,.unknown⟩
private def settlement : SettlementPhase := ⟨.establishedElsewhere closing "Im Fall bestätigte Aufhebung M93" .yes,.stillUndivided .yes⟩
private def considered : Distribution := ⟨settlement,⟨600,.unknown,.unknown⟩⟩
private def assetLedger : DebtLedger := ⟨considered,[],.yes,⟨60000,.yes⟩⟩
private def surplus : Surplus := ⟨assetLedger,⟨60000,.yes⟩,.noneOwed .yes,.noneOwed .yes⟩
private def credit : CreditAtSettlement := ⟨claim,paid,surplus,.yes,.unknown,.no,.no⟩
private def benefiting : ContinuedInterest := ⟨twoCommon.continuedPool,otherCommon.person,"Verbleibender Anteil PW7",.atFirstDeath,.yes⟩
private def interior : InternalPaymentBurden := ⟨credit,benefiting,.yes,some 1,.yes⟩


open ContinuedCommunityTestamentaryTakeover
open ContinuedCommunityTakeover (TakenObject TakeoverExercise SurvivorSurvivalRecord)

private def asset := "Das nachgewiesene Landgut P38"
private def selected : TakenObject := .item asset .property .yes
private def currentValue : OrdinaryValue := ⟨twoCommon.continuedPool,asset,580,100000,.yes⟩
private def candidateA : ContinuedInterest := ⟨twoCommon.continuedPool,common.person,"Anteilsrecht K2",.atFirstDeath,.yes⟩
private def candidateB : ContinuedInterest := ⟨twoCommon.continuedPool,otherCommon.person,"Anteilsrecht K3",.atFirstDeath,.yes⟩
private def forLand (kind : WillKind) (recipient : String) : TestamentaryMatter :=
  let takeoverClause := {individual with kind := kind,subject := takeoverSubject asset recipient}
  {matter with
    clause := takeoverClause
    route := .individual (.documented ⟨{ownConsent with target := .willClause takeoverClause.key},.unknown,.unknown⟩)}
private def orderA : Order :=
  ⟨forLand .takeoverByDescendant common.person,considered,.descendant candidateA,selected,.ordinary (some currentValue),common.person,.yes,.no,none,.unknown⟩
private def orderB := {orderA with designated := .descendant candidateB,personNamedInThisTakeoverClause := otherCommon.person}
private def orderBRebound := {orderB with matter := forLand .takeoverByDescendant otherCommon.person}
private def orderBStale := {orderBRebound with matter.route := orderA.matter.route}
private def surviving : Order :=
  {orderA with
    matter := forLand .takeoverLandBySurvivor spouses.second
    designated := .survivingSpouse spouses.second ⟨.yes,.known 670⟩
    personNamedInThisTakeoverClause := spouses.second}
private def appraisal : FarmAppraisal :=
  ⟨twoCommon.continuedPool,asset,600,some 1800,.yes,some 95000,.yes⟩
private def farmTerm (choice : FarmTerm) (r : Order) : FarmTakeover :=
  ⟨r.matter.clause.key,asset,choice,appraisal,.yes,.yes,.yes⟩
private def actualExercise : TakeoverExercise :=
  ⟨"Konkrete Ausuebung G73",asset,common.person,.known 580,.yes,.unknown,.unknown,.yes,.yes,.unknown,.unknown⟩
private def actual : Exercise := ⟨orderA.matter.clause.key,actualExercise,.descendant candidateA⟩

open ContinuedCommunityMandatoryRules

private def genuineBelow := {surviving with term := .farm (farmTerm (.expresslyAtSetPrice 90000) surviving)}
private def genuineFloor := {surviving with term := .farm (farmTerm (.expresslyAtSetPrice 95000) surviving)}
private def unknownInterpretation := {surviving with term := .farm (farmTerm .interpretationUnknown surviving)}
private def concreteDeath := twoCommon.review.death
private def snapshot := "bgb-gii-xml-20261202-215508"
private def exam : LegalQuestion :=
  ⟨spouses,contract.id,considered.subject,asset,"Wertgrenze im betreffenden Teilungsgegenstand",600,snapshot,"Wortlautprofil"⟩
private def evaluate (a : Arrangement) (basis : Disagreement) : ContinuedCommunityMandatoryRules.Review :=
  ⟨a,⟨a.question,a.instrument.identifier,a.instrument.provision,.yes⟩,basis⟩
private def byWill : Arrangement := ⟨concreteDeath,exam,.testamentary will,.yes,.afterOpening⟩
private def alternateFarm := {byWill with question.object := "Anderes Landgut, dessen Daten ungeprüft sind"}

private def newAgreement (name : String) (signed starts : Tick) (change : MarriageContracts.Change) : OperativeAgreement :=
  let c := {contract with id := name,signed := .known signed,timing := .existing ⟨spouses,signed,880,.yes,.yes,.no⟩}
  let formId := name ++ " gemeinsamer Termin"
  let forA (who : String) : MarriageContracts.Appearance := ⟨who,who,formId,.known signed,.yes⟩
  ⟨c,⟨name,name ++ " Inhalt",.yes,[change],.yes⟩,
    .jointNotarial ⟨name,formId,"Notar G14",name ++ " Niederschrift",forA spouses.first,forA spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known starts,.yes,.yes,.yes⟩
private def alteration := newAgreement "Änderungsvertrag GT8" 302 304 (.other "Aufhebung ausschließlich der Fortsetzungsabrede")
private def actualRevocation : RevokingAgreement :=
  ⟨priorCommunity,continuation,alteration,contract.id,"Aufhebungsklausel L90",426,.yes,.yes,.unknown,.unknown⟩
private def revocationQuestion : LegalQuestion :=
  {exam with object := contract.id,operationAt := 304,issue := "Aufhebung der konkret vereinbarten Fortsetzung"}
private def changingContract : Arrangement := ⟨concreteDeath,revocationQuestion,.maritalContract alteration actualRevocation.relevantClause,.yes,.afterOpening⟩
private def differentBase := newAgreement "Anderer güterrechtlicher Vertrag M99" 224 225 .chooseCommunity
private def differentCommunity := {priorCommunity with agreement := differentBase}
private def otherRevocationContext : Arrangement := {changingContract with
  former.former := differentCommunity
  question.originalAgreement := differentBase.contract.id}
private def contractProspect : Arrangement := {
  changingContract with
  former.assessedAt := 345
  former.died := ⟨.no,none⟩
  applicationTime := .assessedWhileBothLive (joint 345).community .yes .unknown
  former.endedExactlyThisMarriage := .unknown
  former.formerCommunityContinuedUntilDeath := .unknown
  instrument := .otherContract ⟨spouses,"Vertrag nur über die künftige Teilung H95","Klausel über eine künftige Mindestquote",⟨"Getroffene Abrede",338,.yes⟩,.yes,.yes⟩
  question.object := "Terminlich eindeutig bestimmter künftiger Anteil"
  question.operationAt := 345
  question.issue := "Vorauswirkende Anordnung über die zwingende Mindestquote"}
private def anchoredEntry := "bgb.1483.1.1.spouses-can-provide-for-continued-community"
private def halfFloor := "bgb.1512.1.testamentary-reduction-of-the-later-share-to-no-less-than-half"
private def genericFinding (p : Nat) (pin : String) : Disagreement :=
  .other ⟨p,pin,"Konkreter zwingender rechtlicher Mindestinhalt dieser Klausel",.yes,.yes,.yes⟩

theorem farm_construction_reports_a_defined_four_case_comparison :
    (evaluate byWill (.farmPriceBelowEarnings genuineBelow)).forbidden.established ∧
    (evaluate byWill (.farmPriceBelowEarnings genuineFloor)).forbidden.established false ∧
    openIssue (evaluate byWill (.farmPriceBelowEarnings unknownInterpretation)).forbidden ∧
    openIssue (evaluate alternateFarm (.farmPriceBelowEarnings genuineBelow)).forbidden := by decide

theorem only_exact_section_reference_pairs_allow_the_explicit_comparison_and_supply_its_provenance :
    (evaluate changingContract (genericFinding 1483 "§1483 Absatz 99, nicht vorhandene Regel")).forbidden.established false ∧
    (evaluate changingContract (genericFinding 1483 halfFloor)).forbidden.established false ∧
    (evaluate changingContract (genericFinding 1483 anchoredEntry)).forbidden.established ∧
    (genericFinding 1483 anchoredEntry).sources == [anchoredEntry] ∧
    (evaluate changingContract (genericFinding 1452 "§1452 Absatz 1")).forbidden.established false := by decide

theorem legal_applicability_can_be_independently_reviewed_while_both_spouses_live :
    (evaluate contractProspect (genericFinding 1512 halfFloor)).forbidden.established ∧
    openIssue (evaluate {contractProspect with applicationTime := .assessedWhileBothLive (joint 345).community .unknown .unknown}
      (genericFinding 1512 halfFloor)).forbidden := by decide

theorem the_revoking_clause_reserves_only_its_own_underlying_marital_agreement :
    actualRevocation.effective.established ∧ (actualRevocation.forOpening twoCommon.review).established ∧
    (actualRevocation.sameArrangedClause changingContract).established ∧
    (actualRevocation.sameArrangedClause otherRevocationContext).established false ∧
    (evaluate otherRevocationContext (genericFinding 1483 anchoredEntry)).forbidden.established ∧
    ((evaluate otherRevocationContext (genericFinding 1483 anchoredEntry)).forbiddenAfterReservation actualRevocation).established ∧
    ((evaluate changingContract (genericFinding 1483 anchoredEntry)).forbiddenAfterReservation actualRevocation).established false := by decide

#print axioms farm_construction_reports_a_defined_four_case_comparison
#print axioms only_exact_section_reference_pairs_allow_the_explicit_comparison_and_supply_its_provenance
#print axioms legal_applicability_can_be_independently_reviewed_while_both_spouses_live
#print axioms the_revoking_clause_reserves_only_its_own_underlying_marital_agreement

end GermanLegalLean.Verification.IndependentContinuationMandatoryRules
