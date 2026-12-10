import GermanLegalLean.Statutes.BGB.ContinuedCommunityShareOrders
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusionCases

namespace GermanLegalLean.BGB.ContinuedCommunityShareOrdersCases

open FamilySupport ContinuedCommunityShareOrders ContinuedCommunityTestamentaryConsent
open ContinuedCommunityDescendantExclusionCases (active benefitedName matter)
open ContinuedCommunityTestamentaryConsentCases (clause)
open ContinuedCommunitySettlementCases (declared retained pointAt)
open ContinuedCommunityEnding (SurvivorTermination)
open ContinuedCommunityDistribution (Distribution)
open ContinuedCommunitySuccession (ContinuedInterest)
open Std.Internal (mkRat)
open PerformanceBreach (Occurrence)

private def death := active.review.death
private def interest : ContinuedInterest := ⟨active.continuedPool,benefitedName,"Anteil A65",.atFirstDeath,.yes⟩
private def ended : SurvivorTermination := {declared with context.c := active}
def division : Distribution := ⟨{retained with ending := .declarationOrAgreement ended},pointAt 560⟩
private def future : Distribution := {division with point := pointAt 500}
def target (kind : WillKind) : ShareTarget := ⟨matter (clause kind interest.share),interest,division,.yes⟩
private def base : OriginalShareValue := .assessed ⟨active.continuedPool,interest.share,interest.person,560,8000,.yes⟩
private def reduceHalf : Reduction := ⟨target .reduceShare,base,.fraction (mkRat 1 2)⟩
private def fixedKeep : Reduction := {reduceHalf with retained := .fixedCents 5600}
private def belowHalf : Reduction := {reduceHalf with retained := .fixedCents 2000}
private def openBase : Reduction := {reduceHalf with original := .unknown}
private def restrictFuture : Reduction := {openBase with target.settlement := future}
private def closedBeforeShare : Reduction := {reduceHalf with target.matter.route := .individual (.noneAfterExaminingThisClause .yes)}

open CompulsoryShareDeprivation (Matter Conduct Maintenance GroundsStatement)
open CompulsoryShareBasics (EligibleClaimant)

private def will := (target .depriveShare).matter.clause.will
private def probate : IntestateSuccession.Context := ⟨will.probateCase,"Konkreter Erbfall zum Anteilsrecht",death.whoDied,death.estateId,410,640,.yes,.yes,.yes⟩
private def claimant : EligibleClaimant := ⟨probate,⟨interest.person,{atFall := .living}⟩,.descendant 1 .yes,.no,.no,.no⟩
private def firstOpening : Occurrence := ⟨"Ursprünglicher Tod E8",410,.yes⟩
private def firstEstate : Matter := ⟨claimant,firstOpening⟩
private def disposition : CompulsoryShareDeprivation.Disposition :=
  ⟨claimant.key,death.whoDied,will.document,will.clause,interest.share,will.execution,will.form,.no⟩
private def conduct : Conduct := ⟨claimant.key,⟨"Ermittelte Unterhaltsverletzung K45",290,.yes⟩,interest.person,.yes⟩
private def duty : Maintenance := ⟨claimant.key,conduct.event.name,"Gesetzliche Unterhaltspflicht D65",death.whoDied,.yes,.yes,.yes⟩
private def statement : GroundsStatement := ⟨claimant.key,will.document,will.clause,interest.share,will.execution.name,
  conduct.event.name,.yes,.unknown,.unknown⟩
private def direct : CompulsoryShareDeprivation.Review := ⟨firstEstate,disposition,.support conduct duty,statement,none⟩
private def still : CompulsoryShareForgiveness.Review := ⟨direct,
  .noForgiveness ⟨claimant.key,conduct.event.name,firstOpening.name,.yes⟩,.yes⟩
private def deprived : Deprivation := ⟨target .depriveShare,base,still,.whole,.yes⟩
private def noStatedReasons : Deprivation := {deprived with file.claimed.statement.adequatelyIdentifiesTheGroundAtExecution := .no}
private def noProof : Deprivation := {deprived with groundIndependentlyLegallyEstablished := .unknown}
private def absolved : CompulsoryShareForgiveness.Forgiveness := ⟨claimant.key,conduct.event.name,death.whoDied,interest.person,
  ⟨"Verzeihung G40",360,.yes⟩,.yes⟩
private def forgiven : Deprivation := {deprived with file.file := .forgiveness absolved}
private def insufficientExtent : Deprivation := {deprived with extent := .fixedPart 8001 .yes}

open CompulsoryShareProtection (clauseKey Risk OpeningReview TransferPlan Management AnnualAccount SuccessorMatter)

private def risk : Risk := ⟨clauseKey disposition,"Erhebliche Überschuldung F16",.overIndebtedness,.yes,.yes,.yes⟩
private def pendingRisk : OpeningReview := ⟨clauseKey disposition,risk.cause,firstOpening,.specificOverIndebtednessCeased .no⟩
private def plan : TransferPlan := ⟨clauseKey disposition,.propertyLeftToTheDescendant interest.share .yes,.subsequentHeirs,.yes,.yes⟩
private def admin : Management := ⟨clauseKey disposition,.propertyLeftToTheDescendant interest.share .yes,
  "Testamentsvollstrecker G3","Lebenszeitige Verwaltung A70",.yes,.yes⟩
private def sourceRecord : CompulsoryShareProtection.Review := ⟨firstEstate,disposition,risk,pendingRisk,some plan,some admin,none⟩
private def restrict : Protection := ⟨target .restrictShare,sourceRecord,.yes,.uponEntry .yes⟩
private def afterFormerParticipantDied : Protection := {restrict with target.interest.heldThisShareAtTime := .no}
private def notHeldAtStart : Protection := {restrict with historicalParticipation := .uponEntry .no}
private def gone : Protection := {restrict with file.opening.circumstances := .specificOverIndebtednessCeased .yes}
private def dubious : Protection := {restrict with file.opening.circumstances := .unknown}
private def onlyLegacy : Protection := {restrict with file.transfer := some {plan with mode := .subsequentLegatees}}
private def differentThing : Protection := {restrict with file.management := some {admin with property := .propertyLeftToTheDescendant "Andere Masse" .yes}}
private def annual : AnnualAccount := ⟨clauseKey disposition,interest.share,admin.executor,admin.assignment,
  "Abrechnungsjahr J26",525,580,"EUR-Cent",2000,500,.yes,.yes⟩
private def secondOpening : Occurrence := ⟨"Späterer Tod des Abkömmlings E9",600,.yes⟩
private def laterHeirs : IntestateSuccession.Facts := {
  context := ⟨"Zweiter Erbfall E70","Spätere gesetzliche Erben des beschränkten Abkömmlings",interest.person,
    "Anderer Nachlass E9",600,640,.yes,.yes,.yes⟩
  family := {
    people := [⟨"Mina",{atFall := .living}⟩,⟨"Deniz",{atFall := .living}⟩]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line "Mina" .yes .yes [],.line "Deniz" .yes .yes []],.yes⟩}
  spouseHistoryClosed := .yes}
private def whenPassing : SuccessorMatter := ⟨clauseKey disposition,interest.share,secondOpening,laterHeirs,.yes⟩
private def childFractions (r : Protection) :=
  (r.successors whenPassing).map (fun heirs => heirs.map (fun h => (h.person,h.quota)))
private def beneficiary := "Dritte Begünstigte Nora"
private def giftClause : IndividualClause := {clause .transferDeprivedAmount beneficiary with will.clause := "Zuwendung Z20"}
private def assign (origin : RemovedBy) (cents : Std.Internal.Rat) : GiftFromRemovedShare :=
  ⟨matter giftClause,origin,origin.target.matter.clause.key,beneficiary,.yes,cents,.yes⟩
private def partialGift := assign (.reduction fixedKeep) 1000
private def excessiveGift := assign (.reduction fixedKeep) 2401
private def giftOutOfWhole := assign (.deprivation deprived) 8000
private def ungroundedGift := assign (.deprivation noProof) 3500
private def firstGift := assign (.reduction fixedKeep) 2000
private def secondRecipient := "Dritter Begünstigter Erwin"
private def secondClause : IndividualClause := {clause .transferDeprivedAmount secondRecipient with will.clause := "Zuwendung Z21"}
private def secondGift : GiftFromRemovedShare := {firstGift with
  recipient := secondRecipient
  matter := matter secondClause}
private def tooManyGifts : GiftLedger := ⟨.reduction fixedKeep,[firstGift,secondGift],.yes⟩
private def enoughForBoth : GiftLedger := ⟨.reduction fixedKeep,[partialGift,{secondGift with actualAssignedCents := 1400}],.yes⟩
private def duplicated : GiftLedger := ⟨.reduction fixedKeep,[partialGift,partialGift],.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 72000
set_option maxHeartbeats 340000000

theorem reduction_preserves_at_least_half_and_preserves_unknown_baseline :
    reduceHalf.retainedCents = some 4000 ∧ reduceHalf.removedCents = some 4000 ∧
    fixedKeep.retainedCents = some 5600 ∧ fixedKeep.removedCents = some 2400 ∧
    belowHalf.applies.established false ∧ openBase.applies.established ∧ openBase.retainedCents = none ∧
    restrictFuture.allowedFormOfReduction.established ∧ restrictFuture.applies.established false ∧
    closedBeforeShare.applies.established false :=
  by decide

theorem deprivation_requires_named_proved_and_unforgiven_cause_without_requiring_actual_civil_deprivation :
    deprived.applies.established ∧ deprived.removedCents = some 8000 ∧
    noStatedReasons.applies.established false ∧ openGuard noProof.applies ∧
    forgiven.applies.established false ∧ insufficientExtent.applies.established false :=
  by decide

theorem protective_debt_order_enables_annual_yield_and_named_statutory_successors :
    restrict.ground.established ∧ restrict.transferApplies.established ∧ restrict.annualRight.established ∧
    restrict.annualAmount annual (some whenPassing) = some 1500 ∧
    childFractions restrict = some [("Mina",mkRat 1 2),("Deniz",mkRat 1 2)] ∧
    childFractions afterFormerParticipantDied = childFractions restrict ∧ notHeldAtStart.ground.established false ∧
    childFractions onlyLegacy = childFractions restrict ∧ gone.ground.established false ∧ openGuard dubious.ground ∧
    differentThing.annualRight.established false :=
  by decide

theorem multiple_grants_are_compared_together_without_automatically_prioritizing_a_clause :
    firstGift.applies.established ∧ secondGift.applies.established ∧ tooManyGifts.totalClaims = 4000 ∧
    tooManyGifts.covered.gaps.any (·.evidence == .disputed) ∧
    openGuard (tooManyGifts.allocationFor firstGift) ∧ openGuard (tooManyGifts.allocationFor secondGift) ∧
    enoughForBoth.totalClaims = 2400 ∧ (enoughForBoth.allocationFor partialGift).established ∧
    duplicated.totalClaims = 1000 ∧ (duplicated.allocationFor partialGift).established :=
  by decide

theorem a_third_partys_grant_cannot_exceed_the_amount_actually_removed :
    partialGift.applies.established ∧ excessiveGift.applies.established false ∧ giftOutOfWhole.applies.established ∧
    openGuard ungroundedGift.applies ∧
    openGuard ({partialGift with sourceClause := giftOutOfWhole.sourceClause}.applies) ∧
    ({partialGift with recipientIsThirdPersonForThisAssignment := .no}.applies).established false :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGSA-" ++ id,story,findings,some death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "HALBIERUNG-ODER-ZULAESSIGER-FESTBETRAG" "Der konkret vor der Verfügung gebührende Anteil beträgt 8.000 Cent. Die Hälfte oder ein verbleibender Betrag von 5.600 Cent genügen der Grenze."
    (reduceHalf.rules ++ fixedKeep.rules),
  demo "ZU-WEITGEHENDE-HERABSETZUNG-UND-OFFENER-WERT" "Ein verbleibender Betrag von 2.000 Cent aus 8.000 Cent unterschreitet die Grenze. Eine festgelegte hälftige Herabsetzung bleibt bei noch offenem Ausgangswert unbeziffert."
    (belowHalf.rules ++ openBase.rules ++ restrictFuture.rules ++ closedBeforeShare.rules),
  demo "ENTZIEHUNG-VERLANGT-GRUND-ANGABE-UND-NACHWEIS" "Der konkret bezeichnete und rechtlich festgestellte Entziehungsgrund trägt die Anordnung des Anteilsentzugs. Fehlende Grundangabe, fehlender Nachweis oder spätere Verzeihung ergeben Gegenfälle."
    ([deprived,noStatedReasons,noProof,forgiven,insufficientExtent].flatMap (·.rules)),
  demo "FORTBESTEHENDE-GEFAEHRDUNG-REINERTRAG-UND-NACHFOLGE" "Erhebliche Überschuldung war bei Errichtung begründet und beim ersten Tod noch gegeben. Der jährliche Reinertrag beträgt 1.500 Cent. Der spätere Erbfall bestimmt zwei gesetzliche Nachfolger zu jeweils einer Hälfte."
    (restrict.rules (some whenPassing) (some annual) ++ onlyLegacy.rules (some whenPassing) none ++
      afterFormerParticipantDied.rules (some whenPassing) (some annual) ++ notHeldAtStart.rules),
  demo "GEFAEHRDUNG-ENTFALLEN-ODER-FREMDES-VERMOEGEN" "Nachweislich weggefallene Überschuldung oder ungeklärte Fortdauer wirken sich auf die Schutzanordnung aus. Eine Verwalteranordnung für fremdes Vermögen erfasst den konkret geschützten Anteil nicht."
    (gone.rules ++ dubious.rules ++ differentThing.rules),
  demo "ZUWEISUNG-AN-DRITTE-NUR-BIS-ZUR-WIRKSAMEN-ENTZIEHUNG" "Bei einem wirksam entzogenen Betrag von 2.400 Cent reicht die Grundlage für eine Zuwendung von 1.000 Cent. 2.401 Cent überschreiten die Grundlage. Zusätzlich wird die zulässige Zuwendung aus einem vollständig entzogenen Anteil geprüft."
    [partialGift.rule,excessiveGift.rule,giftOutOfWhole.rule,ungroundedGift.rule],
  demo "KONKURRIERENDE-ZUWENDUNGEN-UND-DOPPELBUCHUNG" "Zwei Klauseln zu je 2.000 Cent passen einzeln in den Wert von 2.400 Cent. Gemeinsam überschreiten sie die Grenze, und die Priorität bleibt ungeklärt. Zwei verschiedene Klauseln, die zusammen 2.400 Cent ergeben, sind gedeckt. Eine identische Doppelerfassung wird nur einmal gezählt."
    [firstGift.rule,secondGift.rule,tooManyGifts.rule firstGift,tooManyGifts.rule secondGift,enoughForBoth.rule partialGift,
      duplicated.rule partialGift]]

def package : Package := ⟨"continued-community-share-orders","Herabsetzung, Entziehung, Schutz und Zuwendung eines Anteils nach §§ 1512–1514 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityShareOrdersCases
