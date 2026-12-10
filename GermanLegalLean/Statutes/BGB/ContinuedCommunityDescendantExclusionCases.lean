import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryConsentCases
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistributionCases

namespace GermanLegalLean.BGB.ContinuedCommunityDescendantExclusionCases

open FamilySupport ContinuedCommunityEntry ContinuedCommunityDescendantExclusion ContinuedCommunityAssets
open ContinuedCommunityTestamentaryConsent
open ContinuedCommunityEntryCases (fixture)
open ContinuedCommunityTestamentaryConsentCases (clause individual)
open ContinuedCommunitySettlementCases (oldPool declared retained pointAt)
open ContinuedCommunityDistribution
open ContinuedCommunitySuccession (ContinuedInterest)
open Std.Internal (Rat mkRat)

def excludedName := "Gemeinsames Kind C7"
def benefitedName := "Weiteres gemeinsames Kind A65"
def unaffectedName := "Drittes gemeinsames Kind R72"
private def onlyFormer := "Außerhalb der Fortsetzung B86"
private def death := fixture.death
private def alive (name : String) : IntestateSuccession.Person := ⟨name,{atFall := .living}⟩
private def persons := [excludedName,benefitedName,unaffectedName,onlyFormer]
private def probate : IntestateSuccession.Context := ⟨"Nachlassakte für Hanna N9","Eheliches Gesamtgut ohne Fortsetzung",
  death.whoDied,death.estateId,410,640,.yes,.yes,.yes⟩
private def legalSpouse : IntestateSuccession.Spouse :=
  ⟨death.survivor,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
private def hypothetical : IntestateSuccession.Facts := {
  context := probate
  spouse := some legalSpouse
  spouseHistoryClosed := .yes
  family := {
    people := (death.survivor :: persons).map alive
    legalRelationshipsReviewed := .yes
    descendants := ⟨persons.map (fun p => .line p .yes .yes []),.yes⟩}}
private def roster : DescendantRoster := ⟨[
  ⟨excludedName,.yes,.yes,.yes⟩,⟨benefitedName,.yes,.yes,.yes⟩,⟨unaffectedName,.yes,.yes,.yes⟩,⟨onlyFormer,.yes,.no,.yes⟩],
  .computed hypothetical .yes,.yes⟩
def active : ActiveContinuation := {oldPool with proceeding.continuation.roster := roster}
def matter (c : IndividualClause) : TestamentaryMatter := ⟨active,.noneProvedAfterCompleteReview .yes,c,individual c,.yes⟩
private def excludeClause (name : String) := clause .excludeDescendant name
def excluded : ExclusionOrder := ⟨matter (excludeClause excludedName),excludedName,.yes,.yes⟩
private def wrongChild : ExclusionOrder := ⟨matter (excludeClause onlyFormer),onlyFormer,.yes,.yes⟩
private def possibleWholeExclusion : ExclusionOrder := {excluded with matter.wholeExclusion := .unknown}
private def consentAbsent : ExclusionOrder := {excluded with matter.route := .individual (.noneAfterExaminingThisClause .yes)}
private def continuedAfterExclusionsOpen : ExclusionOrder := {excluded with
  legallyContinuesWithRemainingParticipantsDespiteThisExclusion := .unknown}
private def eligible : CompulsoryShareBasics.EligibleClaimant := ⟨probate,alive excludedName,.descendant 1 .yes,.no,.no,.no⟩
private def basis : HypotheticalShare := ⟨death.former.agreement.contract.id,eligible,.fromIntestate hypothetical .yes .yes,
  ⟨eligible.key,410,32000,"EUR",.yes⟩,.yes,.yes,.unknown⟩
def claim : ExclusionClaim := ⟨excluded,"Sonderanspruch G4",basis⟩
private def otherPoolAmount : ExclusionClaim := {claim with calculation.onlyAttributedFormerPoolShareWithoutContinuation := .no}
private def uncertainEstateValuation : ExclusionClaim := {claim with calculation.valuation.completeLegallyAppraisedNetEstateUnder2311 := .unknown}
private def wrongRegimeFamily : IntestateSuccession.Facts := {hypothetical with spouse := some {legalSpouse with separationOfProperty := .yes}}
private def wrongGainsFamily : IntestateSuccession.Facts := {hypothetical with spouse := some {legalSpouse with adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2)}}
private def incorrectSpouse : IntestateSuccession.Facts := {hypothetical with spouse := some {legalSpouse with id := excludedName}}
private def actualSpousalExclusion : IntestateSuccession.Facts := {hypothetical with spouse := some {legalSpouse with
  decedentEntitledToAnnulment := .yes
  decedentAppliedForAnnulment := .yes}}
private def calculatesOn (f : IntestateSuccession.Facts) : ExclusionClaim := {claim with calculation.quota := .fromIntestate f .yes .yes}

open ContinuedCommunityEnding (SurvivorTermination)

private def customEnd : SurvivorTermination := {declared with context.c := active}
private def sequence : Distribution := ⟨{retained with ending := .declarationOrAgreement customEnd},pointAt 560⟩
private def balance : Surplus := ⟨⟨sequence,[],.yes,⟨20000,.yes⟩⟩,⟨20000,.yes⟩,.noneOwed .yes,.noneOwed .yes⟩
private def paid : ExclusionPayment := {
  id := "Wirksam bewirkte Teilzahlung T6"
  claim := claim.id
  pool := active.continuedPool
  payee := excludedName
  paidAt := .known 485
  legallyPaidFromTheSpecifiedContinuedPool := .yes
  paidTowardsThisPreciseClaim := .yes
  cents := 1500
  amountLegallyEstablished := .yes}
private def posted : CreditAtSettlement := ⟨claim,paid,balance,.yes,.unknown,.no,.no⟩
private def distinctInclusion : CreditAtSettlement := {posted with anotherEffectiveAccountingAgreementDisplacesInclusion := .yes}
private def distinctDeduction : CreditAtSettlement := {posted with anotherEffectiveAccountingAgreementDisplacesDescendantsDeduction := .yes}
private def noPayment : CreditAtSettlement := {posted with payment.paidAt := ⟨.no,none⟩}
private def openPayment : CreditAtSettlement := {posted with payment.paidAt := {occurred := .unknown}}
private def cannotTellPostingOrder : CreditAtSettlement := {posted with payment.paidAt := .known 560}
private def markedBeforeEntry : ExclusionPayment := {paid with paidAt := .known 410}
private def paidTooMuch : ExclusionPayment := {paid with cents := 5000}
private def allowedIncludedPart : ExclusionPayment := {paidTooMuch with attributablePartCents := some 2200,attributionOfThisPartVerified := .yes}
private def paidBeforeEarliest : ExclusionPayment := {paid with paidAt := .known 400}
private def benefitedInterest : ContinuedInterest := ⟨active.continuedPool,benefitedName,"Anteil A65",.atFirstDeath,.yes⟩
private def untouchedInterest : ContinuedInterest := ⟨active.continuedPool,unaffectedName,"Anteil R72",.atFirstDeath,.yes⟩
private def burden : InternalPaymentBurden := ⟨posted,benefitedInterest,.yes,some 1,.yes⟩
private def untouched : InternalPaymentBurden := ⟨posted,untouchedInterest,.no,none,.yes⟩
private def openBurden : InternalPaymentBurden := ⟨posted,untouchedInterest,.unknown,none,.unknown⟩
private def partialBurden : InternalPaymentBurden := {burden with covered.payment := allowedIncludedPart}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def contradiction (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 68000
set_option maxHeartbeats 340000000

theorem common_descendant_and_required_participation_belong_to_this_concrete_will_and_pool :
    excluded.ordered.established ∧ excluded.excludesParticipation.established ∧ wrongChild.ordered.established false ∧
    consentAbsent.excludesParticipation.established false ∧ openGuard possibleWholeExclusion.excludesParticipation ∧
    openGuard continuedAfterExclusionsOpen.excludesParticipation :=
  by decide

theorem hypothetical_quota_determines_special_amount_in_former_pool_without_altering_succession :
    basis.quota.statutoryQuota eligible = some (mkRat 3 16) ∧ claim.ground.established ∧ claim.cents = some 3000 ∧
    (calculatesOn actualSpousalExclusion).cents = some 4000 ∧ otherPoolAmount.cents = none ∧
    uncertainEstateValuation.ground.established ∧ uncertainEstateValuation.cents = none :=
  by decide

theorem counterfactual_keeps_the_existing_matrimonial_regime_and_tests_the_actual_spouse :
    contradiction ((calculatesOn wrongRegimeFamily).calculation.quantified excluded) ∧
    (calculatesOn wrongRegimeFamily).cents = none ∧ contradiction ((calculatesOn wrongGainsFamily).calculation.quantified excluded) ∧
    (calculatesOn wrongGainsFamily).cents = none ∧ openGuard ((calculatesOn incorrectSpouse).calculation.quantified excluded) :=
  by decide

theorem only_actual_payment_and_the_proved_allocated_amount_are_booked_at_division :
    posted.amounts.map (·.correctedFundCents) = some 21500 ∧ posted.amounts.map (·.descendantNetHalfCents) = some 9250 ∧
    noPayment.settlementScope.established false ∧ openGuard openPayment.settlementScope ∧ openGuard cannotTellPostingOrder.settlementScope ∧
    (paidBeforeEarliest.performed claim).established false ∧ openGuard (markedBeforeEntry.performed claim) ∧
    ({markedBeforeEntry with afterEntryWithinSameTick := .no}.performed claim).established false ∧
    ({markedBeforeEntry with afterEntryWithinSameTick := .yes}.performed claim).established ∧
    (paidTooMuch.performed claim).established ∧ contradiction (paidTooMuch.postable claim) ∧
    ({posted with payment := allowedIncludedPart}.amounts.map CreditAmounts.descendantNetHalfCents) = some 8900 :=
  by decide

theorem only_an_actual_beneficiary_bears_internal_burden_for_the_allocated_payment :
    burden.applies.established ∧ burden.amount = some 1500 ∧ untouched.applies.established false ∧
    untouched.amount = none ∧ openGuard openBurden.applies ∧
    partialBurden.amount = some 2200 ∧
    ({burden with covered.payment := paidTooMuch}.amount) = none :=
  by decide

theorem a_specific_accounting_departure_only_affects_its_own_operation :
    (distinctInclusion.statutoryFor .includeInPool).established false ∧
    (distinctInclusion.statutoryFor .debitDescendants).established ∧
    (distinctDeduction.statutoryFor .includeInPool).established ∧
    (distinctDeduction.statutoryFor .debitDescendants).established false ∧
    distinctInclusion.amounts.isNone ∧ distinctDeduction.amounts.isNone :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGAK-" ++ id,story,findings,some death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "KONKRETES-GEMEINSAMES-KIND-MIT-WIRKSAMER-KLAUSEL" "Nur das von dieser wirksamen Verfügung betroffene gemeinsame Kind wird von der konkreten Fortsetzung ausgeschlossen. Seine Rechtsstellung im Nachlass ist eine eigene Frage."
    claim.rules,
  demo "FREMDES-KIND-ODER-FEHLENDE-ZUSTIMMUNG" "Der einseitige Abkömmling und die fehlende besondere Zustimmung werden als eigenständige Gegenfälle geprüft."
    ({claim with order := wrongChild}.rules ++ {claim with order := consentAbsent}.rules),
  demo "FORTBESTAND-NACH-AUSSCHLIESSUNG-OFFEN" "Der Fortbestand mit den übrigen Abkömmlingen oder ein rechtlich möglicher vollständiger Ausschluss der Fortsetzung ist noch offen."
    ({claim with order := continuedAfterExclusionsOpen}.rules ++ {claim with order := possibleWholeExclusion}.rules),
  demo "QUOTENRECHNUNG-MIT-EHELICHEM-VORSACHVERHALT" "Der besondere Betrag wird aus 32.000 Cent aus dem früheren ehelichen Gesamtgut und einer gesetzlichen Quote von drei Sechzehnteln errechnet. Ein tatsächlich rechtlich begründeter Ausschluss des Ehegatten ändert die Quote."
    (claim.rules ++ (calculatesOn actualSpousalExclusion).rules),
  demo "WERT-ODER-GUETERSTAND-PASST-NICHT-ZUM-HYPOTHETISCHEN-ERBFALL" "Ungeklärte Bewertung und ein Betrag aus einer anderen Masse führen zu keiner Bezifferung. Fälschlich angesetzte Gütertrennung oder Zugewinn widersprechen der zum Erbfall festgestellten ehelichen Gütergemeinschaft."
    (uncertainEstateValuation.rules ++ otherPoolAmount.rules ++ (calculatesOn wrongRegimeFamily).rules ++ (calculatesOn wrongGainsFamily).rules),
  demo "ABSCHLAG-NUR-FUER-TATSAECHLICHE-ZAHLUNG" "Der ausgeschlossene Abkömmling erhält 1.500 Cent auf den Anspruch von 3.000 Cent. Die Rechnung verwendet die geflossene Zahlung. Bei lediglich geplanter oder zeitlich nicht eingeordneter Zahlung bleibt die Buchung aus."
    (posted.rules ++ noPayment.rules ++ openPayment.rules ++ cannotTellPostingOrder.rules),
  demo "GLEICHMARKE-ZUM-ERBFALL-UND-UEBERZAHLUNG" "Die tatsächliche Reihenfolge der Zahlung zur Entstehung der Fortsetzung ist bei Gleichmarke maßgeblich. Bei einer Zahlung von 5.000 Cent dürfen die geprüften 2.200 Cent auf den besonderen Anspruch übernommen werden, sobald genau dieser Teil rechtlich zugeordnet ist."
    ({posted with payment := markedBeforeEntry}.rules ++ {posted with payment := paidTooMuch}.rules ++
      {posted with payment := allowedIncludedPart}.rules),
  demo "INNENLAST-NACH-BELEGTEM-VORTEIL" "Der tatsächlich begünstigte Abkömmling trägt die nachgewiesene interne Last. Ein Abkömmling ohne Vorteil trägt keine solche Last. Bei einem ungeklärten Vorteil bleibt die Innenzuordnung offen."
    (burden.rules ++ untouched.rules ++ openBurden.rules),
  demo "ABWEICHUNG-NUR-FUER-DIE-BEZEICHNETE-BUCHUNG" "Die konkret als zulässig geprüfte abweichende Abrede zu einer Buchung lässt den anderen vom Gesetz vorgesehenen Rechnungsschritt weiter gelten."
    (distinctInclusion.rules ++ distinctDeduction.rules)]

def package : Package := ⟨"continued-community-descendant-exclusion","Ausschließung eines gemeinschaftlichen Abkömmlings und Zahlung aus dem Gesamtgut (§ 1511 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityDescendantExclusionCases
