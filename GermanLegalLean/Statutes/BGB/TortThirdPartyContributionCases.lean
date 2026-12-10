import GermanLegalLean.Statutes.BGB.TortThirdPartyContribution
import GermanLegalLean.Statutes.BGB.TortThirdPartyDamageCases

namespace GermanLegalLean.BGB.TortThirdPartyContributionCases

open Std.Internal (Rat mkRat)
open TortFoundationsCases (event asOf)
open TortPersonalDamageCases (harmed)
open TortThirdPartyContribution
open TortThirdPartyDamageCases (fatal bereave)
open DamageCompensation (Mitigation)

private def claim : ThirdPartyClaim := .bereavement bereave fatal
private def fault : Mitigation :=
  { victimRole := harmed.key.injured
    personalFaultInConduct := .yes
    noAttributableThirdPartyFault := .yes
    contributedToOriginOfDamage := .yes
    omissionCausallyIncreasedDamage := .no
    justifiedPayableShare := .found (mkRat 1 2) }
private def review : ContributionReview :=
  ⟨claim.key,event "Eingetretenes seelisches Leid" 129,.yes,.yes,fault,.unknown⟩
private def inconsistentAmount : ContributionReview := {review with assessment.originalSum := .found 10000}
private def tooEarly : ContributionReview := {review with lossOccurrence.atTime := 120}

theorem contribution_of_the_primary_victim_uses_the_independently_assessed_third_party_loss :
    (review.applies claim harmed asOf).established ∧
    review.adjustedPayment claim harmed asOf = some (mkRat 1500 1) ∧
    (tooEarly.applies claim harmed asOf).established false ∧
    inconsistentAmount.principal claim = .disputed ∧
    inconsistentAmount.adjustedPayment claim harmed asOf = none := by
  refine ⟨?_, rfl, ?_, rfl, rfl⟩ <;> decide

private def row (id description : String) (input : ContributionReview) : PackageCase :=
  let amount := match input.adjustedPayment claim harmed asOf with
    | some value => "Ausgangsbetrag und belegte Zahlquote ergeben " ++ toString value ++ " Cent."
    | none => "Ein bestimmter Zahlbetrag kann aus diesen Belegen hergeleitet werden."
  let amountEvidence := match input.principal claim with
    | .disputed => .fact "Für denselben Drittschaden widersprechen sich die Betragsbelege" .disputed [contributionSource]
    | .unknown => .fact "Ausgangsbetrag für genau diesen Drittschaden ist offen" .unknown [contributionSource]
    | .found _ => .check "Zur Quote und zum zugeordneten Ausgangsbetrag liegt ein belastbares Ergebnis vor"
        (input.adjustedPayment claim harmed asOf).isSome
  ⟨"tort-third-contribution-" ++ id,description,[
    ⟨"section-254",[contributionSource],claim.key.component,
      "Ein ursächliches Mitverschulden der ursprünglich verletzten Person ist bei genau diesem Drittschaden zu berücksichtigen.",
      input.applies claim harmed asOf,some input.lossOccurrence.atTime⟩,
    ⟨"adjusted-amount",[contributionSource],claim.key.component,amount,
      .all [input.applies claim harmed asOf,amountEvidence],some input.lossOccurrence.atTime⟩
  ],some asOf,[],[]⟩

def package : Package := ⟨"tort-third-party-contribution","Mitverschulden der erstverletzten Person nach § 846 BGB",[
  row "half-share" "Für 30 Euro belegten Drittschaden ist wegen ursächlichen Mitverschuldens der erstverletzten Person eine Zahlquote von 50 Prozent festgestellt."
    review,
  row "before-death" "Der behauptete durch den Tod verursachte Drittschaden ist in der Akte auf einen Zeitpunkt vor dem Tod datiert."
    tooEarly,
  row "inconsistent-amount" "Die Quote ist belegt. Für denselben Drittschaden stehen 30 und 100 Euro als Ausgangsbeträge in der Akte."
    inconsistentAmount,
  row "own-fault-of-the-third-party" "Der Verschuldensbeleg betrifft den Drittberechtigten selbst."
    {review with assessment.victimRole := bereave.key.claimant},
  row "no-causal-contribution" "Ein Verhalten der erstverletzten Person hat nachweislich nicht an der Entstehung dieses Drittschadens mitgewirkt."
    {review with assessment.contributedToOriginOfDamage := .no}
]⟩

end GermanLegalLean.BGB.TortThirdPartyContributionCases
