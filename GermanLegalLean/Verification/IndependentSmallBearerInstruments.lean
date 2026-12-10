import GermanLegalLean.Statutes.BGB.SmallBearerInstruments

namespace GermanLegalLean.Verification.IndependentSmallBearerInstruments

open GermanLegalLean.BGB

open BearerDebtInstruments BearerDebtPerformance

set_option maxRecDepth 70000
set_option maxHeartbeats 100000000

private def key : BearerDebtInstruments.Key := ⟨"Inhaberpapier LH29","Wiebke Hoffrichter","Auszahlung aus LH29"⟩
private def bearer := "Bastian Leonhardt"
private def paper : Instrument :=
  ⟨key,⟨"Ausfertigung A9",92,.yes⟩,.mechanicalName .yes,.ordinary .yes,.money "EUR",.found 111,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,⟨"In den Umlauf gelangt H2",105,.yes⟩,.withWill .yes,.yes,.unknown⟩
private def voluntaryClassificationPending : Circulation := {issued with route := .unknown}
private def stolen : Circulation := {
  issued with
  route := .withoutWill .theft ⟨"Entziehung F19",99,.yes⟩ .yes .unknown
}
private def death : IssuerEvent :=
  ⟨key,key.issuer,.death,⟨"Tod nach Unterzeichnung",101,.yes⟩,.yes,.unknown,.unknown⟩
private def holdings (asOf : Tick) : Holding := ⟨key,bearer,asOf,.yes,.yes⟩
private def unauthorized (asOf : Tick) : Holding := {holdings asOf with authorizedToDispose := .no}
private def preparedPayment : Redemption :=
  ⟨key,key.issuer,unauthorized 118,⟨"Kontozahlung 771",118,.yes⟩,.money "EUR",.found 42000,.found 75000,.yes,.yes,.unknown⟩
private def handoff : Redelivery :=
  ⟨key,holdings 116,key.issuer,⟨"Angebot U63",116,.yes⟩,.tender,.yes,.yes,.yes,.unknown⟩
private def exactPhysical : Redelivery := {
  handoff with
  kind := .actual
  act := ⟨"Original tatsächlich überreicht",118,.yes⟩
  deliveredFrom := unauthorized 118
}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

open SmallBearerInstruments PaperLegitimation

private def tokenKey : Key := ⟨"Fährmarke A112",key.issuer,"Zusätzliche Pfandsumme dieser Fährmarke"⟩
private def token : Artifact := ⟨tokenKey,.token,⟨"Konkrete Marke vorbereitet",92,.yes⟩,.money "EUR",.found 111,.yes,.yes,.yes,.yes,.yes⟩
private def lawfulToken : Circulation := {issued with key := tokenKey}
private def stolenToken : Circulation := {stolen with key := tokenKey}
private def uncertainToken : Circulation := {voluntaryClassificationPending with key := tokenKey}
private def issuerDied : IssuerEvent := {death with key := tokenKey}
private def tokenHolder (t : Tick) : Holding := {holdings t with key := tokenKey}
private def tokenWithoutAuthority (t : Tick) : Holding := {tokenHolder t with authorizedToDispose := .no}
private def payment : Redemption := {preparedPayment with key := tokenKey,payee := tokenWithoutAuthority 118}
private def presentation : Redelivery := {handoff with key := tokenKey,deliveredFrom := tokenHolder 116}
private def delivery : Redelivery := {exactPhysical with key := tokenKey,deliveredFrom := tokenWithoutAuthority 118}

private def tokenClaim (r : Artifact) (c : Circulation := lawfulToken) : Guard := r.holderMayClaim c (tokenHolder 132) 132

theorem the_card_or_token_needs_no_signature_but_requires_an_actual_bearer_promise_with_no_named_creditor :
    (tokenClaim token).established ∧ (tokenClaim {token with kind := .card}).established ∧
    (tokenClaim {token with kind := .comparable .yes}).established ∧
    (tokenClaim {token with kind := .other}).established false ∧
    (tokenClaim {token with creditorNotNamedInArtifact := .no}).established false ∧
    openIssue (tokenClaim {token with circumstancesConveyPromiseToBearer := .unknown}) ∧
    (token.holderMayClaim lawfulToken (tokenWithoutAuthority 132) 132).established false := by decide

theorem the_corresponding_involuntary_path_can_create_a_binding_promise_and_later_death_is_separate :
    (token.involuntary stolenToken 132).established ∧ (tokenClaim token stolenToken).established ∧
    (token.stillValidAfterChange stolenToken issuerDied 132).established ∧
    openIssue (tokenClaim token uncertainToken) ∧
    (token.involuntary lawfulToken 132).established false ∧
    (token.stillValidAfterChange stolenToken {issuerDied with act.atTime := 107} 132).established false := by decide

theorem actual_payment_to_an_unauthorized_holder_is_distinct_from_the_right_to_demand_the_performance :
    (token.discharge lawfulToken payment 132).2 = some 42000 ∧
    (token.discharge lawfulToken {payment with outstandingBeforeThisPayment := .found 500} 132).2 = some 500 ∧
    (token.holderMayClaim lawfulToken (tokenWithoutAuthority 132) 132).established false ∧
    (token.discharge lawfulToken {payment with amount := .unknown} 132).2.isNone ∧
    ((token.paymentFrame lawfulToken 132 SmallBearerInstruments.dischargeSource).paymentOccurred {payment with amount := .unknown} 132 SmallBearerInstruments.dischargeSource).established := by decide

theorem a_specific_defect_of_issuance_may_be_raised_even_if_the_claims_operational_path_is_open :
    openIssue (tokenClaim token uncertainToken) ∧
    (token.defence uncertainToken (.issueValidity token.prepared.name .yes) (tokenHolder 132) 132).established ∧
    (token.defence stolenToken (.onlyAbsentVoluntaryRelease .yes) (tokenHolder 132) 132).established false ∧
    (token.defence lawfulToken (.instrumentTerms tokenKey .yes) (tokenHolder 132) 132).established ∧
    (token.defence lawfulToken (.immediateAgainstHolder tokenKey tokenKey.issuer bearer "Einrede aus tatsächlicher Abrede" .yes)
      (tokenHolder 132) 132).established ∧
    (token.defence lawfulToken (.outsideTheseBases .yes) (tokenHolder 132) 132).established false := by decide

theorem ownership_requires_actual_delivery_while_concurrent_tender_and_right_to_dispose_go_to_different_issues :
    (token.againstSurrender lawfulToken presentation 132).established ∧
    (token.acquiresDocument lawfulToken presentation 132).established false ∧
    (token.againstSurrender lawfulToken delivery 132).established false ∧
    (token.acquiresDocument lawfulToken delivery 132).established ∧
    openIssue (token.againstSurrender lawfulToken {presentation with receiver := "Fremder Hausmeister"} 132) := by decide

theorem a_proved_positive_payment_can_discharge_in_principle_even_when_the_exact_amount_is_open :
    (token.dischargeBasis lawfulToken {payment with amount := .unknown} 132).established ∧
    (token.discharge lawfulToken {payment with amount := .unknown} 132).2.isNone ∧
    (token.dischargeBasis lawfulToken {payment with amount := .unknown,performed.established := .no} 132).established false ∧
    (token.dischargeBasis lawfulToken {payment with outstandingBeforeThisPayment := .found 0} 132).established false ∧
    (token.dischargeBasis lawfulToken {payment with amount := .found 0} 132).gaps.any (·.evidence == .disputed) := by decide

#print axioms the_card_or_token_needs_no_signature_but_requires_an_actual_bearer_promise_with_no_named_creditor
#print axioms the_corresponding_involuntary_path_can_create_a_binding_promise_and_later_death_is_separate
#print axioms actual_payment_to_an_unauthorized_holder_is_distinct_from_the_right_to_demand_the_performance
#print axioms a_specific_defect_of_issuance_may_be_raised_even_if_the_claims_operational_path_is_open
#print axioms ownership_requires_actual_delivery_while_concurrent_tender_and_right_to_dispose_go_to_different_issues

#print axioms a_proved_positive_payment_can_discharge_in_principle_even_when_the_exact_amount_is_open

end GermanLegalLean.Verification.IndependentSmallBearerInstruments
