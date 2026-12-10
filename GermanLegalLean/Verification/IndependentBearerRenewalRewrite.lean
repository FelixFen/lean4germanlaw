import GermanLegalLean.Statutes.BGB.BearerRenewalAndRewrite

namespace GermanLegalLean.Verification.IndependentBearerRenewalRewrite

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

open BearerRenewalAndRewrite

private def seriesKey : SeriesKey := ⟨key,"Erneuerungsschein G47","Neue Zinskupons Serie L16"⟩
private def series : RenewalSeries := ⟨seriesKey,.interestCoupon,.yes,.yes⟩
private def objection : BearerRenewalAndRewrite.Objection := ⟨seriesKey,holdings 130,⟨"Wirksamer Widerspruch W31",130,.yes⟩,key.issuer,.yes,.yes⟩
private def replacementRequest : IssueReview := ⟨seriesKey,"Renate Waldorf",⟨"Geplante Ausgabe O42",140,.yes⟩,.renewalCertificateHolder .yes,.planned,.unknown⟩
private def laterProduction : Production :=
  ⟨seriesKey,{holdings 142 with holder := "Nele Stiegler"},⟨"Original zur Auskehr nachgewiesen",142,.yes⟩,key.issuer,.yes,.unknown,.unknown⟩
private def earlierProduction : Production :=
  {laterProduction with
    presented := ⟨"Vorläufige Vorlage und Original wieder mitgenommen",122,.yes⟩
    presenter.assessedAt := 122}
private def target : RewriteTarget :=
  ⟨key,"Umschreibungszweck D8","Hanna Schultz",.yes⟩
private def actualRewrite : RewriteAct :=
  ⟨key,target.changeId,target.desiredName,⟨"Tatsächlich ausgeführte Umschreibung U91",145,.yes⟩,.issuer key.issuer,.unknown⟩

private def blocked (r : IssueReview) (s : RenewalSeries := series) : Guard := r.prohibited s paper issued objection 150
private def owed (e : Production) : Guard := e.newCouponsOwed series paper issued objection 150

theorem exact_series_scope_and_genuine_recipient_role_are_needed_for_the_prohibition :
    (blocked replacementRequest).established ∧ (blocked replacementRequest {series with kind := .annuityCoupon}).established ∧
    (blocked replacementRequest {series with kind := .profitShareCoupon}).established false ∧
    openIssue (blocked {replacementRequest with key.couponBatch := "Fremde Serie"}) ∧
    (blocked {replacementRequest with capacity := .uponProductionOfBond}).established false ∧
    (blocked {replacementRequest with proposesOrIssues.atTime := 129}).established false ∧
    openIssue (blocked {replacementRequest with proposesOrIssues.atTime := 130}) ∧
    (blocked {replacementRequest with proposesOrIssues.atTime := 130,afterReceivedObjectionIfAtSameTime := .yes}).established := by decide

theorem production_by_the_bond_holder_is_distinct_from_the_renewal_certificate_role :
    (owed laterProduction).established ∧
    (owed {laterProduction with actualOriginalProducedForThisSeries := .no}).established false ∧
    openIssue (owed {laterProduction with toIssuer := "Unbeteiligte Zahlstelle"}) := by decide

theorem an_earlier_production_requires_independently_proved_continuation_and_same_tick_can_be_ordered :
    (owed laterProduction).established ∧
    earlierProduction.presented.atTime < objection.received.atTime ∧
    openIssue (owed earlierProduction) ∧
    (owed {earlierProduction with presentationAndHolderStatusContinuedWhenObjectionBecameEffective := .no}).established false ∧
    (owed {earlierProduction with presentationAndHolderStatusContinuedWhenObjectionBecameEffective := .yes}).established ∧
    openIssue (owed {laterProduction with presented.atTime := 130,presenter.assessedAt := 130}) ∧
    (owed {laterProduction with presented.atTime := 130,presenter.assessedAt := 130,afterObjectionIfAtSameTime := .yes}).established := by decide

theorem the_actual_issuer_or_a_duly_attributed_representative_has_the_specific_authority_without_a_statutory_duty :
    (actualRewrite.byIssuer target paper issued 150).established ∧
    ({actualRewrite with actor := .attributableAgent "Gültig bevollmächtigte Person" key.issuer .yes}.byIssuer target paper issued 150).established ∧
    ({actualRewrite with actor := .unaffiliated "Unbeteiligter Erwerber" .yes}.byIssuer target paper issued 150).established false ∧
    openIssue ({actualRewrite with toName := "Andere benannte Person"}.byIssuer target paper issued 150) ∧
    (target.noDutyUnder806 paper issued 150).established := by decide

theorem the_act_does_not_require_a_request_and_rewriting_before_binding_issue_is_excluded :
    (actualRewrite.byIssuer target paper issued 150).established ∧
    ({actualRewrite with made.atTime := 103}.byIssuer target paper issued 150).established false ∧
    openIssue ({actualRewrite with made.atTime := 105}.byIssuer target paper issued 150) ∧
    ({actualRewrite with made.atTime := 105,afterIssueIfAtSameTime := .yes}.byIssuer target paper issued 150).established := by decide

theorem a_prohibited_plan_and_a_proved_executed_infringement_are_different_findings :
    (blocked replacementRequest).established ∧
    (replacementRequest.actuallyViolated series paper issued objection 150).established false ∧
    ({replacementRequest with stage := .performed}.actuallyViolated series paper issued objection 150).established := by decide

#print axioms exact_series_scope_and_genuine_recipient_role_are_needed_for_the_prohibition
#print axioms production_by_the_bond_holder_is_distinct_from_the_renewal_certificate_role
#print axioms an_earlier_production_requires_independently_proved_continuation_and_same_tick_can_be_ordered
#print axioms the_actual_issuer_or_a_duly_attributed_representative_has_the_specific_authority_without_a_statutory_duty
#print axioms the_act_does_not_require_a_request_and_rewriting_before_binding_issue_is_excluded

#print axioms a_prohibited_plan_and_a_proved_executed_infringement_are_different_findings

end GermanLegalLean.Verification.IndependentBearerRenewalRewrite
