import GermanLegalLean.Statutes.BGB.BearerPaperCancellation

namespace GermanLegalLean.Verification.IndependentBearerPaperReplacement

open GermanLegalLean.BGB

open BearerDebtInstruments BearerDebtPerformance

set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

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

open BearerPaperReplacement BearerPaperCancellation

private def damage : Damage :=
  ⟨key,⟨"Feuchtigkeitsschaden am Original",106,.yes⟩,.damage,117,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def tender : ReplacementTender :=
  ⟨key,bearer,key.issuer,⟨"Rückgabebereitschaft der Originalurkunde U8",118,.yes⟩,.tender,.yes,.yes,.unknown⟩
private def replacementDemand : BearerPaperReplacement.Demand :=
  ⟨key,holdings 117,key.issuer,⟨"Verlangen nach einer Ersatzurkunde W81",117,.yes⟩,.yes,.yes,some tender⟩
private def estimate : ReplacementEstimate := ⟨key,replacementDemand.asserted.name,bearer,.yes,.found 2750⟩
private def misplaced : Loss :=
  ⟨key,holdings 120,⟨"Konkreter Verlust L89",125,.yes⟩,.missing,.yes,.yes,.unknown,.missingThrough 160 .yes⟩
private def terms : CancellationTerms := ⟨key,.bearerDebt .no .yes,.noDeviation .yes⟩
private def applied : Application :=
  ⟨key,"Aufgebot Q38",bearer,"Amtsgericht A",⟨"Antrag auf Aufgebot",146,.yes⟩,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def voided : Annulment :=
  ⟨key,applied.proceeding,applied.court,bearer,⟨"Wirksamer Ausschließungsbeschluss R8",154,.yes⟩,.yes,.yes,.unknown⟩
private def orderedAt (time : Tick) : PaymentBan :=
  ⟨key,applied.proceeding,applied.court,bearer,⟨"Gesonderter Sperrantrag R16",129,.yes⟩,
   ⟨"Untersagungsanordnung",time,.yes⟩,key.issuer,.yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def seekInfo : AssistanceRequest :=
  ⟨key,bearer,key.issuer,⟨"Verlangen zur Erlangung der Zahlungssperre",127,.yes⟩,.information,.paymentBan,.yes,.unknown⟩
private def newPaper : SubstitutionRequest :=
  ⟨key,bearer,key.issuer,voided.decision.name,⟨"Ausstellung eines Ersatzpapiers",158,.yes⟩,.yes,.unknown⟩

theorem the_replacement_right_needs_proven_deterioration_identifiable_paper_and_concurrent_surrender :
    (replacementDemand.entitled paper issued damage 160).established ∧
    (replacementDemand.dueAgainstSurrender paper issued damage 160).established ∧
    ({replacementDemand with surrender := some {tender with kind := .actual}}.dueAgainstSurrender paper issued damage 160).established ∧
    openIssue ({replacementDemand with surrender := none}.dueAgainstSurrender paper issued damage 160) ∧
    ({replacementDemand with surrender := some {tender with appliesAtAssessment := .no}}.dueAgainstSurrender paper issued damage 160).established false ∧
    ({replacementDemand with legallyActsInTheHoldersPositionForThisDocument := .no}.entitled paper issued damage 160).established false ∧
    (replacementDemand.entitled paper issued {damage with identificationMarksStillRecognizableWithCertainty := .no} 160).established false ∧
    openIssue (replacementDemand.entitled paper issued {damage with materialContentStillRecognizableWithCertainty := .unknown} 160) := by decide

theorem signed_before_damage_is_decisive_even_for_later_entry_into_circulation_and_costs_are_separate :
    (replacementDemand.entitled paper issued {damage with changed.atTime := 99} 160).established ∧
    (replacementDemand.entitled paper issued {damage with changed.atTime := 91} 160).established false ∧
    (replacementDemand.entitled paper issued {damage with kind := .disfigurement} 160).established ∧
    openIssue (replacementDemand.entitled paper issued {damage with assessedAt := 118} 160) ∧
    ({replacementDemand with surrender := none}.costBurden paper issued damage 160).established ∧
    (estimate.advance replacementDemand paper issued damage 160).2 = some 2750 ∧
    openIssue ({estimate with amount := .unknown}.advance replacementDemand paper issued damage 160).1 ∧
    ({estimate with demand := "Ersatzanforderung einer anderen Person"}.advance replacementDemand paper issued damage 160).2 = none := by decide

theorem the_procedure_requires_the_right_paper_type_and_no_effective_departing_term :
    (maySeekAnnulment paper issued misplaced terms 160).established ∧
    (maySeekAnnulment paper issued {misplaced with kind := .destroyed} terms 160).established ∧
    (maySeekAnnulment paper issued misplaced {terms with kind := .bearerDebt .yes .no} 160).established ∧
    (maySeekAnnulment paper issued misplaced {terms with kind := .bearerDebt .yes .yes} 160).established false ∧
    (maySeekAnnulment paper issued misplaced {terms with kind := .interestCoupon} 160).established false ∧
    (maySeekAnnulment paper issued misplaced {terms with kind := .annuityCoupon} 160).established false ∧
    (maySeekAnnulment paper issued misplaced {terms with kind := .profitShareCoupon} 160).established false ∧
    (maySeekAnnulment paper issued misplaced {terms with terms := .excludesProcedure "Keine Kraftloserklärung" .yes} 160).established false ∧
    openIssue (maySeekAnnulment paper issued misplaced {terms with terms := .unknown} 160) ∧
    openIssue (maySeekAnnulment paper issued misplaced {terms with key.document := "Anderes Papier"} 160) := by decide

theorem the_enacted_order_and_an_application_are_distinct_procedural_events :
    (applied.regular paper issued misplaced terms 160).established ∧
    openIssue ({applied with lossAndEntitlementCrediblyShown := .unknown}.regular paper issued misplaced terms 160) ∧
    ({applied with oathOffered := .no}.regular paper issued misplaced terms 160).established false ∧
    (voided.effective applied paper 160 cancellationSource).established ∧
    (voided.effective applied paper 150 cancellationSource).established false ∧
    openIssue ({voided with proceeding := "Fremde Akte"}.effective applied paper 160 cancellationSource) ∧
    (newPaper.replacement paper applied voided 160).established ∧
    (newPaper.costs paper applied voided 160).established ∧
    (voided.retainsClaimForSuccessfulApplicant applied paper 160).established ∧
    openIssue ({newPaper with requester := "Fremde Antragstellerin"}.replacement paper applied voided 160) := by decide

private def foundAgain : Loss :=
  {misplaced with laterLocation := .recovered key ⟨"Rückgabe desselben Originals",151,.yes⟩ .yes .yes}

theorem recovery_ends_the_current_eligibility_without_displacing_the_historic_application :
    (applied.regular paper issued foundAgain terms 160).established ∧
    (maySeekAnnulment paper issued foundAgain terms 146).established ∧
    (maySeekAnnulment paper issued foundAgain terms 160).established false ∧
    openIssue (maySeekAnnulment paper issued {foundAgain with laterLocation := .unknown} terms 160) ∧
    openIssue (maySeekAnnulment paper issued {foundAgain with laterLocation := .missingThrough 150 .yes} terms 160) ∧
    let impossible := maySeekAnnulment paper issued {foundAgain with kind := .destroyed} terms 160
    openIssue impossible ∧ impossible.gaps.any (fun premise : Premise => premise.evidence == Evidence.disputed) :=
  by decide

theorem a_legally_admitted_early_payment_ban_needs_its_separate_attested_application_and_order :
    let early := {orderedAt 134 with timing := .priorToProceeding .yes .unknown}
    (early.applies applied paper 160).established ∧
    (early.applies applied paper 136).established ∧
    (early.applies applied paper 133).established false ∧
    ({early with issued.established := .no}.applies applied paper 160).established false ∧
    ((orderedAt 151).applies applied paper 160).established ∧
    ((orderedAt 134).applies applied paper 160).established false ∧
    ({orderedAt 151 with requested.atTime := 153}.applies applied paper 160).established false ∧
    openIssue ({orderedAt 151 with obtainedBy := "Unbeteiligter"}.applies applied paper 160) :=
  by decide

theorem information_and_certificate_are_separate_and_only_certificate_costs_are_advanced_here :
    (seekInfo.owed paper issued misplaced 160).established ∧
    (seekInfo.certificateCosts paper issued misplaced 160).established false ∧
    ({seekInfo with kind := .certificate,purpose := .publicNotice}.owed paper issued misplaced 160).established ∧
    ({seekInfo with kind := .certificate}.certificateCosts paper issued misplaced 160).established ∧
    ({seekInfo with necessaryForTheNamedLegalPurpose := .no}.owed paper issued misplaced 160).established false ∧
    openIssue ({seekInfo with byFormerHolder := "Fremder Anfrager"}.owed paper issued misplaced 160) := by decide

#print axioms the_replacement_right_needs_proven_deterioration_identifiable_paper_and_concurrent_surrender
#print axioms signed_before_damage_is_decisive_even_for_later_entry_into_circulation_and_costs_are_separate
#print axioms the_procedure_requires_the_right_paper_type_and_no_effective_departing_term
#print axioms the_enacted_order_and_an_application_are_distinct_procedural_events
#print axioms recovery_ends_the_current_eligibility_without_displacing_the_historic_application
#print axioms a_legally_admitted_early_payment_ban_needs_its_separate_attested_application_and_order
#print axioms information_and_certificate_are_separate_and_only_certificate_costs_are_advanced_here

end GermanLegalLean.Verification.IndependentBearerPaperReplacement
