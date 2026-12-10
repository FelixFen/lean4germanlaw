import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstruments

/-!
Unabhängige Gegenproben zu § 675i BGB. Bezeichnete Instrumente, gesetzliche
Betragsgrenzen, Zeitpunkte von Rahmen und Einzelabrede und Sperrmöglichkeiten
werden für die einzelnen Abweichungsmöglichkeiten geprüft.
-/

namespace GermanLegalLean.Verification.IndependentSmallValueInstrument

open GermanLegalLean GermanLegalLean.BGB
open SmallValuePaymentInstruments
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceScope (Reference Contract PaymentTerms ElectronicValue)
open PaymentServiceAgreements (Account DatedEvent)
open PaymentFrameworkChange (Offer LeadTime)
open PaymentInformationRoles (Presentation)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 13000
set_option maxHeartbeats 65000000

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month day,0⟩
private def october (day : Std.Time.Day.Ordinal) := date 10 day
private def tick (t : Moment) := t.tick?.getD 0
private def foundEvent (key : String) (time : Moment) : Occurrence := ⟨key,tick time,.yes⟩
private def dated (key : String) (time : Moment) : DatedEvent := ⟨foundEvent key time,.found time⟩
private def ref : Reference := ⟨"Zahlungsdiensterahmen für Kleingeldausgaben 7","Nutzer A","Zahlerbank B","Kleingeldzahlungen für Nutzer A"⟩
private def terms : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def contract : Contract := ⟨ref,foundEvent "Rahmen für Dienst 7 geschlossen" (october 2),tick (october 30),.yes,.yes,.yes,.paymentService terms⟩
private def context : PaymentServiceAgreements.Context := ⟨contract,.both,.framework ⟨.yes,.found none,.independent⟩,
  october 30,.directlyAssigned .yes,.yes,.yes⟩
private def target : InstrumentReference := ⟨ref,"Zahlungsinstrument X für die konkrete Auftragsweise"⟩
private def card : Instrument := ⟨target,.paymentProcedure .yes,foundEvent "Verwendung dieses Instruments vereinbart" (october 3),.yes,.yes⟩
private def perPayment : Limits := ⟨.found (some 3000),.found none,.found none,.yes,.no,.unknown⟩
private def spending : Limits := ⟨.found none,.found (some 15000),.found none,.no,.no,.unknown⟩
private def storing : Limits := ⟨.found none,.found none,.found (some 15000),.no,.yes,.unknown⟩
private def heldInland := {storing with highestStoredAmountCents := .found (some 20000),availableOnlyForDomesticPayments := .yes}
private def small : SmallInstrument := ⟨card,perPayment,.yes⟩
private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false
private def aboveSinglePayment : Limits := {
  perPayment with
  amountPerSinglePaymentCents := .found (some 3001)
  availableOnlyForDomesticPayments := .yes }
private def aboveSpendingLimit := {spending with spendingLimitCents := .found (some 15001)}
private def aboveForeignSpending := {aboveSpendingLimit with availableOnlyForDomesticPayments := .no}

theorem exact_independent_caps_and_domestic_only_use_have_separate_conditions :
    (small.contractCanProvide context).established ∧
    ({small with limits := aboveSinglePayment}.qualifies context).established false ∧
    ({small with limits := spending}.qualifies context).established ∧
    ({small with limits := aboveForeignSpending}.qualifies context).established false ∧
    unknownBoth ({small with limits := aboveSpendingLimit}.qualifies context) ∧
    ({small with limits := heldInland}.qualifies context).established ∧
    ({small with limits := {heldInland with highestStoredAmountCents := .found (some 20001)}}.qualifies context).established false ∧
    ({small with limits := {storing with maximumStoredAtAllTimes := .no}}.qualifies context).established false ∧
    ({small with instrument.useAgreedBetweenThisProviderAndUser := .no}.qualifies context).established false := by decide +kernel

private def technical : TechnicalAbility := ⟨target,.yes,.no,.yes,.no⟩
private def identifiableAndBlockable := {technical with furtherUsePreventable := .yes}
private def cannotAssign := {identifiableAndBlockable with useAttributableToAnyPaymentUser := .no}
private def disclosing (p : Position) (basis : SmallValuePaymentInstruments.Basis) : Deviation :=
  ⟨target,"Vorgang 963",p,foundEvent "Schutzposition zifferngenau vertraglich geändert" (october 5),
    foundEvent "Betroffene Handlung im Zahlungsvorgang" (october 10),.yes,.unknown,basis,.unknown,.unknown⟩
private def loss := disclosing .providerReportingMeans (.loss technical)
private def viaAttribution := disclosing .payerProtectionAfterReport (.noAttribution cannotAssign)
private def wrongConditions := disclosing .payerProtectionAfterReport (.loss cannotAssign)

theorem each_exception_requires_the_right_agreement_and_only_affects_its_own_list :
    (loss.permitted small context .providerReportingMeans).established ∧
    ({loss with legallyAgreedBeforeTheSpecificOccasion := .no}.permitted small context .providerReportingMeans).established false ∧
    unknownBoth ({loss with legallyAgreedBeforeTheSpecificOccasion := .unknown}.permitted small context .providerReportingMeans) ∧
    (loss.permitted small context .other).established false ∧
    ((disclosing .other (.loss technical)).permitted small context .other).established false ∧
    ((disclosing .payerStrongAuthentication (.noAttribution cannotAssign)).permitted small context .payerStrongAuthentication).established false ∧
    (wrongConditions.permitted small context .payerProtectionAfterReport).established false ∧
    (viaAttribution.permitted small context .payerProtectionAfterReport).established := by decide +kernel

private def onlyLossPositions : List Position :=
  [.userLossNotice,.providerReportingMeans,.providerPreventFurtherUse,.providerEvidenceOfReport,
    .payerProtectionAfterReport]
private def onlyAttributionPositions : List Position :=
  [.bankUnauthorizedExpenses,.bankRefundUnauthorized,.payerOrdinaryLiability,.payerOrdinaryExceptions,
    .payerHeightenedLiability,.payerProtectionAfterReport,.burdenOfAuthorization,.proofOfExecution]
private def elsewhereForBoth : List Position :=
  [.frameworkOfferForm,.refusalNotice,.revocation,.executionPeriods,.payerStrongAuthentication,.strongAuthenticationRecourse,.other]

theorem each_exact_enumerated_loss_or_attribution_position_is_individually_admitted :
    onlyLossPositions.all (fun p => ((disclosing p (.loss technical)).permitted small context p).established) ∧
    onlyAttributionPositions.all (fun p => ((disclosing p (.noAttribution cannotAssign)).permitted small context p).established) ∧
    elsewhereForBoth.all (fun p =>
      ((disclosing p (.loss technical)).permitted small context p).established false &&
      ((disclosing p (.noAttribution cannotAssign)).permitted small context p).established false) := by decide +kernel

private def laterInstrument := {small with instrument.agreement.atTime := tick (october 12)}
private def laterFramework : PaymentServiceAgreements.Context := {context with contract.concluded.atTime := tick (october 12)}

private def instrumentAtOccasion := {small with instrument.agreement.atTime := loss.affected.atTime}
private def frameworkAtOccasion : PaymentServiceAgreements.Context := {
  context with contract.concluded.atTime := loss.affected.atTime}

theorem waiver_is_effective_only_once_the_framework_and_instrument_agreement_apply_to_the_occasion :
    (loss.permitted small context .providerReportingMeans).established ∧
    (loss.permitted laterInstrument context .providerReportingMeans).established false ∧
    (loss.permitted small laterFramework .providerReportingMeans).established false ∧
    unknownBoth (loss.permitted instrumentAtOccasion context .providerReportingMeans) ∧
    ({loss with instrumentAgreementAppliesAtSharedMark := .yes}.permitted instrumentAtOccasion context .providerReportingMeans).established ∧
    unknownBoth (loss.permitted small frameworkAtOccasion .providerReportingMeans) ∧
    ({loss with frameworkAppliesAtSharedMark := .yes}.permitted small frameworkAtOccasion .providerReportingMeans).established := by decide +kernel

theorem a_proven_attribution_exception_uses_the_source_of_its_own_permission :
    (viaAttribution.permitted small context .payerProtectionAfterReport).established ∧
    ((viaAttribution.permitted small context .payerProtectionAfterReport).witnesses.any (·.sources.contains attributionSource)) ∧
    !((viaAttribution.permitted small context .payerProtectionAfterReport).witnesses.any (·.sources.contains lossSource)) :=
  by decide +kernel

private def proposed : Offer := ⟨ref,"Entgeltliche Änderung für Vertrag 7",ref.serviceProvider,ref.user,
  dated "Auskunft über konkrete Änderung" (october 10),.found (date 12 11),.unknown,.ordinary .yes,.yes,.unknown⟩
private def timeWindow : LeadTime := ⟨ref,proposed.id,proposed.effectiveAt,.found (october 10),.yes⟩
private def waiverOfForm := {
  disclosing .frameworkOfferForm .amendment with caseId := proposed.id, affected := proposed.communicated.event }
private def afterWindow := {proposed with communicated := dated proposed.communicated.event.name (october 11)}
private def directed := foundEvent "Tatsächlich derselbe Zahlungsauftrag übermittelt" (october 8)
private def attempted := foundEvent "Widerruf des exakt bezeichneten Auftrags" (october 10)
private def revoked : RevocationAttempt := ⟨target,"Vorgang 963",attempted,ref.user,.found (some directed),.found none,.yes,.unknown,.unknown⟩
private def issuedAtSameMark := {revoked with transmission := .found (some {directed with atTime := attempted.atTime})}
private def revoke (r : RevocationAttempt) := {disclosing .revocation (.revocation r) with affected := r.attempted}

theorem a_form_departure_keeps_the_cutoff_and_a_revocation_departure_uses_the_payers_time :
    (waiverOfForm.offerWithAlternativeForm proposed small context timeWindow).established ∧
    ({waiverOfForm with affected := afterWindow.communicated.event}.offerWithAlternativeForm afterWindow small context timeWindow).established false ∧
    ((revoke revoked).permitted small context .revocation).established ∧
    unknownBoth ((revoke issuedAtSameMark).permitted small context .revocation) ∧
    ((revoke {issuedAtSameMark with transmissionAtSharedMarkBefore := .yes}).permitted small context .revocation).established ∧
    ((revoke revoked).permitted small {context with role := .payee} .revocation).established false := by decide +kernel

private def electronic : ElectronicValue := ⟨{ref with serviceProvider := "Dritter Emittent Q",component := "Elektronischer Geldwert des Nutzers bei Q"},
  "Elektronisches Guthaben G",.electronic,.yes,.yes,.yes,.no,.no,.yes⟩
private def account : Account := ⟨ref,"Konto des Zahlers A bei B",[ref.user],.yes⟩
private def moneyOnAccount : ElectronicAssessment := ⟨ref,electronic,.paymentAccount account .yes .no,.yes,.yes⟩
private def onWallet (amount : Nat) : ElectronicAssessment := {moneyOnAccount with storage := .onSmallInstrument small (.found amount) .yes .no}
private def confirmedEarlierPayment := (onWallet 20000).excludesLiabilityRules context .payerStrongAuthentication

theorem the_limited_wallet_value_does_not_extend_to_accounts_or_to_other_statutory_rules :
    (moneyOnAccount.excludesLiabilityRules context .bankRefundUnauthorized).established ∧
    (moneyOnAccount.excludesLiabilityRules context .burdenOfAuthorization).established false ∧
    (moneyOnAccount.excludesLiabilityRules context .providerPreventFurtherUse).established false ∧
    confirmedEarlierPayment.established ∧
    ((onWallet 20001).excludesLiabilityRules context .payerStrongAuthentication).established false ∧
    ({moneyOnAccount with storage := .paymentAccount account .yes .yes}.excludesLiabilityRules context .bankRefundUnauthorized).established false ∧
    unknownBoth ({moneyOnAccount with payerProviderControlsThisExactStorage := .unknown}.excludesLiabilityRules context .bankRefundUnauthorized) := by decide +kernel

private def smallerWallet := {small with limits := storing}
private def valueBeyondDocumentedCapacity := {moneyOnAccount with storage := .onSmallInstrument smallerWallet (.found 20000) .yes .no}

theorem the_positive_stated_wallet_value_cannot_cross_its_own_confirmed_binding_storage_limit :
    (smallerWallet.qualifies context).established ∧
    unknownBoth (valueBeyondDocumentedCapacity.excludesLiabilityRules context .bankRefundUnauthorized) ∧
    (valueBeyondDocumentedCapacity.excludesLiabilityRules context .bankRefundUnauthorized).gaps.any (·.evidence == .disputed) := by decide +kernel

#print axioms exact_independent_caps_and_domestic_only_use_have_separate_conditions
#print axioms each_exception_requires_the_right_agreement_and_only_affects_its_own_list
#print axioms each_exact_enumerated_loss_or_attribution_position_is_individually_admitted
#print axioms waiver_is_effective_only_once_the_framework_and_instrument_agreement_apply_to_the_occasion
#print axioms a_proven_attribution_exception_uses_the_source_of_its_own_permission
#print axioms a_form_departure_keeps_the_cutoff_and_a_revocation_departure_uses_the_payers_time
#print axioms the_limited_wallet_value_does_not_extend_to_accounts_or_to_other_statutory_rules
#print axioms the_positive_stated_wallet_value_cannot_cross_its_own_confirmed_binding_storage_limit

end GermanLegalLean.Verification.IndependentSmallValueInstrument
