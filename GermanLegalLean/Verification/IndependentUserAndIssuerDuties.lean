import GermanLegalLean.Statutes.BGB.PaymentCardAvailabilityInformation

/-!
Unabhängige Gegenproben zu §§ 675l und 675m BGB. Die Fälle binden Anzeige,
Ersatz und Nachweis getrennt an dasselbe Instrument und prüfen die Auskunft
über ein konkretes Ersuchen des kartenausgebenden Dienstleisters.
-/

namespace GermanLegalLean.Verification.IndependentUserAndIssuerDuties

open GermanLegalLean GermanLegalLean.BGB
open PaymentUserInstrumentDuties PaymentInstrumentIssuerDuties PaymentCardAvailabilityInformation
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaymentServiceAgreements (Fee DatedEvent Account)
open SmallValuePaymentInstruments (Deviation SmallInstrument TechnicalAbility)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 15000
set_option maxHeartbeats 65000000

private def on (y : Int) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d,0⟩
private def clock (moment : Moment) := moment.tick?.getD 0
private def summer (d : Std.Time.Day.Ordinal) := on 2026 6 d
private def event (id : String) (atTime : Moment) : Occurrence := ⟨id,clock atTime,.yes⟩
private def observedOn (id : String) (atTime : Moment) : DatedEvent := ⟨event id atTime,.found atTime⟩
private def endOfReview := on 2027 12 7
private def ref : Reference := ⟨"Zahlungsdiensterahmen X19","Zahlungsnutzerin U6","Instrumentausgeber Z21","Karte für Käufe von U6"⟩
private def terms : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def contract : Contract := ⟨ref,event "Zahlungsdiensterahmen X19 abgeschlossen" (on 2026 5 25),clock endOfReview,.yes,.yes,.yes,.paymentService terms⟩
private def context : PaymentServiceAgreements.Context := ⟨contract,.payer,.framework ⟨.yes,.found none,.independent⟩,
  endOfReview,.directlyAssigned .yes,.yes,.yes⟩
private def tool : InstrumentReference := ⟨ref,"Instrument I6"⟩
private def card : Instrument := ⟨tool,.personalizedInstrument .yes,event "Instrument I6 wird vereinbart" (on 2026 5 26),.yes,.yes⟩
private def issuance : Issuance := ⟨tool,ref.serviceProvider,event "Instrument I6 wird ausgegeben" (on 2026 5 27),.yes,.unknown⟩
private def receipt : Receipt := ⟨tool,ref.user,event "Ausgabekarte I6 wird empfangen" (on 2026 5 29),.yes,.unknown,.unknown⟩
private def safeguard : Precautions := ⟨tool,receipt.receipt.name,event "Merkmale bei Erhalt tatsächlich geschützt" (on 2026 5 29),.yes,.yes,.yes⟩
private def issuerProtection : SecurityAccess := ⟨tool,"Persönliche Identifizierungsmerkmale von I6",.yes,.no⟩
private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false

theorem receipt_and_user_safeguards_are_independent_from_the_issuers_security_obligation :
    (receipt.protectObligation card context).established ∧
    ({receipt with receivedBy := "Nachbar D"}.protectObligation card context).established false ∧
    (safeguard.satisfied receipt card context).established ∧
    unknownBoth ({safeguard with afterReceiptAtSharedMark := .unknown}.satisfied receipt card context) ∧
    (issuerProtection.duty issuance card context).established ∧
    (issuerProtection.satisfied issuance card context).established false := by decide +kernel

private def learned := event "U6 erlangte Kenntnis vom Diebstahl" (summer 2)
private def losing : Incident := {
  instrument := tool
  id := "I6-Diebstahl"
  category := .stolen
  event := .found (event "I6 wurde gestohlen" (summer 1))
  knowledge := .found (some learned)
  exactlyThisIncidentAndUserKnowledge := .yes }
private def message : LossNotice := {
  instrument := tool
  incident := losing.id
  sender := ref.user
  deliveredTo := ref.serviceProvider
  reached := event "I6-Diebstahl rechtlich angezeigt" (summer 3)
  selectedRecipient := .provider
  legallyAttributedNoticeOfThisIncident := .yes
  lawfullyPromptAfterKnowledge := .yes }
private def designated : LossNotice := {
  message with
  deliveredTo := "Gesondert benannte Meldestelle"
  selectedRecipient := .designated (event "Benannte Stelle für Instrument I6" (summer 1)) .yes .unknown }
private def userLaw : NoticeDuty := .reviewedNoEffectiveDerogation .yes
private def issuerLaw : RuleReview := .reviewedNoEffectiveDeparture .yes
private def futureFramework : PaymentServiceAgreements.Context := {context with contract.concluded.atTime := clock (summer 7)}

theorem the_users_notice_needs_knowledge_but_the_issuers_actual_notice_protection_does_not :
    (message.punctuallyReported losing card context userLaw).established ∧
    (designated.punctuallyReported losing card context userLaw).established ∧
    ({designated with selectedRecipient := .provider}.punctuallyReported losing card context userLaw).established false ∧
    unknownBoth (losing.noticeOwed card context .unknown) ∧
    (message.received {losing with knowledge := .unknown} card context).established ∧
    unknownBoth (message.punctuallyReported {losing with knowledge := .unknown} card context userLaw) := by decide +kernel

private def frameworkOnIncident : PaymentServiceAgreements.Context := {
  context with contract.concluded.atTime := clock (summer 1)}
private def frameworkOnNotice : PaymentServiceAgreements.Context := {
  context with contract.concluded.atTime := clock (summer 3)}

theorem notice_duty_and_timely_notice_depend_on_the_existing_framework_at_the_relevant_times :
    (losing.noticeOwed card futureFramework userLaw).established false ∧
    (message.punctuallyReported losing card futureFramework userLaw).established false ∧
    (message.received losing card futureFramework).established false ∧
    unknownBoth (losing.noticeOwed card frameworkOnIncident userLaw) ∧
    ({losing with relationshipEffectiveAtIncidentAtSharedMark := .yes}.noticeOwed card frameworkOnIncident userLaw).established ∧
    unknownBoth (message.received losing card frameworkOnNotice) ∧
    ({message with relationshipAlreadyInForceAtSharedMark := .yes}.received losing card frameworkOnNotice).established ∧
    (message.punctuallyReported losing card context userLaw).established := by decide +kernel

private def replaced : Replacement := ⟨tool,{tool with tool := "Ersatzkarte I7"},losing.id,
  event "I6 wird wegen Diebstahls ersetzt" (summer 5),.yes,.unknown,.found 600⟩
private def charged : Fee := ⟨ref,losing.id,event "6 Euro Ersatzpreis für den konkreten Diebstahl vereinbart" (summer 4),
  .other,.found 600,.found 700,.yes,.yes,.yes⟩
private def inconsistentCosts : Fee := {charged with actualCostsCents := .found 500}

private def agreed : Condition := ⟨tool,"Klausel über Instrument I6","Nur der konkrete Austauschdienst",event "Nutzungsbedingung beschlossen" (on 2026 5 26),
  .yes,.yes,.yes,.yes⟩

theorem exact_direct_replacement_expenses_and_each_criterion_for_the_user_clause_are_checked :
    (replaced.feeOwed losing card context charged).2 = some 600 ∧
    (replaced.feeOwed losing card context {charged with amountCents := .found 601}).2 = none ∧
    (replaced.feeOwed {losing with category := .other} card context charged).2 = none ∧
    (replaced.feeOwed losing card context {charged with item := "Verlustmeldung berechnet"}).2 = none ∧
    (agreed.effectiveToThisExtent card context).established ∧
    ({agreed with notDisadvantaging := .no, proportionate := .unknown}.ineffectiveToThisExtent card context).established ∧
    unknownBoth ({agreed with proportionate := .unknown}.effectiveToThisExtent card context) := by decide +kernel

theorem inconsistent_total_and_direct_costs_do_not_sustain_the_fee_and_a_known_cap_is_decisive :
    (replaced.feeOwed losing card context inconsistentCosts).2 = none ∧
    (replaced.feeOwed losing card context inconsistentCosts).1.gaps.any (·.evidence == .disputed) ∧
    ({charged with actualCostsCents := .unknown,amountCents := .found 601}
      |> replaced.feeOwed losing card context).1.established false ∧
    (replaced.feeOwed losing card context charged).2 = some 600 := by decide +kernel

private def shipping : Dispatch := ⟨tool,ref.serviceProvider,ref.user,.instrument,event "I6 wird der U6 zugesandt" (on 2026 5 28),.yes,.no,.found none⟩
private def oldIssued : PriorIssue := ⟨{tool with tool := "Alte Karte K5"},event "Alte Karte K5 war bereits ausgegeben" (on 2026 5 26),
  .yes,.yes,.unknown⟩
private def credentials : Dispatch := {shipping with item := .securityFeatures}

theorem dispatch_risk_for_either_item_is_distinct_from_permission_to_send_unsolicited :
    (shipping.unsolicitedProhibited card context).established ∧
    ({shipping with knownReplacement := .found (some oldIssued)}.unsolicitedProhibited card context).established false ∧
    ({shipping with knownReplacement := .found (some {oldIssued with replaced.scope.user := "Andere Kundin"})}.unsolicitedProhibited card context).established ∧
    ({shipping with atUsersRequest := .yes}.unsolicitedProhibited card context).established false ∧
    (credentials.unsolicitedProhibited card context).established false ∧
    (credentials.allocatedRisk card context).established ∧
    (shipping.allocatedRisk card context).established ∧
    ({shipping with sender := "Anderer Ausgeber"}.allocatedRisk card context).established false := by decide +kernel

private def ch : Channels := ⟨tool,event "Kanalverfügbarkeit konkret geprüft" (summer 4),.yes,.no,.yes⟩
private def cost : CostOfReporting := ⟨tool,ch.assessed,.found 0,.yes,.yes⟩
private def cappedTool : SmallInstrument := ⟨card,⟨.found (some 3000),.found none,.found none,.yes,.no,.unknown⟩,.yes⟩
private def unblockable : TechnicalAbility := ⟨tool,.no,.yes,.yes,.no⟩
private def originalSwitch : Deviation := ⟨tool,ch.assessed.name,.providerReportingMeans,
  event "Nur Meldemittel unter gültiger Kleinbetragsregel abbedungen" (summer 1),ch.assessed,.yes,.unknown,.loss unblockable,.unknown,.unknown⟩
private def smallRule : RuleReview := .smallInstrument cappedTool originalSwitch

theorem availability_and_no_fee_are_different_positions_even_under_an_exact_small_instrument_waiver :
    (ch.reportingOffered issuance card context issuerLaw).established ∧
    (ch.releaseRequestOffered issuance card context issuerLaw).established false ∧
    (ch.owed issuance card context smallRule).established false ∧
    (cost.freeNoticeOwed issuance card context).established ∧ (cost.complies issuance card context).established ∧
    ({cost with reportingCostCents := .found 1}.complies issuance card context).established false := by decide +kernel

private def denyUse : UsagePrevention := ⟨tool,losing.id,event "Nutzung von I6 spätestens beim Eingang unterbunden" (summer 3),.yes,.yes⟩
private def reportTime : DatedEvent := ⟨message.reached,.found (summer 3)⟩
private def proofNeeded : ProofRequest := ⟨tool,losing.id,ref.user,ref.serviceProvider,reportTime,
  observedOn "U6 fragt nach Beleg zum I6-Diebstahl" (on 2027 12 3),.unknown,.yes⟩
private def laterProof := {proofNeeded with reached := observedOn proofNeeded.reached.event.name (on 2027 12 6)}
private def proofSent : ProofProvision := ⟨tool,losing.id,event "Anfragebeleg zum konkreten Diebstahl zugesandt" (on 2027 12 6),ref.user,.yes,.unknown⟩

theorem the_notice_requires_prevention_even_when_delayed_and_proof_has_its_own_calendar_deadline :
    (denyUse.fulfilled message losing issuance card context issuerLaw).established ∧
    (denyUse.owed {message with lawfullyPromptAfterKnowledge := .no} losing issuance card context issuerLaw).established ∧
    ({denyUse with allUsesPreventedInRequiredPeriod := .no}.fulfilled message losing issuance card context issuerLaw).established false ∧
    (proofNeeded.owed message losing issuance card context issuerLaw).established ∧
    (laterProof.owed message losing issuance card context issuerLaw).established false ∧
    (proofSent.delivered proofNeeded message losing issuance card context issuerLaw).established ∧
    ({proofSent with incident := "Anderer Vorgang"}.delivered proofNeeded message losing issuance card context issuerLaw).established false := by decide +kernel

private def account : Account := ⟨ref,"Konto für Kartenzahlung",[ref.user],.yes⟩
private def externalIssuer := "Kartenausgeber D19"
private def externalCard : InstrumentReference := ⟨{ref with serviceProvider := externalIssuer},"Von D19 ausgegebene Zahlungskarte"⟩
private def inquiry : IssuerInquiry := ⟨ref,externalCard,"Ersuchen nach verfügbarer Deckung",externalIssuer,account,"Kartenzahlung M3",
  .found 1950,event "Deckungsersuchen erreicht Kontoführer" (summer 10),.yes,.yes,.yes,.unknown⟩
private def response : Answer := ⟨ref,inquiry.id,externalIssuer,event "Kontoführer erteilt die konkrete Nein-Antwort" (summer 11),.no,.yes,.unknown⟩
private def demand : PayerDemand := ⟨ref,inquiry.id,account.id,ref.user,ref.serviceProvider,
  event "Zahlerin verlangt Identität und Antwort" (summer 12),.unknown,.yes,.yes⟩
private def disclosure : Disclosure := ⟨ref,inquiry.id,ref.serviceProvider,ref.user,
  event "Kontoführer teilt Identität und Nein mit" (summer 13),.yes,.no,.unknown,.unknown⟩
private def earlierResponse := {response with given.atTime := clock (summer 9)}
private def sameFirmInquiry : IssuerInquiry := {
  inquiry with
  cardIssuer := ref.serviceProvider
  instrument.scope.serviceProvider := ref.serviceProvider
  instrument.tool := "Eigene Karte des Kontoführers"}

theorem identity_and_the_given_yes_or_no_are_tied_to_the_exact_payer_account_issuer_and_request :
    (demand.issuerIdentityOwed inquiry context).established ∧
    (demand.givenResponseOwed inquiry context response).established ∧
    (disclosure.suppliedIdentity demand inquiry context).established ∧
    (disclosure.suppliedAnswer demand inquiry context response).established ∧
    ({disclosure with actualAnswerValueGiven := .yes}.suppliedAnswer demand inquiry context response).established false ∧
    (demand.givenResponseOwed inquiry context earlierResponse).established false ∧
    ({demand with account := "Anderes Konto derselben Kundin"}.issuerIdentityOwed inquiry context).established false ∧
    ({demand with payer := "Andere Kundin"}.issuerIdentityOwed inquiry context).established false := by decide +kernel

theorem the_duty_to_disclose_a_proven_answer_persists_even_when_its_actual_content_is_open :
    (demand.issuerIdentityOwed inquiry context).established ∧
    (demand.givenResponseOwed inquiry context {response with value := .unknown}).established ∧
    unknownBoth (disclosure.suppliedAnswer demand inquiry context {response with value := .unknown}) ∧
    unknownBoth ({disclosure with actualAnswerValueGiven := .unknown}.suppliedAnswer demand inquiry context response) := by decide +kernel

theorem only_an_actual_external_issuer_request_opens_the_third_party_identification_duty :
    (demand.issuerIdentityOwed sameFirmInquiry context).established false ∧
    (demand.issuerIdentityOwed inquiry context).established := by decide +kernel

#print axioms receipt_and_user_safeguards_are_independent_from_the_issuers_security_obligation
#print axioms the_users_notice_needs_knowledge_but_the_issuers_actual_notice_protection_does_not
#print axioms notice_duty_and_timely_notice_depend_on_the_existing_framework_at_the_relevant_times
#print axioms exact_direct_replacement_expenses_and_each_criterion_for_the_user_clause_are_checked
#print axioms inconsistent_total_and_direct_costs_do_not_sustain_the_fee_and_a_known_cap_is_decisive
#print axioms dispatch_risk_for_either_item_is_distinct_from_permission_to_send_unsolicited
#print axioms availability_and_no_fee_are_different_positions_even_under_an_exact_small_instrument_waiver
#print axioms the_notice_requires_prevention_even_when_delayed_and_proof_has_its_own_calendar_deadline

#print axioms identity_and_the_given_yes_or_no_are_tied_to_the_exact_payer_account_issuer_and_request
#print axioms the_duty_to_disclose_a_proven_answer_persists_even_when_its_actual_content_is_open
#print axioms only_an_actual_external_issuer_request_opens_the_third_party_identification_duty

end GermanLegalLean.Verification.IndependentUserAndIssuerDuties
