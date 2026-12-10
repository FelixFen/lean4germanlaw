import GermanLegalLean.Statutes.BGB.PaymentCustomerIdentifiers
import GermanLegalLean.Statutes.BGB.PaymentExecutionDeadlines
import GermanLegalLean.Statutes.BGB.PaymentInformationTerritory
import GermanLegalLean.Statutes.BGB.PaymentTransferAmounts
import GermanLegalLean.Verification.IndependentPaymentOrderLifecycle

/-! Independent expected results from the pinned BGB and EGBGB text.
The finite case groups vary the clearing actor, territorial component, amount
and time. They also check the actual refusal-to-notification deadline adapter. -/

namespace GermanLegalLean.Verification.IndependentExecutionFixtures

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october clock event observed q context order payment ref calendar)
open PaymentInformationTerritory (ProviderSite Currency Geography Transaction)
open PaymentOrderAccess (OrderCase Receipt)
open PaymentServiceScope (Reference PaymentTerms)
open PaymentServiceAgreements (Context)
open AvoidanceGrounds (Moment)

def recipientBank := "Empfängerbank N22"
def independentRelay := "Korrespondenzbank X17"
def commercialInitiator := "Vertraglicher Auslösedienst im Drittstaat"
def payeeRef : Reference := ⟨"Eingangs- und Lastschriftvertrag N22",payment.payee,recipientBank,"Eingang und Einreichung von W73"⟩
def payeeContext : PaymentServiceAgreements.Context :=
  let ownTerms : PaymentTerms := ⟨payeeRef,.paymentWithoutCredit,.yes,.yes,.no⟩
  {context with
    role := .payee
    contract := {context.contract with
      ref := payeeRef
      concluded := event "Eigener Zahlungsdiensterahmen des Empfängers" (october 3)
      basis := .paymentService ownTerms}}
def unrelatedPayeeRef : Reference := {payeeRef with user := "Fremder Kontohalter"}
def legalAccess : Receipt := ⟨ref,order.id,ref.serviceProvider,
  observed "Auftrag tatsächlich am Freitag bei der Zahlerbank" (october 9 57300),.yes,.unknown⟩
def byPayee : OrderCase := {q with order.route := .throughPayee payment.payee}

def payerSite : ProviderSite := ⟨payment.id,ref.serviceProvider,"Kassel",.payersProvider,.eea,.yes⟩
def payeeSite : ProviderSite := ⟨payment.id,recipientBank,"Oslo",.payeesProvider,.eea,.yes⟩
def relayInIre : ProviderSite := ⟨payment.id,independentRelay,"Dublin",.intermediateOnly,.eea,.no⟩
def relayOutside : ProviderSite := {relayInIre with site := "New York",place := .outsideEea}
def actorOutside : ProviderSite := ⟨payment.id,commercialInitiator,"New York",.initiatingProvider,.outsideEea,.yes⟩

def inEeaEuros : Transaction := ⟨ref,payment.id,"inneres EWR-Stück w73-i",.eea,.euro,[payerSite,payeeSite,relayInIre],.yes,.yes⟩
def inEeaNorwegianKroner : Transaction := {inEeaEuros with currency := .other "NOK" .yes}
def withForeignCurrency : Transaction := {inEeaEuros with currency := .other "USD" .no}
def withOnlyForeignRelay : Transaction := {inEeaEuros with sites := [payerSite,payeeSite,relayOutside]}
def withForeignProvider : Transaction := {inEeaEuros with sites := [payerSite,payeeSite,actorOutside]}
def withBothSpecialScopes : Transaction := {withForeignProvider with currency := .other "USD" .no}
def foreignComponent : Transaction := {withBothSpecialScopes with component := "äußeres Teilstück W73-a",placeOfComponent := .outsideEea}
def whollyOutside : Transaction :=
  {foreignComponent with
    sites := [{payerSite with site := "Toronto",place := .outsideEea},{payeeSite with site := "New York",place := .outsideEea}]}

end GermanLegalLean.Verification.IndependentExecutionFixtures

namespace GermanLegalLean.Verification.IndependentTransferAmounts

open GermanLegalLean GermanLegalLean.BGB
open IndependentExecutionFixtures
open IndependentPaymentOrderAccess (october q ref order payment observed unresolved)
open PaymentTransferAmounts
open PaymentInformationTerritory (Transaction)

set_option maxRecDepth 13000
set_option maxHeartbeats 70000000

private def settlement (geo : Transaction) : PaymentTransferContext.Context :=
  let underlying :=
    if geo.sites.any (fun spot => spot.entity == commercialInitiator) then
      {q with order.route := .throughInitiation commercialInitiator .yes}
    else q
  ⟨underlying,geo,recipientBank,.yes⟩
private def scope (geo : Transaction := inEeaEuros) : ComponentReference :=
  ⟨ref,payment.id,geo.component⟩

private def primary : Transfer :=
  ⟨scope inEeaEuros,ref.serviceProvider,payerSite.site,.payerProvider,recipientBank,
    observed "Zahlerbank sendet den Transfer" (october 12 30600),.found 10000,.found 10000,.yes,.yes,.no,.unknown⟩
private def relay : Transfer :=
  {primary with
    sender := independentRelay
    site := relayInIre.site
    role := .intermediary
    exactTransmitted := observed "Korrespondenzbank sendet leicht gekürzten Betrag" (october 12 31000)
    forwardedMinorUnits := .found 9900}
private def nextRelay : Transfer :=
  {relay with
    sender := "Spätere Korrespondenzbank V"
    site := "Paris"
    exactTransmitted := observed "Zweite Stelle füllt den fehlenden Betrag selbst auf" (october 12 31600)
    forwardedMinorUnits := .found 10000}
private def geoWithBothRelays : Transaction :=
  let added : PaymentInformationTerritory.ProviderSite :=
    ⟨payment.id,nextRelay.sender,nextRelay.site,.intermediateOnly,.eea,.no⟩
  {inEeaEuros with sites := inEeaEuros.sites ++ [added]}

theorem full_forwarding_is_checked_for_every_actual_participant :
    (primary.fullAmountArranged (settlement inEeaEuros) .statutoryDefault).established ∧
    (relay.fullTransferOwed (settlement geoWithBothRelays) .statutoryDefault).established ∧
    (relay.fullAmountArranged (settlement geoWithBothRelays) .statutoryDefault).established false ∧
    (nextRelay.fullAmountArranged (settlement geoWithBothRelays) .statutoryDefault).established ∧
    unresolved ({relay with onSameAmountBasis := .unknown}.fullAmountArranged (settlement inEeaEuros) .statutoryDefault) ∧
    ({relay with sender := "Nicht beteiligtes, in der vollständigen Akte fehlendes Bankhaus"}.fullTransferOwed
      (settlement inEeaEuros) .statutoryDefault).established false := by decide +kernel

private def senderCharge : Charge :=
  ⟨scope inEeaEuros,.payer,ref.serviceProvider,payment.payer,observed "Eigene Bank berechnet separat Entgelt" (october 12 36000),.yes⟩
private def outsiderCharge := {senderCharge with leviedBy := recipientBank}

theorem named_inside_exception_and_two_endpoint_cost_assignment_are_different_questions :
    (transferExcluded (settlement withForeignCurrency)).established ∧
    (transferExcluded (settlement withForeignProvider)).established ∧
    (transferExcluded (settlement withBothSpecialScopes)).established ∧
    (transferExcluded (settlement withOnlyForeignRelay)).established false ∧
    (transferExcluded (settlement foreignComponent)).established false ∧
    (recipientTermsMayDepart (settlement foreignComponent)).established false ∧
    (recipientTermsMayDepart (settlement withForeignCurrency)).established ∧
    (recipientTermsMayDepart (settlement withForeignProvider)).established ∧
    (bothEndpointsInEea (settlement withOnlyForeignRelay)).established ∧
    (bothEndpointsInEea (settlement foreignComponent)).established ∧
    (bothEndpointsInEea (settlement whollyOutside)).established false ∧
    (senderCharge.borneByOwnUser (settlement withBothSpecialScopes)).established ∧
    (outsiderCharge.borneByOwnUser (settlement withBothSpecialScopes)).established false := by decide +kernel

private def agreed : RecipientRegime := .statutory .yes
private def deduction : FeeDeduction :=
  ⟨scope inEeaEuros,payeeContext,observed "Empfänger vereinbart Abzug des eigenen Entgelts" (october 4),
   observed "100 Euro erreichen die Empfängerbank" (october 12 33000),
   observed "Empfängerbank behält 2 Euro ein" (october 12 33100),
   observed "Empfänger erhält die Nettogutschrift" (october 12 33300),
   .found 10000,.found 200,.found 9800,.yes,.yes,.yes,.unknown,.unknown,.unknown,.unknown,.unknown⟩
private def disclosure : RecipientDisclosure :=
  ⟨scope inEeaEuros,recipientBank,payment.payee,observed "Empfänger erhält Aufschlüsselung im Rahmenvertrag" (october 12 35000),
    .frameworkPayment,.found 10000,.found 10000,.found 200,.yes,.yes,.unknown,.yes⟩
private def addressedToOther := {disclosure with recipient := "Fremder Empfänger"}
private def netOnly := {disclosure with grossReported := .found 9800,feeReported := .found 0}
private def variance : RecipientVariance :=
  ⟨scope inEeaEuros,payeeRef,.separateInformation,observed "Abweichung von der gesonderten Information" (october 5),.yes,.unknown⟩

theorem precredit_deduction_and_separate_information_use_exact_agreement_amount_and_recipient :
    (deduction.allowed (settlement inEeaEuros) agreed).established ∧
    ({deduction with chargeActuallyOwedToThisProvider := .no}.allowed (settlement inEeaEuros) agreed).established false ∧
    unresolved ({deduction with deductionSpecificallyAgreedWithPayee := .unknown}.allowed (settlement inEeaEuros) agreed) ∧
    (deduction.separateInformationOwed (settlement inEeaEuros) agreed agreed).established ∧
    (disclosure.fulfilled deduction (settlement inEeaEuros) agreed agreed).established ∧
    (netOnly.fulfilled deduction (settlement inEeaEuros) agreed agreed).established false ∧
    (addressedToOther.fulfilled deduction (settlement inEeaEuros) agreed agreed).established false ∧
    (deduction.separateInformationOwed (settlement withForeignCurrency) agreed (.assessment variance)).established false ∧
    (deduction.separateInformationOwed (settlement inEeaEuros) agreed (.assessment variance)).established := by decide +kernel

private def deductionBeforeOrder : FeeDeduction :=
  {deduction with
    received := observed "Geld ist angeblich schon vor genau dieser Anweisung angekommen" (october 8 48000)
    retained := observed "Abzug angeblich ebenfalls vor genau dieser Anweisung" (october 8 49000)
    credited := observed "Gutschrift angeblich ebenfalls vor genau dieser Anweisung" (october 8 50000)}

theorem received_funds_for_the_deduction_follow_the_matched_order :
    (deductionBeforeOrder.allowed (settlement inEeaEuros) agreed).established false := by decide +kernel

private def aliasedDisclosure : RecipientDisclosure :=
  {disclosure with received := observed deduction.retained.event.name (october 12 35000)}

theorem deduction_and_disclosure_cannot_share_an_event_identity_at_different_times :
    (aliasedDisclosure.fulfilled deduction (settlement inEeaEuros) agreed agreed).gaps.any (·.evidence == .disputed) :=
  by decide +kernel

private def narrowedGross : FeeDeduction :=
  {deduction with receivedMinorUnits := .found 9900,creditedMinorUnits := .found 9700}
private def narrowedReport : RecipientDisclosure := {disclosure with grossReported := .found 9900}

theorem the_complete_amount_to_report_is_independent_of_an_earlier_deduction :
    (primary.fullAmountArranged (settlement inEeaEuros) .statutoryDefault).established ∧
    (relay.fullAmountArranged (settlement inEeaEuros) .statutoryDefault).established false ∧
    (narrowedGross.allowed (settlement inEeaEuros) agreed).established ∧
    (narrowedReport.fulfilled narrowedGross (settlement inEeaEuros) agreed agreed).established false ∧
    (disclosure.fulfilled narrowedGross (settlement inEeaEuros) agreed agreed).established ∧
    unresolved ({disclosure with originalAmountIndependentlyAssignedToThisPayment := .unknown}.fulfilled
      narrowedGross (settlement inEeaEuros) agreed agreed) := by decide +kernel

private def dischargeTrace (g : Guard) (words : String) : Bool := g.witnesses.any (fun p => p.label == words)
private def singlePayee := {payeeContext with agreement := .single payment.id .yes}
private def singleNotice := {disclosure with model := .separatePayment}

theorem information_anchors_follow_the_statutory_sections_of_article248 :
    dischargeTrace (disclosure.fulfilled deduction (settlement inEeaEuros) agreed agreed)
      "Art. 248 § 8 EGBGB gehört zu diesem Rahmenverhältnis" ∧
    dischargeTrace (singleNotice.fulfilled {deduction with payeeRelationship := singlePayee} (settlement inEeaEuros) agreed agreed)
      "Art. 248 § 15 EGBGB gehört genau zu dieser Einzelzahlung" := by decide +kernel

#print axioms full_forwarding_is_checked_for_every_actual_participant
#print axioms named_inside_exception_and_two_endpoint_cost_assignment_are_different_questions
#print axioms precredit_deduction_and_separate_information_use_exact_agreement_amount_and_recipient
#print axioms received_funds_for_the_deduction_follow_the_matched_order
#print axioms deduction_and_disclosure_cannot_share_an_event_identity_at_different_times
#print axioms the_complete_amount_to_report_is_independent_of_an_earlier_deduction
#print axioms information_anchors_follow_the_statutory_sections_of_article248

end GermanLegalLean.Verification.IndependentTransferAmounts

namespace GermanLegalLean.Verification.IndependentCustomerIdentifiers

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (october q ref order payment observed unresolved context event)
open PaymentCustomerIdentifiers

set_option maxRecDepth 13000
set_option maxHeartbeats 70000000

private def fullPayment : PaymentOrderAccess.OrderCase := {q with payment.movementOccurred := .yes}
private def registry : IdentifierScheme :=
  ⟨context,"Meldeformat für Zahlungskonto Nr.19",.paymentAccount,
    observed "Zahlerbank teilt Kennungsanforderung mit" (october 3),.yes,.yes,.yes,.payerProvider⟩
private def suppliedCode : IdentifierEntry :=
  ⟨ref,order.id,payment.id,registry.id,payment.payer,
    observed "Nutzer trägt Kennung schon in den Entwurf ein" (october 8 60000),"Ausgewiesene-Kontonummer-B97",.yes,.unknown⟩
private def payerActor : ActingProvider := ⟨ref,order.id,ref.serviceProvider,.yes⟩
private def registeredAccount := Target.paymentAccount "Konto B97" "Tatsächlich durch Kennung bezeichnete Empfängerin L"
private def executionAt := observed "Bestimmte Bank zahlt mit der benannten Kundenkennung aus" (october 12 33000)
private def locator : CodeMatch :=
  ⟨order.id,payment.id,registry.id,suppliedCode.input,ref.serviceProvider,.yes,registeredAccount,executionAt⟩
private def matched : Execution :=
  ⟨payerActor,executionAt,suppliedCode.input,registeredAccount,.unknown,.yes,.unknown⟩
private def proper : Guard := matched.properRegardingRecipient suppliedCode registry fullPayment (.found locator) registeredAccount.recipient

theorem valid_identifier_execution_addresses_only_its_proven_destination :
    (payerActor.mayUseCode suppliedCode registry q).established ∧
    proper.established ∧
    (matched.properRegardingRecipient suppliedCode registry fullPayment (.found locator) payment.payee).established false ∧
    ({matched with processedCode := "Eigenmächtig ersetzte Kennung"}.properRegardingRecipient
      suppliedCode registry fullPayment (.found locator) registeredAccount.recipient).established false ∧
    unresolved (matched.properRegardingRecipient suppliedCode registry fullPayment .unknown registeredAccount.recipient) ∧
    (payerActor.mayUseCode {suppliedCode with input := "Freier Verwendungszweck Geschenk"} {registry with
      requiredForUnambiguousIdentificationOfTarget := .no} q).established false := by decide +kernel

private def notYetOrdered : Execution :=
  {matched with actual := observed "Betrag angeblich vollzogen, nachdem der Entwurf vorlag" (october 8 60400)}

theorem execution_after_draft_but_before_issuance_does_not_satisfy_the_concrete_order :
    (notYetOrdered.properRegardingRecipient suppliedCode registry fullPayment
      (.found {locator with applicableAt := notYetOrdered.actual}) registeredAccount.recipient).established false := by decide +kernel

private def unrelatedRef := {ref with serviceProvider := "Für diese Zahlung fachlich ausdrücklich fremde Bank",contract := "Eigenes anderes Konto"}
private def unrelatedRegistry : IdentifierScheme :=
  let detachedTerms : PaymentServiceScope.PaymentTerms := ⟨unrelatedRef,.paymentWithoutCredit,.yes,.yes,.no⟩
  {registry with relationship := {context with contract := {context.contract with
    ref := unrelatedRef
    basis := .paymentService detachedTerms
    concluded := event "Ein sonstiges Konto der Zahlerin bei einer unbeteiligten Bank" (october 2 60)}}}

theorem a_known_unrelated_identifier_agreement_does_not_suffice_in_the_direct_order :
    (payerActor.mayUseCode {suppliedCode with scope := unrelatedRef} unrelatedRegistry q).established false ∧
    unresolved (payerActor.mayUseCode {suppliedCode with scope := unrelatedRef} {unrelatedRegistry with
      whichRelationship := .separatelyAffectedProvider "Falscher Auftrag" payment.id .yes} q) := by decide +kernel

private def recognition := observed "Fehler an maßgeblicher Zahlstelle erkennbar" (october 9 57500)
private def invalid : AssignmentAssessment :=
  .apparentlyUnassignable .paymentAccount ref.serviceProvider suppliedCode.input recognition .yes .unknown
private def warning : InvalidCodeNotice :=
  ⟨order.id,registry.id,suppliedCode.input,ref.serviceProvider,payment.payer,
    observed "Zahler wird über nicht zuordenbare Kundenkennung unverzüglich informiert" (october 9 58200),.yes,.yes,.unknown⟩
private def heldFunds : PaidFunds :=
  ⟨ref,order.id,payment.id,ref.serviceProvider,payment.payer,observed "Geldbetrag für genau diesen Auftrag erhalten" (october 9 57000),
    .found 7200,.yes⟩
private def returnedIs (expected : Nat) (input : Obligations.Datum (Option PaidFunds)) : Guard :=
  returnedAmountOwed input invalid suppliedCode registry q (fun amount => .check "Rückgabe genau des geprüften Betrags" (amount == expected))

theorem absent_assignment_carries_own_notice_and_return_of_actually_paid_funds :
    ((AssignmentAssessment.assignable {locator with applicableAt := suppliedCode.supplied}).noticeOwed suppliedCode registry q).established false ∧
    (invalid.noticeOwed suppliedCode registry q).established ∧
    (warning.fulfilled invalid suppliedCode registry q).established ∧
    ({warning with addressee := payment.payee}.fulfilled invalid suppliedCode registry q).established false ∧
    ({warning with legallyPrompt := .no}.fulfilled invalid suppliedCode registry q).established false ∧
    (returnedIs 7200 (.found (some heldFunds))).established ∧
    (returnedIs 7200 (.found none)).established false ∧
    unresolved (returnedIs 7200 .unknown) ∧
    unresolved (returnedIs 7200 (.found (some {heldFunds with order := "Anderer Auftrag"}))) := by decide +kernel

private def verificationNotSettled : ExternalRecipientVerification := ⟨ref,order.id,payment.id,.unknown,.unknown⟩

theorem the_european_verification_question_remains_separate :
    proper.established ∧ unresolved (verificationNotSettled.complied fullPayment) ∧
      ({verificationNotSettled with applies := .yes,compliance := .no}.complied fullPayment).established false := by decide +kernel

theorem execution_needs_the_assignment_at_its_own_time :
    proper.established ∧
    unresolved (matched.properRegardingRecipient suppliedCode registry fullPayment
      (.found {locator with applicableAt := suppliedCode.supplied}) registeredAccount.recipient) := by decide +kernel

#print axioms execution_needs_the_assignment_at_its_own_time
#print axioms valid_identifier_execution_addresses_only_its_proven_destination
#print axioms execution_after_draft_but_before_issuance_does_not_satisfy_the_concrete_order
#print axioms a_known_unrelated_identifier_agreement_does_not_suffice_in_the_direct_order
#print axioms absent_assignment_carries_own_notice_and_return_of_actually_paid_funds
#print axioms the_european_verification_question_remains_separate

end GermanLegalLean.Verification.IndependentCustomerIdentifiers

namespace GermanLegalLean.Verification.IndependentPaymentExecutionPeriods

open GermanLegalLean GermanLegalLean.BGB
open IndependentExecutionFixtures
open IndependentPaymentOrderAccess (october q ref order payment clock targetTime observed event calendar unresolved)
open PaymentExecutionDeadlines
open PaymentOrderAccess (Schedule lastMoment)
open PaymentOrderRefusal (Refusal ExecutionReview NoticeTimeLimit RefusalNotice)
open PaymentTransferAmounts (ComponentReference)
open PaymentInformationTerritory (Transaction)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

set_option maxRecDepth 14500
set_option maxHeartbeats 84000000

private def transfer (geo : Transaction) (orderCase : PaymentOrderAccess.OrderCase := q) : PaymentTransferContext.Context :=
  ⟨orderCase,geo,recipientBank,.yes⟩
private def euro := transfer inEeaEuros
private def kroner := transfer inEeaNorwegianKroner
private def component (geo : Transaction := inEeaEuros) : ComponentReference := ⟨ref,payment.id,geo.component⟩
private def regular : PayerPlan :=
  ⟨legalAccess,calendar,.found none,.found none,.found none,.found none,.statutory .yes,.noLawfulExecutionRefusal .yes⟩
private def last (day : Std.Time.Day.Ordinal) : Moment := lastMoment (october day).day
private def endsAt (planned : PayerPlan) (c : PaymentTransferContext.Context) (moment : Moment) : Guard :=
  planned.withExecutionDeadline c (fun calculated => .check "Konkretes Fristende entspricht dem kalenderbezogenen Soll" (calculated.tick? == moment.tick?))

private def provedPaper : PaperExtension :=
  ⟨component inEeaEuros,order.id,observed "Ursprünglich abgegebener Papierauftrag" (october 9 55000),.yes,.yes,.yes⟩
private def printedLater :=
  {provedPaper with
    originalInitiation := observed "Digitaler Auftrag wurde erst später ausgedruckt" (october 9 58500)
    originatedOnPaper := .no}
private def fourDays : FourDayTerms :=
  ⟨component inEeaEuros,order.id,observed "Nicht-Euro-Frist wird vor Ausführung wirksam vereinbart" (october 8),.found 4,.yes,.yes,.unknown⟩
private def daysPlan := {regular with extension := .found (some fourDays)}
private def forPaper := {regular with paper := .found (some provedPaper)}

theorem ordinary_paper_and_four_day_agreement_derive_distinct_calendar_ends :
    (endsAt regular euro (last 12)).established ∧
    (endsAt forPaper euro (last 13)).established ∧
    (endsAt {regular with paper := .found (some printedLater)} euro (last 12)).established ∧
    (endsAt daysPlan kroner (last 15)).established ∧
    (endsAt daysPlan euro (last 12)).established ∧
    (endsAt {daysPlan with extension := .found (some {fourDays with days := .found 5})} kroner (last 12)).established ∧
    (endsAt {daysPlan with paper := .found (some provedPaper)} kroner (last 16)).established false ∧
    (endsAt {daysPlan with paper := .found (some provedPaper)} kroner (last 15)).established := by decide +kernel

private def outsiderNok :=
  {withOnlyForeignRelay with placeOfComponent := .outsideEea,currency := .other "NOK" .yes}
private def disputedFourDay := fourDays.withAgreedLength (transfer outsiderNok) legalAccess (fun _ => .top)

theorem three_statutory_scope_exceptions_have_distinct_cases :
    (shortPeriodExcluded (transfer withForeignCurrency)).established ∧
    (shortPeriodExcluded (transfer withForeignProvider)).established ∧
    (agreedPeriodExcluded (transfer withForeignCurrency)).established ∧
    (agreedPeriodExcluded (transfer withForeignProvider)).established false ∧
    (forwardingMayDepartInEea (transfer withForeignCurrency)).established ∧
    (forwardingMayDepartInEea (transfer withForeignProvider)).established false ∧
    (shortPeriodExcluded (transfer foreignComponent)).established false ∧
    (endsAt regular (transfer foreignComponent) (last 12)).established false ∧
    unresolved disputedFourDay ∧ disputedFourDay.gaps.any (·.evidence == .disputed) := by decide +kernel

private def incoming : Arrival :=
  ⟨component inEeaEuros,recipientBank,observed "Betrag wird bei Empfängerbank verfügbar" (october 12 86399),
    .fundsAvailableToRecipientProvider,.found 10000,.yes,.unknown⟩
private def receive (listed : List Arrival) : ArrivalFile :=
  ⟨component inEeaEuros,.found 10000,listed,.yes,.unknown⟩
private def lateArrival :=
  {incoming with posted := observed "Betrag kommt erst einen Zeitpunkt später an" (october 13 0)}
private def earlierEvaluation : PaymentTransferContext.Context :=
  let old := october 12 58000
  {euro with order.context.evaluated := old,order.context.contract.asOf := clock old}
private def netCreditAtSameMoment : Arrival :=
  {incoming with stage := .creditedToCustomer,moneyArrivedMinorUnits := .found 9800}
private def lateCreditWithContradictoryIdentity : Arrival :=
  {netCreditAtSameMoment with posted := observed netCreditAtSameMoment.posted.event.name (october 13 0)}
private def oneCentShort := {incoming with moneyArrivedMinorUnits := .found 9999}
private def lastCent :=
  {incoming with
    posted := observed "Der ausstehende Cent wird zusätzlich bereitgestellt" (october 12 86397)
    moneyArrivedMinorUnits := .found 1}

theorem money_at_payee_bank_and_customer_credit_are_separate_through_the_last_event :
    ((receive [incoming]).timely regular euro).established ∧
    ((receive [lateArrival]).timely regular euro).established false ∧
    ((receive [oneCentShort,{lastCent with stage := .paymentMessage}]).timely regular euro).established false ∧
    ((receive [oneCentShort,lastCent]).timely regular euro).established ∧
    ((receive [incoming,netCreditAtSameMoment]).timely regular euro).established ∧
    ((receive [netCreditAtSameMoment]).timely regular euro).established false ∧
    ((receive [incoming,lateCreditWithContradictoryIdentity]).timely regular euro).gaps.any (·.evidence == .disputed) ∧
    ((receive [incoming,incoming]).timely regular euro).gaps.any (·.evidence == .disputed) ∧
    unresolved ((receive []).timely regular earlierEvaluation) ∧
    ((receive []).timely regular euro).established false := by decide +kernel

private def actualRefusal : Refusal :=
  ⟨ref,order.id,"Rechtlich zugeordnete Bankablehnung W73",ref.serviceProvider,.execution,
    observed "Nach Bankzugang verweigert die Zahlerbank die Ausführung" (october 12 35000),.yes,.unknown,.unknown⟩
private def grounds : ExecutionReview :=
  ⟨ref,order.id,.expresslyReviewed ref order.id .yes,.no,.yes,.yes⟩
private def refused := {regular with clearance := .actualRefusal actualRefusal grounds}
private def nextAppointment : Schedule := ⟨ref,order.id,payment.payer,ref.serviceProvider,
  event "Terminvereinbarung erst am Folgetag der Ablehnung" (october 13 45000),
  .atFixedDay (.found (october 15).day),.yes,.unknown,.unknown⟩
private def alteredLater := {refused with appointment := .found (some nextAppointment)}
private def computedAdapter :=
  (alteredLater.noticeLimitAtRefusal euro actualRefusal (last 12) .unknown).2
private def notice : RefusalNotice :=
  ⟨ref,order.id,actualRefusal.id,ref.serviceProvider,payment.payer,observed "Noch am Montag zugestellte Ablehnungsmitteilung" (october 12 40000),
    .asFarAsPossible .yes,.no,.no,.yes,.yes,.unknown⟩

private def noticeWithinAttachedLimit (notification : RefusalNotice) : Bool :=
  (computedAdapter.map fun bound =>
    (notification.satisfied actualRefusal q (.ordinary .yes) (.derivedFromExecutionPeriod bound)).established).getD false

theorem lawful_refusal_suppresses_the_execution_clock_without_removing_the_earlier_notice_limit :
    (endsAt alteredLater euro (last 12)).established false ∧
    (alteredLater.noticeLimitAtRefusal euro actualRefusal (last 12) .unknown).1.established ∧
    (alteredLater.noticeLimitAtRefusal euro actualRefusal (last 16) .unknown).2.isNone ∧
    noticeWithinAttachedLimit notice ∧
    noticeWithinAttachedLimit {notice with reached := observed "Mitteilung erst am folgenden Morgen" (october 13 0)} = false :=
  by decide +kernel

private def receiverCase := transfer inEeaEuros byPayee
private def receiveOrder := observed "Auftrag erreicht eigenen Zahlungsdienstleister des Empfängers" (october 9 55500)
private def payeePlan : PayeePlan :=
  ⟨component inEeaEuros,payeeContext,receiveOrder,
    observed "Empfänger und seine Bank vereinbaren die konkrete Frist" (october 4),.found (october 12 39600),
    .yes,.statutory .yes,.unknown,.unknown,.unknown⟩
private def debitOrder : DirectDebitSettlement :=
  ⟨component inEeaEuros,payment.payee,recipientBank,observed "Empfänger meldet Fälligkeit am 13." (october 9 55100),
    .found (october 13).day,.found (october 12 39000),.yes,.yes,.unknown⟩
private def forwarding : ForwardedOrder :=
  ⟨component inEeaEuros,order.id,recipientBank,ref.serviceProvider,
    observed "Auftrag wird noch vor der Clearinggrenze weitergeleitet" (october 12 38999),.yes,.unknown⟩
private def afterClearing :=
  {forwarding with
    communicated := observed "Auftrag erreicht die Zahlerbank nach der Clearinggrenze" (october 12 39100)}
private def sameNotice :=
  {debitOrder with
    notice := observed "Fälligkeit liegt zur gleichen Zeitmarke vor" (october 12 38999)}

theorem payee_bank_transmission_has_two_distinct_time_questions :
    (forwarding.timelyUnderAgreement payeePlan receiverCase).established ∧
    (forwarding.timelyForSettlement debitOrder payeePlan receiverCase).established ∧
    (afterClearing.timelyUnderAgreement payeePlan receiverCase).established ∧
    (afterClearing.timelyForSettlement debitOrder payeePlan receiverCase).established false ∧
    ({forwarding with recipient := "Andere Bank"}.timelyUnderAgreement payeePlan receiverCase).established false ∧
    (forwarding.timelyUnderAgreement payeePlan euro).established false ∧
    unresolved (forwarding.timelyForSettlement sameNotice payeePlan receiverCase) ∧
    (forwarding.timelyForSettlement {sameNotice with noticeAvailableBeforeTransmissionAtSameMark := .yes}
      payeePlan receiverCase).established := by decide +kernel

private def microId : PaymentInstrument.InstrumentReference :=
  ⟨ref,"Persönlich vereinbartes Kleinbetragsverfahren"⟩
private def microInstrument : SmallValuePaymentInstruments.SmallInstrument :=
  ⟨⟨microId,.paymentProcedure .yes,event "Instrument für einzelne Beträge bis dreißig Euro vereinbart" (october 4),.yes,.yes⟩,
    ⟨.found (some 3000),.found none,.found none,.yes,.no,.no⟩,.yes⟩
private def microEnd : SmallValuePaymentInstruments.AlternativeSchedule :=
  ⟨microId,order.id,.found (last 14),.yes⟩
private def microTerm : SmallValuePaymentInstruments.Deviation :=
  ⟨microId,order.id,.executionPeriods,event "Konkrete wirksame Kleinbetragsfrist vereinbart" (october 5),order.issued,
    .yes,.unknown,.deadline microEnd,.unknown,.unknown⟩
private def microPlan : PayerPlan :=
  {regular with instrument := .agreed microInstrument microTerm}

private def wrongMicroTerm := {microTerm with caseId := "Nicht derselbe Kleinbetragsauftrag"}
private def wrongMicroPlan := {microPlan with instrument := .agreed microInstrument wrongMicroTerm}

theorem small_amount_payment_uses_the_exact_agreed_alternative_deadline :
    (endsAt microPlan euro (last 14)).established ∧
    (endsAt microPlan euro (last 12)).established false ∧
    unresolved (endsAt wrongMicroPlan euro (last 14)) := by decide +kernel

#print axioms small_amount_payment_uses_the_exact_agreed_alternative_deadline
#print axioms ordinary_paper_and_four_day_agreement_derive_distinct_calendar_ends
#print axioms three_statutory_scope_exceptions_have_distinct_cases
#print axioms money_at_payee_bank_and_customer_credit_are_separate_through_the_last_event
#print axioms lawful_refusal_suppresses_the_execution_clock_without_removing_the_earlier_notice_limit
#print axioms payee_bank_transmission_has_two_distinct_time_questions

end GermanLegalLean.Verification.IndependentPaymentExecutionPeriods
