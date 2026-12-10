import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentTermsMandatory

namespace GermanLegalLean.BGB.PaymentValueAndAvailability

open PaidBusinessManagement (fact gap chronology)
open PaymentOrderAccess (Calendar lastMoment)
open PaymentInformationTerritory (Currency)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentServiceScope (Reference)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

abbrev availabilitySource := "bgb.675t.1.1.prompt-availability-after-receipt-on-payee-provider-account"
abbrev noConversionSource := "bgb.675t.1.1.1.no-currency-conversion-required"
abbrev conversionSource := "bgb.675t.1.1.2.only-conversion-between-eea-currencies"
abbrev creditValueSource := "bgb.675t.1.2.value-credit-no-later-than-business-day-of-provider-receipt"
abbrev withoutAccountSource := "bgb.675t.1.3.prompt-availability-even-without-payee-account"
abbrev consumerDepositSource := "bgb.675t.2.1.consumer-cash-deposit-promptly-available-and-value-dated"
abbrev commercialDepositSource := "bgb.675t.2.2.business-user-cash-deposit-by-next-business-day"
abbrev noAccountDepartureSource := "bgb.675t.5.1.1.no-account-availability-may-be-varied-for-designated-eea-component"
abbrev depositExcludedSource := "bgb.675t.5.1.2.cash-deposit-rule-excluded-for-designated-eea-component"

structure Context where
  userRelationship : PaymentServiceAgreements.Context
  locality : PaymentInformationTerritory.Context
  beneficiary : String
  providerLegallyActsForThisPayee : Evidence := .unknown
  deriving Repr

def Context.bound (c : Context) (source : String) : Guard := .all [
  c.userRelationship.common source,c.locality.bound source,
  c.userRelationship.temporal.current c.locality.payment c.userRelationship.evaluated source,
  .check "Zahlungsdienstleistungsverhältnis und örtlicher Befund gehören zu genau demselben Empfänger, Anbieter, Zahlungsvorgang und Bewertungszeitpunkt"
    (c.locality.contract.ref == c.userRelationship.scope && !c.locality.payment.isEmpty &&
      c.locality.contract.concluded.name == c.userRelationship.contract.concluded.name &&
      c.locality.contract.concluded.atTime == c.userRelationship.contract.concluded.atTime &&
      c.locality.asOf.tick? == c.userRelationship.evaluated.tick? && c.beneficiary == c.userRelationship.scope.user),
  c.userRelationship.role.isPayee source,
  (match c.locality.territory with
    | .transaction t =>
      if t.sites.any (fun location => location.payment == c.locality.payment &&
        location.role == .payeesProvider && location.participatingThroughAContractWithPaymentUser == .yes &&
        location.entity != c.userRelationship.scope.serviceProvider) then
        fact source "Örtliche Rolle des Empfängerdienstleisters widerspricht der konkreten Zahlungsdienstbeziehung" .disputed
      else .top
    | _ => .top),
  fact source "Zahlungsdienstleister handelt bei genau diesem Zahlungsvorgang für den konkreten Zahlungsempfänger"
    c.providerLegallyActsForThisPayee]

private def Context.withLocatedTransaction (c : Context) (source : String)
    (next : PaymentInformationTerritory.Transaction → Guard) : Guard :=
  match c.locality.territory with
  | .transaction t =>
    let wellFormed := t.bound c.userRelationship.scope c.locality.payment source
    if wellFormed.established then .all [wellFormed,next t] else wellFormed
  | .noExcludingContext confirmed =>
    .deny (fact source "In dieser konkreten Zahlungsfrage ist der besondere territoriale Ausnahmetatbestand ausgeschlossen" confirmed)
  | .unknown => gap source "Währung und konkreter Ausführungsort dieses Zahlungsteils"
  | .disputed => fact source "Gebiet und Währung der konkreten Rechtsposition sind streitig" .disputed

def Context.thirdCurrencyInside (c : Context) (source : String) : Guard :=
  c.withLocatedTransaction source fun p => .all [p.placeOfComponent.isInEea source,p.bothInEeaWithOutsideCurrency]

def Context.noAccountRuleMayDepart (c : Context) : Guard :=
  .all [c.bound noAccountDepartureSource,c.thirdCurrencyInside noAccountDepartureSource]

def Context.cashRuleExcludedInside (c : Context) : Guard :=
  .all [c.bound depositExcludedSource,c.thirdCurrencyInside depositExcludedSource]

inductive AvailabilityPosition where
  | beneficiaryWithAccount | beneficiaryWithoutAccount | creditedValueDate | cashDeposit
  deriving BEq, Repr

structure Departure where
  scope : Reference
  payment : String
  component : String
  position : AvailabilityPosition
  agreed : DatedEvent
  legallyEffectiveForThisPosition : Evidence := .unknown
  agreedBeforeTriggerAtSameMark : Evidence := .unknown
  deriving Repr

inductive Terms where
  | statutory (noApplicableDeparture : Evidence)
  | assessed (term : Departure)
  | unknown | disputed
  deriving Repr

def Terms.statuteApplies (terms : Terms) (c : Context) (target : AvailabilityPosition)
    (trigger : DatedEvent) (source : String) : Guard :=
  match terms with
  | .statutory confirmed => fact source "Es gilt in genau dieser Frage die gesetzliche Vorgabe ohne abweichende wirksame Abrede" confirmed
  | .assessed clause =>
    let scopeMatches := clause.scope == c.userRelationship.scope && clause.payment == c.locality.payment &&
      clause.position == target && match c.locality.territory with
        | .transaction t => clause.component == t.component
        | _ => false
    if !scopeMatches then gap source "Abweichende Vereinbarung für genau diese Zahlungsposition und ihren konkreten Teil"
    else .deny (.all [
      clause.agreed.observed c.userRelationship.contract.asOf "Beteiligte haben die konkret bezeichnete Abweichung wirksam vereinbart" source,
      chronology source [c.userRelationship.contract.concluded,clause.agreed.event,trigger.event],
      ordered clause.agreed.event trigger.event clause.agreedBeforeTriggerAtSameMark
        "Abweichende Abrede stand vor dem maßgeblichen Auslösevorgang bereits fest" source,
      fact source "Vereinbarung regelt genau die geprüfte rechtliche Position" clause.legallyEffectiveForThisPosition,
      .any [c.locality.thirdStateScope,
        match target with
        | .beneficiaryWithoutAccount => .any [c.noAccountRuleMayDepart,
          c.withLocatedTransaction PaymentTermsMandatory.nonEuroSource (fun p => p.currency.notEuro PaymentTermsMandatory.nonEuroSource)]
        | .cashDeposit =>
          c.withLocatedTransaction PaymentTermsMandatory.nonEuroSource (fun p => p.currency.notEuro PaymentTermsMandatory.nonEuroSource)
        | _ => .bottom]])
  | .unknown => gap source "Rechtlich einschlägige Abrede zur Verfügbarkeit oder Wertstellung des konkreten Betrags"
  | .disputed => fact source "Abweichende Abrede zur Verfügbarkeit oder Wertstellung ist streitig" .disputed

inductive Conversion where
  | noneRequired (legallyNoConversionRequired : Evidence)
  | onlyBetween (sourceCurrency targetCurrency : Currency) (actualAndOnlyConversion : Evidence)
  | other (determinedNotCovered : Evidence)
  | unknown | disputed
  deriving Repr

def Conversion.inScope (x : Conversion) : Guard :=
  match x with
  | .noneRequired confirmed => fact noConversionSource "Empfängerdienstleister muss für diesen Betrag keine Währungsumrechnung vornehmen" confirmed
  | .onlyBetween fromCurrency targetCurrency confirmed => .all [
    fromCurrency.inEea conversionSource,targetCurrency.inEea conversionSource,
    fact conversionSource "Nur genau diese Umrechnung zwischen EWR-Währungen ist für diesen Betrag nötig" confirmed]
  | .other confirmed => .deny (fact conversionSource "Die nötige Umrechnung geht über die gesetzlich gedeckten Währungspaare hinaus" confirmed)
  | .unknown => gap availabilitySource "Ob und zwischen welchen Währungen der Betrag umgerechnet werden muss"
  | .disputed => fact availabilitySource "Erforderlichkeit oder Umfang der Währungsumrechnung ist streitig" .disputed

inductive BeneficiaryAccount where
  | creditedTo (account : Account)
  | withoutAccount (userHasNoPaymentAccountInThisRelationship : Evidence)
  | unknown | disputed
  deriving Repr

def BeneficiaryAccount.position (a : BeneficiaryAccount) (c : Context)
    (next : AvailabilityPosition → Guard) : Guard :=
  match a with
  | .creditedTo account =>
    .all [account.belongs c.userRelationship.scope availabilitySource,next .beneficiaryWithAccount]
  | .withoutAccount noAccount => .all [
    fact withoutAccountSource "Der betroffene Zahlungsempfänger unterhält bei der konkret geprüften Zahlung kein Zahlungskonto" noAccount,
    next .beneficiaryWithoutAccount]
  | .unknown => gap availabilitySource "Konkretes Zahlungskonto des Empfängers oder festgestelltes Fehlen"
  | .disputed => fact availabilitySource "Kontobezug des konkreten Zahlungsempfängers ist streitig" .disputed

structure SettlementReceipt where
  scope : Reference
  payment : String
  beneficiary : String
  receivingProviderAccount : String
  target : BeneficiaryAccount
  received : DatedEvent
  creditedValueMinorUnits : Datum Nat
  conversion : Conversion
  amountEnteredThisProviderAccountForThisPayment : Evidence := .unknown
  providerContractAppliesAtReceiptAtSameMark : Evidence := .unknown
  deriving Repr

def SettlementReceipt.bound (r : SettlementReceipt) (c : Context) (source : String) : Guard := .all [
  c.bound source,
  .check "Eingang, Konto des Empfängerdienstleisters und Zahlungsempfänger sind dem konkret erfassten Vorgang zugeordnet"
    (r.scope == c.userRelationship.scope && r.payment == c.locality.payment && r.beneficiary == c.beneficiary &&
      !r.receivingProviderAccount.isEmpty),
  r.received.observed c.userRelationship.contract.asOf "Zahlungsbetrag ist tatsächlich dem Konto des Empfängerdienstleisters zugegangen" source,
  chronology source [c.userRelationship.contract.concluded,r.received.event],
  ordered c.userRelationship.contract.concluded r.received.event r.providerContractAppliesAtReceiptAtSameMark
    "Zahlungsverhältnis bestand bereits beim maßgeblichen Eingang des Betrags beim Anbieter" source,
  fact source "Eingang auf dem Anbieter-Konto ist für diesen tatsächlichen Zahlungsvorgang nachgewiesen"
    r.amountEnteredThisProviderAccountForThisPayment]

def SettlementReceipt.availabilityOwed (r : SettlementReceipt) (c : Context) (terms : Terms) : Guard := .all [
  r.bound c availabilitySource,r.conversion.inScope,
  r.target.position c (fun position => terms.statuteApplies c position r.received availabilitySource)]

def SettlementReceipt.withLatestCreditValue (r : SettlementReceipt) (c : Context) (terms : Terms)
    (calendar : Calendar) (next : Date → Guard) : Guard := .all [
  r.bound c creditValueSource,
  terms.statuteApplies c .creditedValueDate r.received creditValueSource,
  (match r.target with
    | .creditedTo account => account.belongs c.userRelationship.scope creditValueSource
    | .withoutAccount _ => .bottom
    | .unknown => gap creditValueSource "Betrag soll einem konkreten Zahlungskonto des Zahlungsempfängers gutgeschrieben werden"
    | .disputed => fact creditValueSource "Konkrete Zahlungskontogutschrift und Kontozuordnung sind streitig" .disputed),
  .check "Kalender gehört dem Empfängerdienstleister für genau diesen Zahlungsvorgang"
    (calendar.scope == r.scope && calendar.payment == r.payment && calendar.serviceProvider == r.scope.serviceProvider),
  fact creditValueSource "Geschäftstagsakte für den konkreten Eingang ist rechtlich zugeordnet" calendar.legallyControlsThisClock,
  r.received.localTime.checked "Tag des tatsächlichen Geldeingangs auf dem Konto des Empfängerdienstleisters" [creditValueSource] fun t =>
    if calendar.status t.day == .no then
      gap creditValueSource "Ermitteltes Wertstellungsdatum bei einem feststehenden Eingang außerhalb eines Geschäftstags"
    else .all [calendar.businessDay t.day,next t.day]]

structure AvailabilityAct where
  payment : String
  beneficiary : String
  provider : String
  available : DatedEvent
  amount : Datum Nat
  sameLegallyRelevantAmountBasis : Evidence := .unknown
  availableAfterReceiptAtSameMark : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def AvailabilityAct.bound (a : AvailabilityAct) (c : Context) (trigger : DatedEvent)
    (required : Datum Nat) (source : String) : Guard := .all [
  .check "Dieselbe konkrete Zahlung wird dem maßgeblichen Empfänger durch dessen Dienstleister tatsächlich zur Verfügung gestellt"
    (a.payment == c.locality.payment && a.beneficiary == c.beneficiary && a.provider == c.userRelationship.scope.serviceProvider),
  a.available.observed c.userRelationship.contract.asOf "Der Zahlungsempfänger kann tatsächlich über diesen Betrag verfügen" source,
  chronology source [c.userRelationship.contract.concluded,trigger.event,a.available.event],
  ordered trigger.event a.available.event a.availableAfterReceiptAtSameMark
    "Verfügbarkeit gehört zum tatsächlich zuvor erhaltenen Zahlungsbetrag" source,
  let comparable := fact source "Vergleich von erhaltenem und verfügbarem Betrag hat eine gemeinsame rechtliche Währungsbasis"
    a.sameLegallyRelevantAmountBasis
  if !comparable.established then comparable
  else .all [comparable,required.checked "Benötigter konkreter Zahlungsbetrag" [source] fun received =>
    a.amount.checked "Tatsächlich verfügbarer Betrag" [source] fun available =>
      .check "Vollständiger erforderlicher Betrag ist für diese Zahlung verfügbar" (0 < received && received == available)]]

def AvailabilityAct.promptlyFulfilled (a : AvailabilityAct) (r : SettlementReceipt) (c : Context)
    (terms : Terms) : Guard := .all [
  r.availabilityOwed c terms,a.bound c r.received r.creditedValueMinorUnits availabilitySource,
  fact availabilitySource "Verfügbarkeit wurde ohne schuldhaftes Zögern hergestellt" a.withoutCulpableDelay]

structure CreditValue where
  scope : Reference
  payment : String
  creditedAccount : String
  booked : DatedEvent
  actualValueDate : Datum Date
  sameCreditAndInterestPosition : Evidence := .unknown
  bookedAfterReceiptAtSameMark : Evidence := .unknown
  deriving Repr

def CreditValue.bound (v : CreditValue) (c : Context) (target : Account) (trigger : DatedEvent)
    (source : String) : Guard := .all [
  .check "Zinswertstellung ist der konkreten Gutschrift auf genau diesem Zahlungskonto zugeordnet"
    (v.scope == c.userRelationship.scope && v.payment == c.locality.payment &&
      v.creditedAccount == target.id && !v.creditedAccount.isEmpty),
  v.booked.observed c.userRelationship.contract.asOf "Gutschrift ist tatsächlich auf dem Zahlungskonto gebucht" source,
  chronology source [c.userRelationship.contract.concluded,trigger.event,v.booked.event],
  ordered trigger.event v.booked.event v.bookedAfterReceiptAtSameMark
    "Gutschrift betrifft den tatsächlich zuvor angelieferten konkreten Zahlungsbetrag" source,
  fact source "Wertstellungsdatum ist der tatsächlich für diese Gutschrift verwendete Zinszeitbezug" v.sameCreditAndInterestPosition]

def CreditValue.fulfilled (v : CreditValue) (r : SettlementReceipt) (c : Context) (terms : Terms)
    (calendar : Calendar) : Guard :=
  r.withLatestCreditValue c terms calendar fun latest => match r.target with
  | .creditedTo account => .all [
    v.bound c account r.received creditValueSource,
    v.actualValueDate.checked "Vom Zahlungsdienstleister tatsächlich zugrunde gelegtes Wertstellungsdatum" [creditValueSource] fun value =>
      .check "Wertstellung ist spätestens der maßgebliche Geschäftstag des Geldeingangs" (compare value latest != .gt)]
  | _ => .bottom

structure CashDeposit where
  scope : Reference
  payment : String
  depositor : String
  depositorLegallyPaymentServiceUserForDeposit : Evidence := .unknown
  account : Account
  cashAccepted : DatedEvent
  amount : Datum Nat
  payingCashIntoThisPaymentAccount : Evidence := .unknown
  depositedCurrencyMatchesAccountDenomination : Evidence := .unknown
  depositorIsConsumerInThisPaymentService : Evidence := .unknown
  relationshipAlreadyInForceAtSameMark : Evidence := .unknown
  deriving Repr

def CashDeposit.bound (d : CashDeposit) (c : Context) (terms : Terms) : Guard := .all [
  c.bound consumerDepositSource,
  .check "Bareinzahlung und Zahlungskonto gehören zum konkret erfassten Zahlungsdienst" (d.scope == c.userRelationship.scope &&
    !d.depositor.isEmpty && d.payment == c.locality.payment),
  d.account.belongs c.userRelationship.scope consumerDepositSource,
  d.cashAccepted.observed c.userRelationship.contract.asOf "Zahlungsdienstleister hat das belegte Bargeld entgegengenommen" consumerDepositSource,
  chronology consumerDepositSource [c.userRelationship.contract.concluded,d.cashAccepted.event],
  ordered c.userRelationship.contract.concluded d.cashAccepted.event d.relationshipAlreadyInForceAtSameMark
    "Zahlungsdienstleister hatte das konkrete Zahlungsverhältnis bei Bargeldannahme bereits begründet" consumerDepositSource,
  fact consumerDepositSource "Einzahlende Person handelt für die konkret geprüfte Bareinzahlung als Zahlungsdienstnutzer"
    d.depositorLegallyPaymentServiceUserForDeposit,
  fact consumerDepositSource "Der benannte Betrag wurde bar gerade auf dieses Zahlungskonto eingezahlt" d.payingCashIntoThisPaymentAccount,
  fact consumerDepositSource "Bargeld wurde in der Währung des tatsächlich betroffenen Zahlungskontos entgegengenommen"
    d.depositedCurrencyMatchesAccountDenomination,
  .deny c.locality.thirdStateScope,.deny c.cashRuleExcludedInside,
  terms.statuteApplies c .cashDeposit d.cashAccepted consumerDepositSource]

def CashDeposit.consumerOwed (d : CashDeposit) (c : Context) (terms : Terms) : Guard := .all [
  d.bound c terms,
  fact consumerDepositSource "Einzahlender Zahlungsdienstnutzer ist in dieser konkreten Beziehung Verbraucher"
    d.depositorIsConsumerInThisPaymentService]

def CashDeposit.withBusinessDeadline (d : CashDeposit) (c : Context) (terms : Terms) (calendar : Calendar)
    (next : Moment → Guard) : Guard := .all [
  d.bound c terms,
  .deny (fact commercialDepositSource "Einzahlender Zahlungsdienstnutzer ist Verbraucher" d.depositorIsConsumerInThisPaymentService),
  .check "Geschäftstagsakte betrifft genau die Bareinzahlung und den zuständigen Zahlungsdienstleister"
    (calendar.scope == d.scope && calendar.payment == d.payment && calendar.serviceProvider == d.scope.serviceProvider),
  fact commercialDepositSource "Maßgebliche Geschäftstage gehören zu dieser Bareinzahlung" calendar.legallyControlsThisClock,
  d.cashAccepted.localTime.checked "Tatsächlicher Zeitpunkt der Entgegennahme des Bargelds" [commercialDepositSource] fun t =>
    calendar.withBusinessDay .forward t.day 1 commercialDepositSource (next ∘ lastMoment)]

def CashDeposit.consumerFulfilled (d : CashDeposit) (c : Context) (terms : Terms)
    (available : AvailabilityAct) (value : CreditValue) (valueWithoutCulpableDelay : Evidence)
    (latestLegallyPromptValueDate : Datum Date) : Guard := .all [
  d.consumerOwed c terms,
  available.bound c d.cashAccepted d.amount consumerDepositSource,
  value.bound c d.account d.cashAccepted consumerDepositSource,
  fact consumerDepositSource "Die tatsächliche Verfügbarkeit erfolgte unverzüglich" available.withoutCulpableDelay,
  fact consumerDepositSource "Die tatsächliche Wertstellung erfolgte unverzüglich" valueWithoutCulpableDelay,
  latestLegallyPromptValueDate.checked "Im konkreten Verbraucherfall noch unverzügliches spätestes Wertstellungsdatum"
      [consumerDepositSource] fun ending =>
    value.actualValueDate.checked "Bei der konkreten Bareinzahlung tatsächlich verwendetes Wertstellungsdatum" [consumerDepositSource] fun applied =>
      .check "Angewandte Wertstellung hält die rechtlich bestimmte Unverzüglichkeitsgrenze ein"
        (compare applied ending != .gt)]

def CashDeposit.businessFulfilled (d : CashDeposit) (c : Context) (terms : Terms) (calendar : Calendar)
    (available : AvailabilityAct) (value : CreditValue) : Guard :=
  d.withBusinessDeadline c terms calendar fun last => .all [
    available.bound c d.cashAccepted d.amount commercialDepositSource,
    value.bound c d.account d.cashAccepted commercialDepositSource,
    available.available.localTime.checked "Zeitpunkt der tatsächlich hergestellten Verfügbarkeit" [commercialDepositSource] fun t =>
      .check "Verfügbarkeit spätestens beim Ablauf des nächsten maßgeblichen Geschäftstags" (t.noLaterThan last),
    value.actualValueDate.checked "Tatsächliches Wertstellungsdatum der Bareinzahlung" [commercialDepositSource] fun actual =>
      .check "Tatsächliche Wertstellung spätestens am nächsten maßgeblichen Geschäftstag" (compare actual last.day != .gt)]

end GermanLegalLean.BGB.PaymentValueAndAvailability
