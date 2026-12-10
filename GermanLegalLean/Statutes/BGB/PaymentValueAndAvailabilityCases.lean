import GermanLegalLean.Statutes.BGB.PaymentValueAndAvailability
import GermanLegalLean.Statutes.BGB.PaymentAccountDebitsAndHolds
import GermanLegalLean.Statutes.BGB.PaymentTransferAmountsCases
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentValueAndAvailabilityCases

open PaymentValueAndAvailability PaymentAccountDebitsAndHolds
open PaymentTransferAmountsCases (domestic dollars mixed recipientAgreement payeeBank)
open PaymentOrderAccessCases (caseData transfer order issuer payer receipt calendar day9 day10 day12)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework account unsettled)
open SmallValuePaymentInstrumentsCases (card)
open Obligations (Datum)

def ctx (target : PaymentTransferContext.Context) : PaymentValueAndAvailability.Context :=
  ⟨recipientAgreement,target.territoryFor recipientAgreement,transfer.payee,.yes⟩

def receiverAccount := {account with scope := recipientAgreement.scope, id := "Zahlungskonto Empfänger",namedHolders := [transfer.payee]}
def receiverCalendar := {calendar with scope := recipientAgreement.scope,serviceProvider := payeeBank}
def countedSaturday := {receiverCalendar with days := receiverCalendar.days.map (fun day : PaymentOrderAccess.BusinessDayFact =>
  if day.day == day10 then {day with maintainsTheOperationalProcessesNecessaryForExecution := .yes} else day)}
def wired : SettlementReceipt := ⟨recipientAgreement.scope,transfer.id,transfer.payee,"Bankkonto der Empfängerbank",
  .creditedTo receiverAccount,dateEvent "Empfängerbank erhält den Betrag auf ihrem Bankkonto" (date 2026 10 9 55000),
  .found 15000,.noneRequired .yes,.yes,.unknown⟩
def wireTerms : Terms := .statutory .yes
def conversionEea := {wired with conversion := .onlyBetween (.other "NOK" .yes) (.other "SEK" .yes) .yes}
def conversionOutside := {wired with conversion := .onlyBetween (.other "USD" .no) .euro .yes}
def withoutAccount := {wired with target := .withoutAccount .yes}
def availability : AvailabilityAct := ⟨transfer.id,transfer.payee,payeeBank,
  dateEvent "Empfänger kann tatsächlich über den Betrag verfügen" (date 2026 10 9 55100),.found 15000,.yes,.unknown,.yes⟩
def credited : CreditValue := ⟨recipientAgreement.scope,transfer.id,receiverAccount.id,
  dateEvent "Bank bucht rückwirkend den Betrag auf dem Kundenkonto" (date 2026 10 12 53300),
  .found day9,.yes,.unknown⟩
def noAccountClause : Terms := .assessed ⟨recipientAgreement.scope,transfer.id,domestic.geographic.component,
  .beneficiaryWithoutAccount,dateEvent "Verfügbarkeit ohne Konto ist für den Zahlungsteil zulässig anders geregelt" (date 2026 10 9 40000),.yes,.unknown⟩
private def mistakenPayee := {dollars with geographic := {dollars.geographic with
  sites := dollars.geographic.sites.map (fun s : PaymentInformationTerritory.ProviderSite =>
    if s.role == PaymentInformationTerritory.Role.payeesProvider then {s with entity := "Fremder EWR-Empfängerdienst"} else s)}}
private def oldRelationship := {recipientAgreement with temporal := .directlyAssigned .no}
private def splitVersion := {ctx domestic with userRelationship := oldRelationship}

def cash : CashDeposit := ⟨recipientAgreement.scope,transfer.id,"Verbraucherin als Einzahlerin für den Empfänger",.yes,receiverAccount,
  dateEvent "Empfängerdienstleister nimmt Bargeld in Kontowährung entgegen" (date 2026 10 9 48000),
  .found 15000,.yes,.yes,.yes,.unknown⟩
def commercial := {cash with depositor := "Kaufmann als Einzahler für den Empfänger",depositorIsConsumerInThisPaymentService := .no}
def actuallyCreditedCash := {credited with booked := dateEvent "Wertstellung der angenommenen Einzahlung" (date 2026 10 9 48100)}
def cashLateValue := {actuallyCreditedCash with actualValueDate := .found day12}
def commercialCash := {availability with available := dateEvent "Kaufmannseinzahlung ist vollständig verfügbar" (date 2026 10 10 57000)}
def commercialValue := {credited with
  booked := dateEvent "Kaufmannseinzahlung ist wertgestellt" (date 2026 10 10 57100)
  actualValueDate := .found day10}

def debit : Debit := ⟨scope,order.id,transfer.id,account,
  dateEvent "Zahlungskonto des Zahlers wird tatsächlich belastet" (date 2026 10 9 61500),
  .found (date 2026 10 9 61500),.yes,.unknown⟩
def debitTooEarly := {debit with actuallyDebited := dateEvent "Belastung erfolgt vor Eingang des Auftrags beim Dienstleister" (date 2026 10 9 61000)}
def actualReceipt : ReceiptAtDebit := .received receipt calendar .unknown
def cardPayment : CardContext := ⟨framework,transfer.id,payer,transfer.payee,card,account,
  dateEvent "Betroffener Empfänger löst die Kartenreservierung aus" (date 2026 10 9 47000),
  .yes,.byOrThroughPayee transfer.payee .yes,.unknown,.unknown⟩
def hold : HeldAmount := ⟨scope,transfer.id,account.id,issuer,
  dateEvent "Anbieter sperrt genau den zugeordneten Geldbetrag" (date 2026 10 9 47100),
  .found 30000,.yes,.unknown,.no⟩
def consent : AmountConsent := ⟨scope,transfer.id,account.id,payer,
  dateEvent "Zahler stimmt der konkreten Sperre über exakt 300 Euro zu" (date 2026 10 9 46900),
  .found 30000,.yes,.yes,.unknown⟩
def exactBill : ExactPaymentNotice := ⟨scope,transfer.id,issuer,
  dateEvent "Konkreter endgültiger Betrag wird dem Anbieter mitgeteilt" (date 2026 10 9 58000),.found 20000,.yes⟩
def trigger : Triggers := ⟨.found (some exactBill),.found (some ⟨caseData,receipt,calendar,.yes⟩)⟩
def released : ReleaseAct := ⟨scope,transfer.id,hold.held.event.name,
  dateEvent "Sperre wird aufgehoben und Zahlung getrennt ordnungsgemäß gebucht" (date 2026 10 9 58005),
  .found 10000,.found 20000,.yes,.yes,.yes,.yes,.unknown⟩

set_option maxRecDepth 28000
set_option maxHeartbeats 112000000

theorem conversion_availability_and_credit_value_date_are_separate_positions :
    (availability.promptlyFulfilled wired (ctx domestic) wireTerms).established ∧
    (availability.promptlyFulfilled conversionEea (ctx domestic) wireTerms).established ∧
    (conversionOutside.availabilityOwed (ctx domestic) wireTerms).established false ∧
    (credited.fulfilled conversionOutside (ctx domestic) wireTerms receiverCalendar).established ∧
    (withoutAccount.availabilityOwed (ctx dollars) wireTerms).established ∧
    (withoutAccount.availabilityOwed (ctx dollars) noAccountClause).established false ∧
    (ctx dollars).noAccountRuleMayDepart.established ∧ (ctx mixed).noAccountRuleMayDepart.established false ∧
    unsettled (ctx mistakenPayee).noAccountRuleMayDepart ∧
    (wired.availabilityOwed splitVersion wireTerms).established false :=
  by decide +kernel

theorem consumer_cash_and_nonconsumer_deposit_use_different_verified_deadlines :
    (cash.consumerFulfilled (ctx domestic) wireTerms availability actuallyCreditedCash .yes (.found day9)).established ∧
    (cash.consumerFulfilled (ctx domestic) wireTerms availability cashLateValue .yes (.found day9)).established false ∧
    unsettled (cash.consumerFulfilled (ctx domestic) wireTerms availability
      {actuallyCreditedCash with actualValueDate := .unknown} .yes (.found day9)) ∧
    (commercial.businessFulfilled (ctx domestic) wireTerms countedSaturday commercialCash commercialValue).established ∧
    ({cash with depositedCurrencyMatchesAccountDenomination := .no}.consumerOwed (ctx domestic) wireTerms).established false ∧
    (ctx dollars).cashRuleExcludedInside.established ∧ (ctx mixed).cashRuleExcludedInside.established false ∧
    (cash.consumerOwed (ctx dollars) wireTerms).established false :=
  by decide +kernel

theorem actual_authorization_of_debit_timing_is_independent_of_interest_value_date :
    (debit.permissibleTiming caseData actualReceipt).established ∧
    (debit.valueDatePermissible caseData).established ∧
    ({debit with valueForInterest := .found (date 2026 10 9 61499)}.valueDatePermissible caseData).established false ∧
    ({debitTooEarly with valueForInterest := .unknown}.premature caseData actualReceipt).established :=
  by decide +kernel

theorem exact_card_hold_consent_and_two_independent_release_triggers :
    (hold.entitled cardPayment consent).established ∧
    (hold.entitled cardPayment {consent with exactlyConsentedAmount := .found 30001}).established false ∧
    (hold.entitled cardPayment {consent with explicitlyAndEffectivelyConsentsToHold := .no}).established false ∧
    ({hold with merelyBasedOnCoverageConfirmation := .yes}.entitled cardPayment consent).established false ∧
    (hold.releaseOwed cardPayment {trigger with orderReceipt := .unknown}).established ∧
    (hold.releaseOwed cardPayment {trigger with notifiedAmount := .found none}).established ∧
    (released.fulfilled hold cardPayment trigger).established ∧
    ({released with amountReleasedMinorUnits := .found 9000}.fulfilled hold cardPayment trigger).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675t-EMPFANG-UND-UMRECHNUNG" "Die Bank des Empfängers erhält Freitag den Geldbetrag. Zeitpunkt der tatsächlichen Verfügbarkeit und des rechtlichen Zinsbeginns werden getrennt geprüft." [
    finding "ohne-umrechnung" [availabilitySource,noConversionSource] "Der Betrag wurde dem konkreten Empfänger ohne erforderliche Umrechnung unverzüglich verfügbar gemacht"
      (availability.promptlyFulfilled wired (ctx domestic) wireTerms),
    finding "ewr-umrechnung" [availabilitySource,conversionSource] "Die festgestellte EWR-Umrechnung zwischen NOK und SEK ist erfasst"
      (availability.promptlyFulfilled conversionEea (ctx domestic) wireTerms),
    finding "drittwaehrung-umrechnung" [availabilitySource] "Die besondere unverzügliche Verfügbarkeitsfolge gilt ungeachtet der konkret erforderlichen Umrechnung USD–EUR"
      (conversionOutside.availabilityOwed (ctx domestic) wireTerms),
    finding "rueckwertstellung" [creditValueSource] "Die nachträgliche Buchung trägt den belegten korrekten Wertstellungstag des Eingangs"
      (credited.fulfilled conversionOutside (ctx domestic) wireTerms receiverCalendar)],
  demo "675t-KONTOLOS-UND-EWR-ABWEICHUNG" "Kein Zahlungskonto des Empfängers und ein konkret zugeordneter EWR-Teil einer USD-Zahlung bestimmen getrennte Rechtspositionen." [
    finding "ohne-konto" [withoutAccountSource] "Unverzügliche Verfügbarmachung ist beim konkreten Empfänger auch ohne Zahlungskonto gesetzlich geschuldet"
      (withoutAccount.availabilityOwed (ctx dollars) wireTerms),
    finding "abdingbarkeit" [noAccountDepartureSource] "Für die bezeichnete Position im EWR-Innenteil besteht eine gesetzliche Abweichungsbefugnis"
      (ctx dollars).noAccountRuleMayDepart,
    finding "konkrete-abrede" [withoutAccountSource,noAccountDepartureSource] "Die konkret zugeordnete gesetzliche Folge verbleibt trotz wirksam abweichender Abrede"
      (withoutAccount.availabilityOwed (ctx dollars) noAccountClause)],
  demo "675t-BAREINZAHLUNG" "Bargeld in Kontowährung wird für dasselbe Empfängerkonto tatsächlich entgegengenommen. Die einzahlende Person bestimmt den Verbraucher- beziehungsweise Nichtverbraucherweg." [
    finding "verbraucher" [consumerDepositSource] "Rechtzeitige Valuta und unverzügliche Verfügbarkeit bei Verbrauchereinzahlung sind belegt"
      (cash.consumerFulfilled (ctx domestic) wireTerms availability actuallyCreditedCash .yes (.found day9)),
    finding "spaete-valuta" [consumerDepositSource] "Eine erst auf Montag gesetzte Valuta hält trotz sofortiger Verfügbarkeit die rechtlich bestimmte Freitagsgrenze ein"
      (cash.consumerFulfilled (ctx domestic) wireTerms availability cashLateValue .yes (.found day9)),
    finding "geschaeftstag" [commercialDepositSource] "Die Einzahlung eines Nichtverbrauchers ist am belegten folgenden Geschäftstag verfügbar und wertgestellt"
      (commercial.businessFulfilled (ctx domestic) wireTerms countedSaturday commercialCash commercialValue),
    finding "nur-eu-innerer-teil" [depositExcludedSource] "Für genau den erfassten EWR-Teil der USD-Zahlung entfällt die Regel zur Bareinzahlung"
      (ctx dollars).cashRuleExcludedInside],
  demo "675t-BELASTUNG-UND-ZUGANG" "Wertstellungszeit und Zeit der Belastung werden gegenüber den relevanten tatsächlichen Ereignissen separat geprüft." [
    finding "wertgleich" [debitValueSource] "Die Wertstellung liegt genau beim Belastungszeitpunkt"
      (debit.valueDatePermissible caseData),
    finding "bereits-zugegangen" [orderFirstSource] "Die konkrete Belastung erfolgt nach dem gesetzlichen allgemeinen Zugang des Auftrags"
      (debit.permissibleTiming caseData actualReceipt),
    finding "zu-frueh" [orderFirstSource] "Konkrete Kontobelastung ist bereits vor dem Eingang bei der Zahlerbank erfolgt und deshalb vorzeitig"
      (debitTooEarly.premature caseData actualReceipt)],
  demo "675t-KARTENSPERRE-UND-FREIGABE" "Ein Pull-Kartengeschäft führt zu nachgewiesener Reservierung und, nach genauem Betrag oder Zugang des Auftrags, zur rechtlich beurteilten Freigabe." [
    finding "erfasst" [holdSource,payeeInitiationSource,consentSource] "Die genau bezifferte Sperre für diese vom Empfänger ausgelöste Kartenzahlung ist gesetzlich berechtigt"
      (hold.entitled cardPayment consent),
    finding "abgleich" [consentSource] "300,01 Euro Zustimmung decken die verlangte genau bestimmte andere Sperrhöhe"
      (hold.entitled cardPayment {consent with exactlyConsentedAmount := .found 30001}),
    finding "konkrete-freigabe" [releaseSource] "Nach Mitteilung des exakten Betrags ist die Sperre ganz beendet, nachdem der restliche Anteil rechtmäßig belastet wurde"
      (released.fulfilled hold cardPayment trigger)]]

def package : Package := ⟨"payment-value-and-availability","Wertstellung, Verfügbarkeit und Kartensperre nach § 675t BGB",cases⟩

end GermanLegalLean.BGB.PaymentValueAndAvailabilityCases
