import GermanLegalLean.Statutes.BGB.PaymentTransferAmounts
import GermanLegalLean.Statutes.BGB.PaymentOrderAccessCases

namespace GermanLegalLean.BGB.PaymentTransferAmountsCases

open PaymentTransferAmounts
open PaymentOrderAccessCases (caseData transfer order issuer payer)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework unsettled)
open PaymentInformationTerritory (ProviderSite)

def payeeBank := "Nordbank Empfänger N-616"
def intermediary := "Zwischenbank X-40"
def component := "Abwicklungsteil dieser Zahlung E-615"
def payerSite : ProviderSite := ⟨transfer.id,issuer,"Frankfurt",.payersProvider,.eea,.yes⟩
def payeeSite : ProviderSite := ⟨transfer.id,payeeBank,"Oslo",.payeesProvider,.eea,.yes⟩
def transitSite : ProviderSite := ⟨transfer.id,intermediary,"Zürich",.intermediateOnly,.outsideEea,.no⟩
def paymentArea : PaymentInformationTerritory.Transaction :=
  ⟨scope,transfer.id,component,.eea,.euro,[payerSite,payeeSite,transitSite],.yes,.yes⟩
def domestic : PaymentTransferContext.Context := ⟨caseData,paymentArea,payeeBank,.yes⟩
def otherEeaCurrency : PaymentTransferContext.Context := {domestic with
  geographic := {paymentArea with currency := .other "NOK" .yes}}
def dollars : PaymentTransferContext.Context := {domestic with
  geographic := {paymentArea with currency := .other "USD" .no}}
def mixed : PaymentTransferContext.Context := {domestic with
  geographic := {paymentArea with sites := [payerSite,{payeeSite with place := .outsideEea},transitSite]}}
def outside : PaymentTransferContext.Context := {mixed with
  geographic := {mixed.geographic with placeOfComponent := .outsideEea}}
def subject : ComponentReference := ⟨scope,transfer.id,component⟩

def recipientAgreement : PaymentServiceAgreements.Context :=
  let ref := {scope with
    contract := "Eigenes Empfängerverhältnis 552"
    user := transfer.payee
    serviceProvider := payeeBank
    component := "Eigenes Zahlungsdienstverhältnis der Empfängerin"}
  {framework with
    contract := {framework.contract with
      ref := ref
      basis := .paymentService ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
      concluded := (dateEvent "Eigenständiger Empfängervertrag" (date 2026 10 8 35000)).event}
    role := .payee}

private def outgoing : Transfer := ⟨subject,issuer,payerSite.site,.payerProvider,payeeBank,
  dateEvent "Zahlerbank erteilt die konkrete Weiterleitung" (date 2026 10 12 34000),
  .found 10000,.found 10000,.yes,.yes,.no,.unknown⟩
private def intermediaryOutgoing := {outgoing with
  sender := intermediary
  site := transitSite.site
  role := .intermediary
  exactTransmitted := dateEvent "Durchleitende Zwischenbank übermittelt Teil dieses Auftrags" (date 2026 10 12 34300)}
private def truncated := {intermediaryOutgoing with forwardedMinorUnits := .found 9790}
private def deduction : FeeDeduction := {
  subject := subject
  payeeRelationship := recipientAgreement
  agreement := dateEvent "Empfängerin vereinbart Abzug nur ihres zurechenbaren Entgelts" (date 2026 10 8 40000)
  received := dateEvent "Übermitteltes Geld erreicht den Zahlungsdienstleister der Empfängerin" (date 2026 10 12 35300)
  retained := dateEvent "Eigener vereinbarter Entgeltabzug erfolgt" (date 2026 10 12 35800)
  credited := dateEvent "Buchung beim Kunden erfolgt nach dem Entgeltabzug" (date 2026 10 12 36000)
  receivedMinorUnits := .found 9800
  chargeMinorUnits := .found 250
  creditedMinorUnits := .found 9550
  chargeActuallyOwedToThisProvider := .yes
  deductionSpecificallyAgreedWithPayee := .yes
  sameAmountBasis := .yes}
private def standard : RecipientRegime := .statutory .yes
private def disclosure : RecipientDisclosure := ⟨subject,payeeBank,transfer.payee,
  dateEvent "Die Rahmenunterrichtung erreicht den bezeichneten Zahlungsempfänger" (date 2026 10 12 36500),
  .frameworkPayment,.found 10000,.found 10000,.found 250,.yes,.yes,.unknown,.yes⟩
private def discloseReceivedAmount := {disclosure with grossReported := .found 9800}
private def aliasDisclosure := {disclosure with
  received := dateEvent deduction.retained.event.name (date 2026 10 12 36500)}
private def earlierDeduction := {deduction with
  received := dateEvent "Zurechnung als angeblicher Auftragseingang vor seiner Erteilung" (date 2026 10 8 46000)
  retained := dateEvent "Entgeltabzug vor späterem Auftrag" (date 2026 10 8 47000)
  credited := dateEvent "Gutschrift vor späterem Auftrag" (date 2026 10 8 48000)}
private def specialTerms : RecipientRegime := .assessment ⟨subject,recipientAgreement.scope,.priorDeduction,
  dateEvent "Vereinbarung zur betreffenden Abzugsposition" (date 2026 10 9 35000),.yes,.unknown⟩
private def charge : Charge := ⟨subject,.payee,payeeBank,transfer.payee,
  dateEvent "Eigene Bank erhebt ihr zugeordnetes Entgelt" (date 2026 10 12 36200),.yes⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 88000000

theorem payment_provider_and_transit_are_bound_and_comparison_depends_on_common_basis :
    (outgoing.fullAmountArranged domestic .statutoryDefault).established ∧
    (intermediaryOutgoing.fullAmountArranged domestic .statutoryDefault).established ∧
    (truncated.fullAmountArranged domestic .statutoryDefault).established false ∧
    unsettled ({truncated with onSameAmountBasis := .unknown}.fullAmountArranged domestic .statutoryDefault) :=
  by decide +kernel

theorem territory_exception_does_not_equate_own_fee_allocation_with_a_transit_site :
    (transferExcluded dollars).established ∧ (recipientTermsMayDepart mixed).established ∧
    (outgoing.fullTransferOwed dollars .statutoryDefault).established false ∧
    (charge.borneByOwnUser dollars).established ∧ (charge.borneByOwnUser mixed).established false ∧
    ({charge with leviedBy := intermediary}.borneByOwnUser domestic).established false ∧
    (transferExcluded outside).established false ∧ unsettled (outgoing.fullTransferOwed outside .undetermined) :=
  by decide +kernel

theorem own_fee_needs_assent_and_post_order_funds_while_original_gross_must_be_disclosed :
    (deduction.allowed domestic standard).established ∧
    ({deduction with deductionSpecificallyAgreedWithPayee := .no}.allowed domestic standard).established false ∧
    (earlierDeduction.allowed domestic standard).established false ∧
    (deduction.allowed domestic specialTerms).established ∧
    (deduction.allowed mixed specialTerms).established false ∧
    (disclosure.fulfilled deduction domestic standard standard).established ∧
    (discloseReceivedAmount.fulfilled deduction domestic standard standard).established false ∧
    unsettled (aliasDisclosure.fulfilled deduction domestic standard standard) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675q-UEBERMITTLUNG-UND-EINHEIT" "Zahlerdienstleister und tatsächlich beteiligte Zwischenbank übertragen Beträge auf demselben Übermittlungsweg." [
    finding "zahlerdienstleister" [transmissionSource] "Der Betrag wird vom zuständigen Zahlerdienstleister ungekürzt weitergeleitet"
      (outgoing.fullAmountArranged domestic .statutoryDefault),
    finding "zwischenbank" [transmissionSource] "Auch die einschlägige Zwischenbank übermittelt den vollständigen Betrag"
      (intermediaryOutgoing.fullAmountArranged domestic .statutoryDefault),
    finding "verkuerzt" [transmissionSource] "Die Übermittlung von vergleichbaren 97,90 statt 100 Einheiten ist ungekürzt"
      (truncated.fullAmountArranged domestic .statutoryDefault),
    finding "verschiedene-einheiten" [transmissionSource] "Die zwei Zahlen belegen den vollständigen Betrag ohne gemeinsame Vergleichsbasis"
      ({truncated with onSameAmountBasis := .unknown}.fullAmountArranged domestic .statutoryDefault)],
  demo "675q-ABZUG-UND-ORIGINALBETRAG" "Der empfangene Betrag von 98 Einheiten weicht wegen einer vorgelagerten Teilkürzung vom ursprünglichen Betrag 100 ab. Die eigene Gebühr dieser Bank beträgt 2,50." [
    finding "abrede" [deductionSource] "Der konkret zugeordnete eigene Entgeltabzug vor Gutschrift wurde wirksam vereinbart"
      (deduction.allowed domestic standard),
    finding "vor-auftrag" [deductionSource] "Ein vom Auftrag erst später erfasster Geldeingang darf für diese Zahlung abgezogen werden"
      (earlierDeduction.allowed domestic standard),
    finding "vollstaendiger-betrag" [separateSource] "Der ursprüngliche Zahlungsbetrag von 100 und das eigene Entgelt von 2,50 sind getrennt ausgewiesen"
      (disclosure.fulfilled deduction domestic standard standard),
    finding "weitergereichtes-brutto" [separateSource] "Der vorgelagert auf 98 gekürzte Eingang darf im Ausweis den vollständigen ursprünglichen Zahlungsbetrag ersetzen"
      (discloseReceivedAmount.fulfilled deduction domestic standard standard)],
  demo "675q-EWR-TEIL-UND-ENTGELT" "Drittstaatenwährung, ein eigener Empfängerdienstleister außerhalb EWR und die pure Schweizer Zwischenbank haben unterschiedliche rechtliche Rollen." [
    finding "drittstaatenwaehrung" [excludedSource] "§ 675q Abs. 1 tritt für den bezeichneten EWR-Innenteil der Drittstaatenwährungszahlung zurück"
      (transferExcluded dollars),
    finding "gemischt-dispositiv" [deviationSource] "Für genau den EWR-Innenteil der gemischten Zahlung ist Abweichung von Absatz 2 zulässig"
      (recipientTermsMayDepart mixed),
    finding "eigenes-entgelt" [ownChargesSource] "Trotz Drittstaatenwährung beruht die getrennte Belastung auf der Belegenheit beider Enddienstleister im EWR"
      (charge.borneByOwnUser dollars),
    finding "anderes-entgelt" [ownChargesSource] "Die pure Zwischenbank gilt als eigener Anbieter für die Entgeltbelastung des Empfängers"
      ({charge with leviedBy := intermediary}.borneByOwnUser domestic),
    finding "aussenteil" [transmissionSource,excludedSource] "Für den Außenteil ist die Frage der Übermittlungspflicht abschließend geklärt"
      (outgoing.fullTransferOwed outside .undetermined)]]

def package : Package := ⟨"payment-transfer-amounts","Übermittlung, Entgeltabzug und getrennte Entgelttragung nach § 675q BGB",cases⟩

end GermanLegalLean.BGB.PaymentTransferAmountsCases
