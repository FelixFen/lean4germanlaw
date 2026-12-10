import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstruments
import GermanLegalLean.Statutes.BGB.PaymentFrameworkChangeCases

namespace GermanLegalLean.BGB.SmallValuePaymentInstrumentsCases

open SmallValuePaymentInstruments
open PaymentInstrument (Instrument)
open PaymentServiceScope (ElectronicValue)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework account conclusion unsettled)
open PaymentFrameworkChangeCases (change lateChange window)
open PaymentFrameworkChange (OfferForm)
open Obligations (Datum)

def card : Instrument := ⟨⟨scope,"Zahlungsinstrument LI98"⟩,.personalizedInstrument .yes,conclusion.event,.yes,.yes⟩
def capped : Limits := ⟨.found (some 3000),.found none,.found none,.yes,.no,.no⟩
def small : SmallInstrument := ⟨card,capped,.yes⟩
def spending : Limits := ⟨.found none,.found (some 15000),.found none,.no,.no,.no⟩
def storage : Limits := ⟨.found none,.found none,.found (some 15000),.no,.yes,.no⟩
def localCap : Limits := {spending with spendingLimitCents := .found (some 20000),availableOnlyForDomesticPayments := .yes}
def foreignCap : Limits := {localCap with availableOnlyForDomesticPayments := .no}
def onlyLocalBalance : Limits := {storage with highestStoredAmountCents := .found (some 20000),availableOnlyForDomesticPayments := .yes}
def notLimited := {capped with amountPerSinglePaymentCents := .found (some 3001),availableOnlyForDomesticPayments := .yes}
def transaction := "Auftrag über Bargeld-Service V550"
def requestMade := dateEvent "Übermittlung dieses bargeldbezogenen Auftrags" (date 2026 10 21 36000)
private def agreement := dateEvent "Konkrete Kleinbetragsabrede ist getroffen" (date 2026 7 2 36000)
def exam (position : Position) (basis : SmallValuePaymentInstruments.Basis) : Deviation :=
  ⟨card.ref,transaction,position,agreement.event,requestMade.event,.yes,.unknown,basis,.unknown,.unknown⟩

private def cannotPrevent : TechnicalAbility := ⟨card.ref,.yes,.no,.yes,.no⟩
private def cannotBlock : TechnicalAbility := {cannotPrevent with blockedIfRequested := .no,furtherUsePreventable := .yes}
private def bothCan := {cannotPrevent with furtherUsePreventable := .yes}
private def unassignable := {bothCan with useAttributableToAnyPaymentUser := .no}
private def inherentlyUnprovable := {bothCan with cannotProveAuthorizationDueToIntrinsicCharacteristic := .yes}
private def refusal : RefusalContext := ⟨card.ref,transaction,requestMade.event,.yes,.yes⟩
private def attempted := dateEvent "Wirksamkeit des konkret erklärten Auftragswiderrufs ist zu prüfen" (date 2026 10 22 36000)
private def revocation : RevocationAttempt := ⟨card.ref,transaction,attempted.event,scope.user,
  .found (some requestMade.event),.found none,.yes,.unknown,.unknown⟩
private def fromPayee : RevocationAttempt := {revocation with
  transmission := .found none
  payeeConsent := .found (some (dateEvent "Vorherige Zustimmung erreicht den Warenanbieter" (date 2026 10 21 38000)).event)}
private def beforeBoth : RevocationAttempt := {revocation with
  transmission := .found (some (dateEvent "Auftrag wurde erst nach dem Widerruf übermittelt" (date 2026 10 23 36000)).event)}
private def checkRevocation (act : RevocationAttempt) : Deviation :=
  {exam .revocation (.revocation act) with affected := act.attempted}
private def later : AlternativeSchedule := ⟨card.ref,transaction,.found (date 2026 10 29 36000),.yes⟩
private def formChange (offered : PaymentFrameworkChange.Offer) : Deviation :=
  {exam .frameworkOfferForm .amendment with
    caseId := offered.id
    affected := offered.communicated.event}
private def transientChange := {change with form := .unknown}
private def electronic : ElectronicValue := ⟨
  {scope with serviceProvider := "Eigenständiger Emittent EM18",component := "Geldwertverhältnis mit EM18"},
  "elektronischer Wert W11",.electronic,.yes,.yes,.yes,.no,.no,.yes⟩
private def viaWallet : ElectronicAssessment := ⟨scope,electronic,
  .onSmallInstrument {small with limits := onlyLocalBalance} (.found 20000) .yes .no,.yes,.yes⟩
private def exceedsValue : ElectronicAssessment := {viaWallet with
  storage := .onSmallInstrument small (.found 20001) .yes .no}
private def contradictoryStoredValue : ElectronicAssessment := {viaWallet with
  storage := .onSmallInstrument {small with limits := storage} (.found 20000) .yes .no}
private def viaAccount : ElectronicAssessment := ⟨scope,electronic,.paymentAccount account .yes .no,.yes,.yes⟩
private def blockableAccount : ElectronicAssessment := {viaAccount with storage := .paymentAccount account .yes .yes}
private def uncertifiedAccount : ElectronicAssessment := {viaAccount with storage := .paymentAccount account .yes .unknown}

set_option maxRecDepth 20000
set_option maxHeartbeats 65000000

theorem three_qualification_routes_respect_the_exact_domestic_and_per_payment_caps :
    (small.contractCanProvide framework).established ∧
    ({small with limits := notLimited}.contractCanProvide framework).established false ∧
    ({small with limits := spending}.contractCanProvide framework).established ∧
    ({small with limits := localCap}.contractCanProvide framework).established ∧
    ({small with limits := foreignCap}.contractCanProvide framework).established false ∧
    ({small with limits := storage}.contractCanProvide framework).established ∧
    ({small with limits := onlyLocalBalance}.contractCanProvide framework).established ∧
    ({small with limits := {storage with maximumStoredAtAllTimes := .no}}.contractCanProvide framework).established false ∧
    unsettled ({small with limits := {localCap with availableOnlyForDomesticPayments := .unknown}}.qualifies framework) := by decide +kernel

theorem a_small_value_instrument_departs_from_form_but_not_the_actual_notice_cutoff :
    (!(transientChange.admissible framework window).established) ∧
    ((formChange transientChange).offerWithAlternativeForm transientChange small framework window).established ∧
    ((formChange lateChange).offerWithAlternativeForm lateChange small framework window).established false ∧
    ({formChange transientChange with legallyAgreedBeforeTheSpecificOccasion := .no}
      |>.offerWithAlternativeForm transientChange small framework window).established false := by decide +kernel

theorem loss_and_proof_derogations_cannot_remove_a_different_statutory_protection :
    ((exam .providerReportingMeans (.loss cannotPrevent)).permitted small framework .providerReportingMeans).established ∧
    ((exam .userLossNotice (.loss cannotBlock)).permitted small framework .userLossNotice).established ∧
    ((exam .providerReportingMeans (.loss bothCan)).permitted small framework .providerReportingMeans).established false ∧
    ((exam .proofOfExecution (.noAttribution unassignable)).permitted small framework .proofOfExecution).established ∧
    ((exam .bankRefundUnauthorized (.noAttribution inherentlyUnprovable)).permitted small framework .bankRefundUnauthorized).established ∧
    ((exam .payerStrongAuthentication (.noAttribution inherentlyUnprovable)).permitted small framework .payerStrongAuthentication).established false ∧
    unsettled ((exam .proofOfExecution (.noAttribution {bothCan with cannotProveAuthorizationDueToIntrinsicCharacteristic := .unknown}))
      |>.permitted small framework .proofOfExecution) := by decide +kernel

theorem departure_is_bound_to_proven_agreements_already_in_force_and_the_actual_provision :
    let overlapping := exam .payerProtectionAfterReport (.noAttribution inherentlyUnprovable)
    ((overlapping.permitted small framework .payerProtectionAfterReport).established) ∧
    overlapping.basis.source overlapping.forPosition = attributionSource ∧
    (overlapping.permitted {small with instrument.agreement :=
      (dateEvent "Instrument erst später vereinbart" (date 2026 10 22 36000)).event}
      framework .payerProtectionAfterReport).established false ∧
    (overlapping.permitted small {framework with contract.concluded :=
      (dateEvent "Rahmen erst später geschlossen" (date 2026 10 22 36000)).event}
      .payerProtectionAfterReport).established false ∧
    unsettled (overlapping.permitted {small with instrument.agreement := requestMade.event} framework .payerProtectionAfterReport) ∧
    ({overlapping with instrumentAgreementAppliesAtSharedMark := .yes}.permitted
      {small with instrument.agreement := requestMade.event} framework .payerProtectionAfterReport).established :=
  by decide +kernel

theorem refusal_revocation_and_schedule_require_anchor_and_scope :
    ((exam .refusalNotice (.refusal refusal)).permitted small framework .refusalNotice).established ∧
    ((exam .refusalNotice (.refusal {refusal with nonExecutionApparentFromContext := .no}))
      |>.permitted small framework .refusalNotice).established false ∧
    ((checkRevocation revocation).permitted small framework .revocation).established ∧
    ((checkRevocation fromPayee).permitted small framework .revocation).established ∧
    ((checkRevocation beforeBoth).permitted small framework .revocation).established false ∧
    ((exam .executionPeriods (.deadline later)).permitted small framework .executionPeriods).established ∧
    ((exam .executionPeriods (.deadline {later with order := "Anderer Auftrag"})).permitted small framework .executionPeriods).established false :=
  by decide +kernel

theorem still_blockable_money_and_out_of_scope_proof_are_not_part_of_the_liability_exception :
    (viaAccount.excludesLiabilityRules framework .bankRefundUnauthorized).established ∧
    (blockableAccount.excludesLiabilityRules framework .bankRefundUnauthorized).established false ∧
    (viaWallet.excludesLiabilityRules framework .payerStrongAuthentication).established ∧
    (viaWallet.excludesLiabilityRules framework .strongAuthenticationRecourse).established ∧
    (exceedsValue.excludesLiabilityRules framework .payerStrongAuthentication).established false ∧
    unsettled (contradictoryStoredValue.excludesLiabilityRules framework .payerStrongAuthentication) ∧
    (viaAccount.excludesLiabilityRules framework .burdenOfAuthorization).established false ∧
    unsettled (uncertifiedAccount.excludesLiabilityRules framework .bankRefundUnauthorized) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject effect : String) (g : Guard) :
    Branch String := ⟨id,sources,subject,effect,g,none⟩
private def demo (id explanation : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,explanation,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675i-GRENZEN" "Dieselbe Karte ist für unterschiedliche Arten der Betragsbegrenzung modelliert. Die Anhebung auf 200 Euro wird separat an die reine Inlandsverwendung geknüpft." [
    finding "vertrag" [agreementSource,singleSource] card.ref.tool "Der konkrete Vertrag sieht zulässig das Instrument für Einzelzahlungen bis höchstens 30 Euro vor"
      (small.contractCanProvide framework),
    finding "einzel-hoehere-grenze" [singleSource] card.ref.tool "Nur inländische Nutzung erhöht auch die Einzelzahlungsgrenze"
      ({small with limits := notLimited}.qualifies framework),
    finding "ausgaben" [spendingSource] card.ref.tool "Ausgabenobergrenze bis einschließlich 150 Euro qualifiziert das Instrument"
      ({small with limits := spending}.qualifies framework),
    finding "speicher" [storedSource] card.ref.tool "Technisch jederzeit auf höchstens 150 Euro begrenzte Speicherung ist ausreichend"
      ({small with limits := storage}.qualifies framework),
    finding "nur-inland" [spendingSource,domesticSource] card.ref.tool "Das ausschließlich im Inland nutzbare Instrument darf eine Ausgabenobergrenze bis 200 Euro haben"
      ({small with limits := localCap}.qualifies framework),
    finding "auch-ausland" [spendingSource,domesticSource] card.ref.tool "Dasselbe höhere Ausgabenlimit reicht bei nutzbarer Auslandszahlung"
      ({small with limits := foreignCap}.qualifies framework),
    finding "inland-offen" [spendingSource,domesticSource] card.ref.tool "Bei ungeklärter Auslandsnutzung ist allein die höhere Ausgabengrenze ausreichend"
      ({small with limits := {localCap with availableOnlyForDomesticPayments := .unknown}}.qualifies framework)],
  demo "675i-ANGEBOT-FORM" "Eine wirksame Kleinbetragsabrede erlaubt ein formabweichendes Änderungsangebot. Die konkreten vorvertraglichen Zeitangaben bleiben überprüfbar." [
    finding "erleichterte-form" [changeFormSource] change.id "Nachgewiesen rechtzeitig gestelltes Angebot nutzt die zulässige Formerleichterung"
      ((formChange transientChange).offerWithAlternativeForm transientChange small framework window),
    finding "verfehlte-frist" [changeFormSource] change.id "Die Formbefreiung genügt auch beim zu spät bereitgestellten Angebot"
      ((formChange lateChange).offerWithAlternativeForm lateChange small framework window)],
  demo "675i-SPERRE-UND-NACHWEIS" "Fähigkeit zur Sperre, Verhinderung weiterer Nutzung, persönliche Zuordenbarkeit und technische Nachweisgrenze werden unabhängig betrachtet." [
    finding "weitere-nutzung" [lossSource] card.ref.tool "Nicht sicher zu verhindernde weitere Nutzung eröffnet die konkret vereinbarte Ausnahme zur Meldemöglichkeit"
      ((exam .providerReportingMeans (.loss cannotPrevent)).permitted small framework .providerReportingMeans),
    finding "sperrbar-und-vermeidbar" [lossSource] card.ref.tool "Dieselbe Ausnahme gilt auch bei Sperrbarkeit und möglicher Verhinderung weiterer Nutzung"
      ((exam .providerReportingMeans (.loss bothCan)).permitted small framework .providerReportingMeans),
    finding "nicht-zugeordnet" [attributionSource] card.ref.tool "Konkrete Nachweislast zur Ausführung ist bei nachweislich nicht zuordenbarem Instrument abbedungen"
      ((exam .proofOfExecution (.noAttribution unassignable)).permitted small framework .proofOfExecution),
    finding "eigenschaft-des-instruments" [attributionSource] card.ref.tool "Intrinsisch nicht nachweisbare Autorisierung erlaubt die bezeichnete Ausnahme zur Erstattung"
      ((exam .bankRefundUnauthorized (.noAttribution inherentlyUnprovable)).permitted small framework .bankRefundUnauthorized),
    finding "haftung-nach-meldung" [attributionSource] card.ref.tool "Nicht nachweisbare Autorisierung trägt diese vereinbarte Nachmelde-Ausnahme aus Nr. 3"
      ((exam .payerProtectionAfterReport (.noAttribution inherentlyUnprovable)).permitted small framework .payerProtectionAfterReport),
    finding "ausnahme-starke-authentifizierung" [attributionSource] card.ref.tool "Derselbe Grund erlaubt eine Abbedingung von § 675v Abs. 4"
      ((exam .payerStrongAuthentication (.noAttribution inherentlyUnprovable)).permitted small framework .payerStrongAuthentication)],
  demo "675i-KONKRETER-ZAHLUNGSAUFTRAG" "Nichtausführung, Auslösungsweg und anderweitige Ausführungsfrist beziehen sich auf denselben exakt bezeichneten Auftrag." [
    finding "nichtausfuehrung-erkennbar" [refusalSource] transaction "Vereinbarte Ausnahme von Ablehnungsunterrichtung ist bei erkennbarem Ausbleiben der Ausführung zulässig"
      ((exam .refusalNotice (.refusal refusal)).permitted small framework .refusalNotice),
    finding "nichtausfuehrung-nicht-erkennbar" [refusalSource] transaction "Die Abrede unterdrückt Unterrichtung auch ohne erkennbare Nichtausführung"
      ((exam .refusalNotice (.refusal {refusal with nonExecutionApparentFromContext := .no})).permitted small framework .refusalNotice),
    finding "nach-uebermittlung" [revocationSource] transaction "Vereinbarter Ausschluss des Widerrufs ist nach Übermittlung des konkreten Zahlungsauftrags einschlägig"
      ((checkRevocation revocation).permitted small framework .revocation),
    finding "nach-empfaengerzustimmung" [revocationSource] transaction "Vereinbarter Ausschluss des Widerrufs ist nach Zugang der zugeordneten Zustimmung beim Empfänger einschlägig"
      ((checkRevocation fromPayee).permitted small framework .revocation),
    finding "abweichende-frist" [deadlinesSource] transaction "Für den Auftrag wird eine eigenständig rechtlich beurteilte abweichende Ausführungsfrist angewandt"
      ((exam .executionPeriods (.deadline later)).permitted small framework .executionPeriods)],
  demo "675i-EGELD-SPERRE-UND-WERT" "Der Dienstleister des Zahlers kann weder das konkret geprüfte E-Geld-Konto noch das getrennt geprüfte Speicherinstrument sperren." [
    finding "konto" [moneySource,storageSource] account.id "Fehlende Sperrmöglichkeit des Zahlungskontos führt zum gesetzlichen Ausschluss der zugehörigen Haftungsregel"
      (viaAccount.excludesLiabilityRules framework .bankRefundUnauthorized),
    finding "sperrbares-konto" [moneySource] account.id "Ausschluss greift auch für ein nachweislich sperrbares E-Geld-Zahlungskonto"
      (blockableAccount.excludesLiabilityRules framework .bankRefundUnauthorized),
    finding "geldwert-exakt-zweihundert" [moneySource,storageSource] card.ref.tool "Sperrung unmöglich, E-Geld-Wert von genau 200 Euro liegt noch innerhalb der Ausnahme"
      (viaWallet.excludesLiabilityRules framework .strongAuthenticationRecourse),
    finding "hoeherer-wert" [moneySource,storageSource] card.ref.tool "Sperrung unmöglich, E-Geld-Wert von mehr als 200 Euro erfüllt den Instrumentenzweig"
      (exceedsValue.excludesLiabilityRules framework .payerStrongAuthentication),
    finding "widerspruechlicher-speicherwert" [storageSource] card.ref.tool "200 Euro tatsächlich gespeichertes E-Geld passen zur gleichzeitig belegten absoluten Speicherobergrenze von 150 Euro"
      (contradictoryStoredValue.excludesLiabilityRules framework .payerStrongAuthentication)]]

def package : Package := ⟨"small-value-payment-instruments","Kleinbetragsinstrumente und nicht sperrbares E-Geld nach § 675i BGB",cases⟩

end GermanLegalLean.BGB.SmallValuePaymentInstrumentsCases
