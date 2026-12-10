import GermanLegalLean.Statutes.BGB.PaymentInformationCharges

namespace GermanLegalLean.BGB.PaymentInformationCases

open PaymentInformationTerritory
open PaymentInformationRoles
open PaymentInformationCharges
open PaymentServiceScope (Reference Contract PaymentTerms AccountInformation)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

def date (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,second⟩
def observedAt : Moment := date 2026 12 10 1500
def event (id : String) (seconds : Fin 86400) : Occurrence :=
  ⟨id,(date 2026 12 10 seconds).tick?.getD 0,.yes⟩
def unsettled (g : Guard) : Bool := !(g.established || g.established false)

def reference : Reference := ⟨"Rahmen-Zahlungsdienstvertrag R13","Zahlungsnutzer P18","Bank D12","Zahlungsdienst R13-A"⟩
def service : PaymentTerms := ⟨reference,.paymentWithoutCredit,.yes,.yes,.no⟩
def agreement : Contract := ⟨reference,event "Geschäftsbesorgungsvertrag geschlossen" 500,
  observedAt.tick?.getD 0,.yes,.yes,.yes,.paymentService service⟩
def payment := "Zahlungsvorgang V24"
def recipient := "Zahlungsempfänger E10"
def payerSite : ProviderSite := ⟨payment,"Bank D12","Tatsächliche Zahlungsstelle D12-E",.payersProvider,.eea,.yes⟩
def payeeSite : ProviderSite := ⟨payment,"Bank E10","Tatsächliche Zahlungsstelle E10-E",.payeesProvider,.eea,.yes⟩
def intermediary : ProviderSite := ⟨payment,"Abwicklungsstelle Z01","Abwicklung innerhalb des EWR",.intermediateOnly,.eea,.no⟩
def domesticTransaction : Transaction :=
  ⟨reference,payment,"Vertraglich zugeordneter Zahlungsbestandteil",.eea,.euro,[payerSite,payeeSite],.yes,.yes⟩
def cashCaseContext : PaymentInformationTerritory.Context :=
  ⟨agreement,payment,observedAt,.yes,.directlyAssigned .yes,.transaction domesticTransaction,.formed⟩
def ordinary : Inquiry := ⟨cashCaseContext,.ordinary,.eventUnderFramework,.found reference.user,.found recipient,.yes⟩
def forTopic (topic : Topic) (id : String) (recipient : String := reference.user) : Requirement :=
  ⟨reference,id,topic,recipient,false,.yes⟩

def outsideCurrency : Transaction := {domesticTransaction with currency := .other "USD" .no}
def mixed : Transaction := {domesticTransaction with sites := [payerSite,{payeeSite with place := .outsideEea}]}
def purelyExternal : Transaction := {domesticTransaction with
  sites := [{payerSite with place := .outsideEea},{payeeSite with place := .outsideEea},intermediary]
  placeOfComponent := .outsideEea
  currency := .unknown}
def contextFor (t : Transaction) : PaymentInformationTerritory.Context :=
  {cashCaseContext with territory := .transaction t}
def consultationFor (t : Transaction) : Inquiry := {ordinary with ctx := contextFor t}
private def asNewIndividualPayment : Inquiry :=
  let temporal := TimeRegime.underArticle229Section45 (.found (date 2018 1 12)) .yes
    (.thisPayment payment (.found (date 2018 1 13)) .yes)
  {ordinary with ctx := {ordinary.ctx with temporal := temporal}}

private def chargesRule := forTopic (.frameworkPrecontract .feesInterestAndRates) "Entgelte und Wechselkurs"
private def maxFramework := forTopic (.frameworkPrecontract .maximumExecutionTime) "Frist nach Art. 248 § 4"
private def maxBefore := forTopic .beforeExecutionMaximumTime "Frist nach Art. 248 § 6"
private def maxSingle := forTopic (.standAlonePrecontract .maximumExecutionTime) "Frist nach Art. 248 § 13"
private def pullRefund := forTopic (.frameworkPrecontract .pullRefund) "Erstattung beim Einzug"
private def small := forTopic .smallInstrumentBasic "Pflichtinformation zum Kleinbetragsinstrument"
private def postTransfer := forTopic .afterFrameworkDebit "Änderbare laufende Kontoinformation"
private def oralUserChoice : ReferenceEvent := ⟨reference,payment,chargesRule.identifier,
  event "Abgabe der konkreten Vertragserklärung" 450,.precontract,.yes⟩
private def clearlyOnPaper : Presentation := ⟨.officialInEeaStateOfOffer .yes,.paper,.yes,.yes⟩
private def properNotice : Disclosure := ⟨reference,chargesRule.identifier,payment,reference.serviceProvider,
  reference.user,event "Entgelte rechtzeitig auf Papier mitgeteilt" 400,clearlyOnPaper,
    .statutory oralUserChoice .yes .unknown,.yes,.yes,.unknown⟩
private def prospect : Inquiry :=
  let prospective : PaymentInformationTerritory.Context := {ordinary.ctx with
    phase := .prospective (event "Vertragsabschluss wird aktuell angebahnt" 320) .yes
    contract := {ordinary.ctx.contract with conclusionLegallyEstablished := .no}}
  {ordinary with ctx := prospective}
private def proofContest : ProofReview := ⟨reference,chargesRule.identifier,payment,reference.user,.yes⟩

private def initiatorRef := {reference with serviceProvider := "Dienstleister PI9",component := "Eigenständige Zahlungsauslösung"}
private def initiatorSite : ProviderSite := ⟨payment,initiatorRef.serviceProvider,"Handelnde Online-Stelle PI9",.initiatingProvider,.eea,.yes⟩
private def initiatorContext : PaymentInformationTerritory.Context := {
  cashCaseContext with
  contract := {agreement with
    ref := initiatorRef
    basis := .paymentService ⟨initiatorRef,.initiation,.yes,.yes,.no⟩}
  territory := .transaction {domesticTransaction with
    scope := initiatorRef
    sites := [payerSite,payeeSite,initiatorSite]} }
private def initiator : Inquiry := ⟨initiatorContext,.initiating,.standAlone,.found reference.user,.found recipient,.yes⟩
private def initiationIssue : Requirement := ⟨initiatorRef,"Nach der Auslösung",.initiatingOutcome,reference.user,false,.yes⟩
private def activated : ReferenceEvent := ⟨initiatorRef,payment,initiationIssue.identifier,
  event "Dienst löst den konkreten Auftrag aus" 620,.afterInitiation,.yes⟩
private def afterInitiation : Disclosure := ⟨initiatorRef,initiationIssue.identifier,payment,initiatorRef.serviceProvider,
  reference.user,event "Erfolg der Auslösung und Betrag mitgeteilt" 621,clearlyOnPaper,.statutory activated .yes .unknown,.yes,.yes,.unknown⟩
private def unrelatedActivation := {afterInitiation with policy := .statutory {activated with kind := .afterExecution} .yes .unknown}

private def accountRef := {reference with component := "Gesonderter Kontoinformationsdienst"}
private def onlineSummary : AccountInformation := ⟨accountRef,["Anderer Kontoführer P20"],.yes,.yes⟩
private def accounting : Inquiry := ⟨
  {cashCaseContext with
   contract := {agreement with ref := accountRef,basis := .paymentService ⟨accountRef,.accountInformation onlineSummary,.yes,.unknown,.no⟩}
   territory := .noExcludingContext .yes},
  .accountInformation,.framework,.found reference.user,.found recipient,.yes⟩
private def accountIssue : Requirement := ⟨accountRef,"Kosten für die Kontoauskunft",.frameworkPrecontract .feesInterestAndRates,reference.user,false,.yes⟩
private def scheduled : AccountAgreement := ⟨accountRef,accountIssue.identifier,accountRef.serviceProvider,accountRef.user,
  event "Zeit und Form für die Kontoauskunft gesondert vereinbart" 520,.yes,.yes,.yes,.unknown⟩
private def accurateAccount : Disclosure := ⟨accountRef,accountIssue.identifier,payment,accountRef.serviceProvider,accountRef.user,
  event "Vereinbarte Kontoauskunft kommt an" 720,clearlyOnPaper,.accountAgreement scheduled,.yes,.yes,.no⟩
private def wrongAccountAgreement := {accurateAccount with
  policy := .accountAgreement {scheduled with requirement := "Andere Unterrichtung"} }
private def remoteProvided : Disclosure := {properNotice with
  policy := .remoteException {oralUserChoice with
    event := agreement.concluded
    kind := .afterFrameworkConclusion} .yes .yes .unknown
  provided := event "Unterrichtung unverzüglich nach Abschluss" 505}
private def incorrectRemoteProvided : Disclosure := {remoteProvided with
  policy := .remoteException {oralUserChoice with
    event := agreement.concluded
    kind := .afterExecution} .yes .yes .unknown }
private def earlierNamedFrameworkConclusion : Disclosure := {remoteProvided with
  policy := .remoteException {oralUserChoice with
    event := {agreement.concluded with atTime := (event "Anderer Schlusszeitpunkt" 402).atTime}
    kind := .afterFrameworkConclusion} .yes .yes .unknown
  provided := event "Nach vermeintlichem Abschluss, aber vor tatsächlichem Abschluss" 430}
private def smallDocument : Disclosure := {properNotice with
  requirement := small.identifier
  policy := .statutory {oralUserChoice with forRequirement := small.identifier} .yes .unknown}
private def monthly : Disclosure := {properNotice with
  requirement := postTransfer.identifier
  provided := event "Monatliche Mitteilung für diesen Umsatz" 900
  policy := .agreedOtherFrameworkMethod .yes .yes .yes .yes }

private def reducedRequest : ProvidedInformation := ⟨reference,payment,"Zusätzlicher Kontoauszug",
  reference.serviceProvider,reference.user,event "Zusätzlicher Kontoauszug versandt" 930,.yes⟩
private def askedFor : Request := ⟨reference,reducedRequest.item,reference.user,
  event "Kunde verlangt diesen weiteren Kontoauszug" 910,.yes,.unknown⟩
private def moreOften : Reasons := ⟨reference,reducedRequest.item,.yes,.no,.found none⟩
private def individuallyOffered := {moreOften with moreFrequentThanArticle248Requires := .no,goesBeyondArticle248 := .yes}
private def channelReview : CommunicationReview := ⟨reference,reducedRequest.item,"Vertragsportal","Briefpost",.yes,.yes⟩
private def differentMedium := {moreOften with moreFrequentThanArticle248Requires := .no,differentCommunication := .found (some channelReview)}
private def chargeTooLate : Request := {askedFor with requested := event "Kunde fragt erst später" 960}
private def dataCharge : InformationFee := ⟨reference,reducedRequest.item,event "Entgelt für die ausdrücklich verlangte Zusatzinformation vereinbart" 915,
  .yes,.found 80,.found 85,.yes,.yes⟩

private def payeeCharge : OtherRequirement := ⟨reference,payment,"Entgelt des Empfängers für Instrument S12",
  .payeeChargeOrReduction,.payee,recipient,reference.user,.yes,.yes,.yes⟩
private def quotedCharge : OtherNotice := ⟨reference,payment,payeeCharge.identifier,recipient,reference.user,
  event "Volle Gebühr für dieses Instrument mitgeteilt" 680,event "Zahlungsvorgang tatsächlich ausgelöst" 700,
  .initiation,.yes,.yes,.yes,.unknown,.found 145⟩
private def claimedCharge : ClaimedPayerCharge := ⟨reference,payment,payeeCharge.identifier,recipient,.found 145,.yes⟩
private def cashDutyBefore := {payeeCharge with
  topic := .cashWithdrawalBefore
  actor := .cashWithdrawalProvider
  identifier := "Bargeldabhebung vorher"
  actorId := "Eigenständiger Abhebungsdienst B22"}
private def cashDutyAfter := {cashDutyBefore with topic := .cashWithdrawalReceipt,identifier := "Bargeldabhebung Quittung"}
private def cashPrior := {quotedCharge with
  actor := cashDutyBefore.actorId
  forRequirement := cashDutyBefore.identifier
  provided := event "Gebühr vor tatsächlicher Bargeldabhebung mitgeteilt" 710
  referenceTime := event "Bargeld wird tatsächlich abgehoben" 730
  referenceKind := .cashWithdrawal}
private def cashReceipt := {cashPrior with
  forRequirement := cashDutyAfter.identifier
  provided := event "Quittung nach Erhalt des Bargeldes bereitgestellt" 750
  referenceTime := event "Empfang des abgehobenen Bargeldes" 733
  referenceKind := .cashReceived}
private def purportedCashCharge := {claimedCharge with
  forRequirement := cashDutyBefore.identifier
  chargeHolder := cashDutyBefore.actorId}
private def thirdRequirement := {payeeCharge with
  identifier := "Instrumententgelt eines Drittanbieters"
  topic := .thirdPartyCharge
  actor := .thirdPartyWhoCanInitiate
  actorId := "Zahlungsauslösender Dritter R11"}
private def thirdQuote := {quotedCharge with
  forRequirement := thirdRequirement.identifier
  actor := thirdRequirement.actorId}
private def thirdCharge := {claimedCharge with
  forRequirement := thirdRequirement.identifier
  chargeHolder := thirdRequirement.actorId}

set_option maxRecDepth 17500
set_option maxHeartbeats 68000000

theorem ordinary_actual_information_before_the_transaction_does_not_require_a_contract_already_concluded :
    (properNotice.presents chargesRule ordinary).established ∧
    (chargesRule.owed prospect).established ∧
    (properNotice.presents chargesRule prospect).established ∧
    ({properNotice with provided := event "Mitteilung erst nach Erklärung" 451}.presents chargesRule ordinary).established false ∧
    ({properNotice with form.medium := .accessible .yes}.presents chargesRule ordinary).established false ∧
    (proofContest.burdenOnProvider chargesRule ordinary).established ∧
    ({proofContest with properInformationDisputed := .no}.burdenOnProvider chargesRule ordinary).established false :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem different_provider_roles_have_purpose_matched_information_paths :
    (afterInitiation.presents initiationIssue initiator).established ∧
    (unrelatedActivation.presents initiationIssue initiator).established false ∧
    ({afterInitiation with receiver := recipient}.presents initiationIssue initiator).established false ∧
    (accountIssue.owed accounting).established ∧
    (scheduled.admissible accountIssue accounting).established ∧
    (accurateAccount.presents accountIssue accounting).established ∧
    ({accurateAccount with policy := .accountWithoutAgreement .yes .yes}.presents accountIssue accounting).established ∧
    (wrongAccountAgreement.presents accountIssue accounting).established false :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem competing_form_and_remote_rules_are_applied_to_the_identified_occasion :
    ((⟨reference,15,.distance,.yes⟩ : OverlapReview).paymentInformationReplaces ordinary).established ∧
    ((⟨reference,16,.distance,.yes⟩ : OverlapReview).paymentInformationReplaces ordinary).established false ∧
    ((⟨reference,23,.distance,.yes⟩ : OverlapReview).paymentInformationReplaces ordinary).established false ∧
    ((⟨reference,23,.outsideBusinessPremises,.yes⟩ : OverlapReview).paymentInformationReplaces ordinary).established ∧
    (remoteProvided.presents chargesRule ordinary).established ∧
    (incorrectRemoteProvided.presents chargesRule ordinary).established false ∧
    unsettled (earlierNamedFrameworkConclusion.presents chargesRule ordinary) ∧
    (smallDocument.presents small ordinary).established ∧
    (monthly.presents postTransfer ordinary).established ∧
    ({monthly with policy := .agreedOtherFrameworkMethod .yes .yes .no .yes}.presents postTransfer ordinary).established false :=
  by decide +kernel

private def incompleteRecipient : Transaction := {outsideCurrency with
  placeOfComponent := .outsideEea
  sites := [payerSite,{payeeSite with role := .disputed}]}

private def aliasedSite : ProviderSite := {payerSite with role := .payeesProvider,place := .outsideEea}
private def thirdProvider : ProviderSite := {payeeSite with place := .outsideEea}
private def contradictorySites : Transaction := {incompleteRecipient with sites := [payerSite,aliasedSite,thirdProvider]}
private def distinctSites : Transaction := {contradictorySites with
  sites := [payerSite,{aliasedSite with site := "Andere tatsächliche Einrichtung D12"},thirdProvider]}

theorem disputed_roles_and_physically_conflicting_locations_do_not_decide_the_exception :
    unsettled (contextFor incompleteRecipient).thirdStateScope ∧
    unsettled (chargesRule.owed (consultationFor incompleteRecipient)) ∧
    unsettled (contextFor contradictorySites).thirdStateScope ∧
    unsettled contradictorySites.mixedProviders ∧
    (contextFor distinctSites).thirdStateScope.established := by decide +kernel

theorem geography_preserves_ordinary_internal_information_and_refutes_the_exact_exclusions :
    (outsideCurrency.bothInEeaWithOutsideCurrency).established ∧
    (outsideCurrency.mixedProviders).established false ∧
    (mixed.mixedProviders).established ∧
    purelyExternal.noneInEea.established ∧
    (chargesRule.owed (consultationFor purelyExternal)).established false ∧
    (chargesRule.owed (consultationFor {outsideCurrency with placeOfComponent := .outsideEea})).established false ∧
    (chargesRule.owed (consultationFor mixed)).established ∧
    (maxFramework.owed (consultationFor outsideCurrency)).established false ∧
    (maxBefore.owed (consultationFor mixed)).established false ∧
    (maxSingle.owed {consultationFor mixed with mode := .standAlone}).established false ∧
    (pullRefund.owed (consultationFor mixed)).established false ∧
    (pullRefund.owed (consultationFor outsideCurrency)).established ∧
    unsettled (chargesRule.owed (consultationFor {domesticTransaction with payment := "Fremde Zahlung"})) :=
  by
    repeat' apply And.intro
    all_goals decide +kernel

theorem old_relationship_and_new_individual_payment_are_different_transition_questions :
    (TimeRegime.current (.underArticle229Section45 (.found (date 2018 1 13)) .yes .entireRelationship)
      payment observedAt ordinarySource).established ∧
    (TimeRegime.current (.underArticle229Section45 (.found (date 2018 1 12)) .yes .entireRelationship)
      payment observedAt ordinarySource).established false ∧
    (TimeRegime.current (.underArticle229Section45 (.found (date 2018 1 12)) .yes
        (.thisPayment payment (.found (date 2018 1 13)) .yes)) payment observedAt ordinarySource).established ∧
    (TimeRegime.current (.underArticle229Section45 (.found (date 2018 1 12)) .yes
        (.thisPayment payment (.found (date 2018 1 12)) .yes)) payment observedAt ordinarySource).established false :=
  by decide +kernel

theorem fee_waits_for_actual_requested_special_delivery_and_reasonable_actual_costs :
    (dataCharge.allowedFor reducedRequest askedFor moreOften ordinary).established ∧
    (dataCharge.allowedFor reducedRequest askedFor individuallyOffered ordinary).established ∧
    (dataCharge.allowedFor reducedRequest askedFor differentMedium ordinary).established ∧
    (dataCharge.prohibitedFor reducedRequest chargeTooLate moreOften ordinary).established ∧
    ({dataCharge with reasonableForThisService := .no}.allowedFor reducedRequest askedFor moreOften ordinary).established false ∧
    unsettled ({dataCharge with actualCostsCents := .unknown}.allowedFor reducedRequest askedFor moreOften ordinary) :=
  by decide +kernel

theorem full_amount_requires_prior_disclosure_and_cash_receipt_has_a_distinct_rule :
    (claimedCharge.owed quotedCharge payeeCharge cashCaseContext).established ∧
    (claimedCharge.owed {quotedCharge with amountDisclosedCents := .found 130} payeeCharge cashCaseContext).established false ∧
    (claimedCharge.owed {quotedCharge with provided := event "Erst nach Auslösung offenbarte Gebühr" 705} payeeCharge cashCaseContext).established false ∧
    unsettled (claimedCharge.owed {quotedCharge with amountDisclosedCents := .unknown} payeeCharge cashCaseContext) ∧
    (cashPrior.admitted cashDutyBefore cashCaseContext).established ∧
    (cashReceipt.admitted cashDutyAfter cashCaseContext).established ∧
    (purportedCashCharge.priorFullInformation cashPrior cashDutyBefore cashCaseContext).established false ∧
    (thirdCharge.owed thirdQuote thirdRequirement cashCaseContext).established ∧
    (thirdCharge.owed {thirdQuote with provided := event "Drittanbieter informiert zu spät" 701}
      thirdRequirement cashCaseContext).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject effect : String) (g : Guard) : Branch String :=
  ⟨id,sources,subject,effect,g,none⟩
private def demo (id explanation : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,explanation,findings,observedAt.tick?,[],[]⟩
private def info (id : String) (sources : List String) (effect : String) (g : Guard) :=
  finding id sources payment effect g

def cases : List PackageCase := [
  demo "675d-RAHMEN-VORVERTRAG-FORM" "Entgeltinformationen werden vor der Erklärung auf Papier, erst nach ihrer Abgabe oder nur vorübergehend bereitgestellt." [
    info "pflicht" [ordinarySource] "Die Entgeltinformation ist für die konkrete Vertragsanbahnung geschuldet" (chargesRule.owed prospect),
    info "papier" [ordinarySource] "Die tatsächliche Information in Papierform wahrt die Anforderung" (properNotice.presents chargesRule ordinary),
    info "spaet" [ordinarySource] "Information nach Abgabe ist vorvertraglich fristgerecht"
      ({properNotice with provided := event "Mitteilung nach Vertragserklärung" 451}.presents chargesRule ordinary),
    info "dauer" [ordinarySource] "Nur vorübergehend zugängliche Information ist beim Rahmenvertrag formgerecht"
      ({properNotice with form.medium := .accessible .yes}.presents chargesRule ordinary)],
  demo "675d-ABWEICHENDE-INFORMATIONSWEGE" "Geprüft werden eine rechtlich zugelassene Nachholung, die besondere Kleinbetragsunterrichtung und eine tatsächlich eingehaltene monatliche Rahmeninformation." [
    info "fernkommunikation" [ordinarySource] "Die rechtlich ausnahmsweise nachzuholende Information wurde rechtzeitig in der erforderlichen Form bereitgestellt"
      (remoteProvided.presents chargesRule ordinary),
    info "streitiger-vertragsschluss" [ordinarySource] "Die Nachholung nutzt einen Schluss, der beim selben Ereignis von der tatsächlichen Vertragsakte abweicht"
      (earlierNamedFrameworkConclusion.presents chargesRule ordinary),
    info "kleinbetrag" [ordinarySource] "Die für dieses Kleinbetragsinstrument festgestellte Grundinformation ist ordnungsgemäß erteilt"
      (smallDocument.presents small ordinary),
    info "monat" [ordinarySource] "Die zulässig vereinbarte monatliche Unterrichtung mit unveränderter Speicherung erfüllt die Informationspflicht"
      (monthly.presents postTransfer ordinary),
    info "konkurrenz" [ordinarySource] "Die ausdrücklich im Fernabsatz fortgeltende Nr. 16 des Art. 246b § 1 Abs. 1 wird verdrängt"
      ((⟨reference,16,.distance,.yes⟩ : OverlapReview).paymentInformationReplaces ordinary)],
  demo "675d-UEBERGANG-EINZELZAHLUNG" "Das ältere Schuldverhältnis bestand vor dem 13. Januar 2018. Der einzelne Zahlungsvorgang wurde erst an diesem Stichtag abgewickelt." [
    info "altvertrag" [ordinarySource] "Der ältere Vertrag insgesamt unterliegt in der geprüften Frage schon dem neuen Recht"
      (TimeRegime.current (.underArticle229Section45 (.found (date 2018 1 12)) .yes .entireRelationship) payment observedAt ordinarySource),
    info "einzelzahlung" [ordinarySource] "Die ab dem Stichtag abgewickelte Einzelzahlung unterliegt dem neuen Stand"
      (chargesRule.owed asNewIndividualPayment)],
  demo "675d-ZAHLUNGSAUSLOESUNG" "Die Auslösung und die mögliche spätere Ausführung sind verschiedene Zeitpunkte. Die konkret beauftragte Auslösung wurde unverzüglich dem Zahler bestätigt." [
    info "mitteilung" [initiatingSource] "Die mit dem Auslöser verbundene Information erfüllt die konkrete Pflicht" (afterInitiation.presents initiationIssue initiator),
    info "andere-rolle" [initiatingSource] "Dieselbe Ergebnismitteilung an eine hier unzugeordnete Person ist für den Zahler ausreichend"
      ({afterInitiation with receiver := recipient}.presents initiationIssue initiator)],
  demo "675d-KONTOINFORMATION-ABREDE" "Bei einem Kontoinformationsdienst sind Zeit und Form gesondert vereinbart. Ohne diese Abrede bleibt die konkrete Information erforderlich." [
    info "pflicht" [accountSource] "Die gesetzliche Informationspflicht des Kontoauskunftsdienstes besteht" (accountIssue.owed accounting),
    info "abrede" [agreementSource] "Die konkret zugeordnete Form- und Zeitabrede ist eröffnet" (scheduled.admissible accountIssue accounting),
    info "erfuellt" [accountSource,agreementSource] "Die Unterrichtung wurde in der vereinbarten Weise bereitgestellt" (accurateAccount.presents accountIssue accounting),
    info "ohne-abrede" [accountSource] "Ohne Abrede kann die eigenständig beurteilte Information erfüllt werden"
      ({accurateAccount with policy := .accountWithoutAgreement .yes .yes}.presents accountIssue accounting)],
  demo "675d-BEWEISLAST-IM-STREIT" "Die ordnungsgemäße Unterrichtung über eine genau bezeichnete Informationsposition ist streitig." [
    info "beweislast" [burdenSource] "Der Dienstleister trägt die Beweislast für die streitige Unterrichtung" (proofContest.burdenOnProvider chargesRule ordinary),
    info "kein-streit" [burdenSource] "Diese Beweislastregel greift bei feststehendem Fehlen eines Streits"
      ({proofContest with properInformationDisputed := .no}.burdenOnProvider chargesRule ordinary)],
  demo "675d-SONDERENTGELT-INFORMATION" "Ein auf Verlangen bereitgestellter zusätzlicher Kontoauszug wird häufiger, mit zusätzlichem Inhalt oder postalisch statt im vereinbarten Portal erbracht." [
    info "haeufiger" [requestSource,frequencySource,appropriateSource] "Entgeltvereinbarung für häufigere verlangte Information ist zulässig"
      (dataCharge.allowedFor reducedRequest askedFor moreOften ordinary),
    info "umfang" [requestSource,extraSource,appropriateSource] "Entgeltvereinbarung für verlangte Information oberhalb des Pflichtumfangs ist zulässig"
      (dataCharge.allowedFor reducedRequest askedFor individuallyOffered ordinary),
    info "kanal" [requestSource,channelSource,appropriateSource] "Entgeltvereinbarung für das verlangte abweichende Kommunikationsmittel ist zulässig"
      (dataCharge.allowedFor reducedRequest askedFor differentMedium ordinary),
    info "spaetes-verlangen" [requestSource] "Entgeltvereinbarung ist wegen erst nachträglich ausgeübten Verlangens unzulässig"
      (dataCharge.prohibitedFor reducedRequest chargeTooLate moreOften ordinary)],
  demo "675d-ENTGELT-ZAHLUNGSEMPFAENGER" "Vollständige Instrumentengebühr wird vorher, erst danach oder ohne belegten Betrag mitgeteilt." [
    info "pflicht" [othersSource] "Die genau bezeichnete Instrumentengebühr ist zuvor mitzuteilen" (payeeCharge.owed cashCaseContext),
    info "voll" [priorTotalSource] "Zuvor vollständig bekannt gemachte und anderweitig zulässige Gebühr ist vom Zahler geschuldet"
      (claimedCharge.owed quotedCharge payeeCharge cashCaseContext),
    info "zu-spaet" [priorTotalSource] "Auch erst nach Auslösung bekannt gemachtes Instrumentenentgelt ist geschuldet"
      (claimedCharge.owed {quotedCharge with provided := event "Erst nach Auslösung offenbarte Gebühr" 705} payeeCharge cashCaseContext),
    info "kostenbetrag-offen" [priorTotalSource] "Gebühr ist bei unbekannter Höhe der vorherigen Mitteilung geschuldet"
      (claimedCharge.owed {quotedCharge with amountDisclosedCents := .unknown} payeeCharge cashCaseContext)],
  demo "675d-BARGELDABHEBUNG-ZWEI-MITTEILUNGEN" "Unabhängiger Abhebungsdienstleister erteilt Auskunft vor Abhebung und stellt nach Empfang des Bargeldes eine Quittung." [
    info "vorher" [othersSource] "Die Unterrichtung vor der Abhebung ist erfüllt" (cashPrior.admitted cashDutyBefore cashCaseContext),
    info "nachher" [othersSource] "Die Information auf der Quittung nach Empfang des Bargelds ist erfüllt"
      (cashReceipt.admitted cashDutyAfter cashCaseContext)],
  demo "675d-ENTGELT-DRITTER" "Ein konkret bestimmter Dritter teilt vor der Auslösung des Zahlungsvorgangs die volle Höhe seines Entgelts mit." [
    info "drittpflicht" [othersSource] "Der Dritte ist zur Unterrichtung für genau dieses Instrumententgelt verpflichtet"
      (thirdRequirement.owed cashCaseContext),
    info "betrag" [priorTotalSource] "Das vorher vollständig bekanntgemachte und eigenständig zulässige Entgelt ist geschuldet"
      (thirdCharge.owed thirdQuote thirdRequirement cashCaseContext)],
  demo "675d-DRITTSTAATENWAEHRUNG" "Zwei im EWR belegene Zahlungsdienstleister wickeln einen Dollar-Zahlungsvorgang in getrennten Teilen ab." [
    info "währung-und-standorte" [outsideCurrencySource] "Nr. 1 Buchstabe a ist für die zugeordneten Einrichtungen und die Währung erfüllt"
      outsideCurrency.bothInEeaWithOutsideCurrency,
    info "aussen" [outerPartSource] "Der außerhalb des EWR ausgeführte Teil unterliegt der Ausnahme"
      ({outsideCurrency with placeOfComponent := .outsideEea}.outsidePart),
    info "maximalfrist" [speedSource] "Entsprechend bezeichnete Fristeninformation entfällt im inneren Teil"
      (outsideCurrency.insideNamedExclusion .precontractFrameworkMaximumTime),
    info "sonstige-pflicht" [ordinarySource] "Andere Entgeltinformationen bleiben für den inneren Teil geschuldet"
      (chargesRule.owed (consultationFor outsideCurrency))],
  demo "675d-GEMISCHTE-BETEILIGUNG" "Je ein Zahlungsdienstleister ist im und außerhalb des EWR belegen, der untersuchte Zahlungsbestandteil liegt im EWR." [
    info "gemischt" [mixedSource] "Nr. 1 Buchstabe b ist erfüllt" mixed.mixedProviders,
    info "maximalfrist" [speedSource] "Die genau benannte Fristeninformation entfällt im inneren Teil"
      (mixed.insideNamedExclusion .beforeExecutionMaximumTime),
    info "einzug" [refundSource] "Die genau benannte Information über Erstattung beim Einzug entfällt im inneren Teil"
      (mixed.insideNamedExclusion .precontractFrameworkPullRefund),
    info "ausserhalb" [outerPartSource] "Der außerhalb des EWR ausgeführte Teil desselben Zahlungsvorgangs unterliegt der Ausnahme"
      ({mixed with placeOfComponent := .outsideEea}.outsidePart)],
  demo "675d-STREITIGER-DIENSTLEISTERSTANDORT" "Die Akte enthält eine streitige Empfängerrolle oder zwei gegensätzliche geografische Feststellungen über dieselbe Stelle. Eindeutig unterscheidbare Einrichtungen dürfen verschieden belegen sein." [
    info "empfaengerrolle" [outerPartSource,outsideCurrencySource] "Der geprüfte Zahlungsabschnitt wird trotz streitiger Rolle von der Ausnahme erfasst"
      (contextFor incompleteRecipient).thirdStateScope,
    info "selbe-stelle" [outerPartSource,mixedSource] "Derselbe operative Standort stützt trotz widersprechender Lagefeststellung einen Drittstaatenfall"
      (contextFor contradictorySites).thirdStateScope,
    info "verschiedene-stellen" [outerPartSource,mixedSource] "Rechtlich zugeordnete, voneinander verschiedene Einrichtungen und Anbieter tragen den räumlichen Ausnahmebefund"
      (contextFor distinctSites).thirdStateScope],
  demo "675d-OHNE-EWR-VERTRAGSPARTNER" "Zahlungsdienstleister des Zahlers und des Empfängers sind außerhalb des EWR. Nur eine reine Abwicklungsstelle ist im EWR." [
    info "dienstleister" [allOutsideSource] "Kein für den Nutzer vertraglich beteiligter Zahlungsdienstleister ist im EWR belegen"
      purelyExternal.noneInEea,
    info "pflicht" [allOutsideSource,ordinarySource] "Die § 675d-Unterrichtung ist bei diesem Vorgang geschuldet"
      (chargesRule.owed (consultationFor purelyExternal))]]

def package : Package := ⟨"payment-service-information","Zahlungsdienstinformation, Entgelte und Gebietsgrenzen nach § 675d BGB",cases⟩

end GermanLegalLean.BGB.PaymentInformationCases
