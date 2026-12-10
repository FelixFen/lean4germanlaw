import GermanLegalLean.Statutes.BGB.PaymentServiceScope

/-!
Unabhängige Gegenproben zu § 675c BGB mit den im Paket gespeicherten Fassungen von BGB,
ZAG und KWG. Die synthetischen Akten variieren jeweils die Zuordnung einer Leistung,
die zeitliche Lage oder die Voraussetzungen einer gesetzlichen Verweisung.
-/

namespace GermanLegalLean.Verification.IndependentPaymentServiceScope

open GermanLegalLean
open GermanLegalLean.BGB
open PaymentServiceScope
open PerformanceBreach (Occurrence)

set_option maxRecDepth 8500
set_option maxHeartbeats 30000000

private def event (name : String) (position : Tick) : Occurrence := ⟨name,position,.yes⟩
private def checkedAt : Tick := 120
private def ref : Reference := ⟨"Zahlungsdienst P","Zahlungsnutzerin N","Unternehmen U","Zahlungslauf L"⟩
private def terms : PaymentTerms := ⟨ref,.moneyRemittance,.yes,.yes,.no⟩
private def transmitted : Contract := ⟨ref,event "Vertrag über die Ausführung geschlossen" 60,checkedAt,.yes,.yes,.yes,.paymentService terms⟩
private def info := {ref with component := "Eigenständiger Online-Kontobericht"}
private def external : AccountInformation := ⟨info,["Anderer kontoführender Dienst A"],.yes,.yes⟩
private def accountTerms : PaymentTerms := ⟨info,.accountInformation external,.yes,.yes,.no⟩
private def report : Contract := {transmitted with ref := info,basis := .paymentService accountTerms}
private def otherAccountEvidence : AccountInformation := {external with scope := ref}
private def accountBasedOnOtherFile : PaymentTerms := {accountTerms with services := .accountInformation otherAccountEvidence}
private def unrelatedReport : Contract := {report with basis := .paymentService accountBasedOnOtherFile}
private def ordinaryReference : PaymentServiceScope.ReferenceReview := ⟨ref,.surrender,.noneInScope .yes⟩
private def informationReference : PaymentServiceScope.ReferenceReview := ⟨info,.information,.noneInScope .yes⟩
private def unclassifiedPrivateContract : PaymentTerms := {
  accountTerms with correspondingBusinessManagementContract := .unknown }
private def independentlyAgreedReport : Contract := {report with basis := .paymentService unclassifiedPrivateContract}

theorem the_actual_account_information_contract_is_kept_separate_from_another_service :
    report.accountInformation.established ∧
    (report.subtitleApplies .accountInformationNotice).established ∧
    (report.subtitleApplies .informationBurden).established ∧
    report.accountExcludedFromRemainder.established ∧
    (report.subtitleApplies .remainingPaymentSubtitle).established false ∧
    (informationReference.corresponds report).established false ∧
    !unrelatedReport.accountInformation.established ∧
    !unrelatedReport.accountInformation.established false ∧
    (transmitted.subtitleApplies .remainingPaymentSubtitle).established ∧
    (ordinaryReference.corresponds transmitted).established :=
  by decide +kernel

theorem account_information_exceptions_do_not_need_a_separate_mandate_law_classification :
    (external.qualifies info).established ∧
    independentlyAgreedReport.conclusionLegallyEstablished = .yes ∧
    independentlyAgreedReport.reviewedComponentIsIdentified = .yes ∧
    (independentlyAgreedReport.subtitleApplies .accountInformationNotice).established ∧
    (independentlyAgreedReport.subtitleApplies .informationBurden).established ∧
    independentlyAgreedReport.accountExcludedFromRemainder.established ∧
    (independentlyAgreedReport.subtitleApplies .remainingPaymentSubtitle).established false :=
  by decide +kernel

private def sameProviderDifferentLegalAssessment : Contract := {
  transmitted with basis := .paymentService {terms with correspondingBusinessManagementContract := .unknown} }
private def unprovedCivilAgreement : Contract := {
  sameProviderDifferentLegalAssessment with
  concluded.established := .unknown
  conclusionLegallyEstablished := .unknown }
private def creditInstitution : CrrProvider := ⟨ref,.yes,.yes,.yes⟩

theorem provider_and_definition_checks_stay_available_while_mandate_classification_is_open :
    (creditInstitution.qualifies transmitted).established ∧
    (creditInstitution.qualifies sameProviderDifferentLegalAssessment).established ∧
    (creditInstitution.qualifies unprovedCivilAgreement).established ∧
    !(ordinaryReference.corresponds unprovedCivilAgreement).established ∧
    (sameProviderDifferentLegalAssessment.definitionsApply .bankingAct).established ∧
    !(ordinaryReference.corresponds sameProviderDifferentLegalAssessment).established ∧
    !(ordinaryReference.corresponds sameProviderDifferentLegalAssessment).established false ∧
    (transmitted.definitionsApply .bankingAct).established ∧
    ({creditInstitution with scope := info}.qualifies transmitted).established false :=
  by decide +kernel

private def storedScope : Reference := ⟨ref.contract,ref.user,ref.serviceProvider,"Ausgabe des Werts G"⟩
private def storedValue : ElectronicValue :=
  ⟨storedScope,"Gegen Rechtsanspruch ausgegebener Wert G",.electronic,.yes,.yes,.yes,.no,.no,.yes⟩
private def storedContract : Contract := {
  transmitted with ref := storedScope,basis := .electronicMoney storedValue }
private def linkedRestrictedInstrument : Contract := {
  storedContract with basis := .electronicMoney {storedValue with usesExcludedInstrumentUnderSection2No10 := .yes} }
private def linkedOnlyTelecom : Contract := {
  storedContract with basis := .electronicMoney {storedValue with usedOnlyForTransactionsUnderSection2No11 := .yes} }
private def unboundInstrumentEvidence : Contract := {
  storedContract with basis := .electronicMoney {storedValue with scope := ref, usesExcludedInstrumentUnderSection2No10 := .yes} }
private def uncertainIndividualInstrument : Contract := {
  storedContract with basis := .electronicMoney {storedValue with usesExcludedInstrumentUnderSection2No10 := .unknown} }

theorem the_exact_value_and_its_two_disclosed_exemptions_are_checked_separately :
    storedContract.electronicMoney.established ∧
    (storedContract.subtitleApplies .remainingPaymentSubtitle).established ∧
    linkedRestrictedInstrument.electronicMoney.established false ∧
    linkedOnlyTelecom.electronicMoney.established false ∧
    !unboundInstrumentEvidence.electronicMoney.established ∧
    !unboundInstrumentEvidence.electronicMoney.established false ∧
    !uncertainIndividualInstrument.electronicMoney.established ∧
    !uncertainIndividualInstrument.electronicMoney.established false :=
  by decide +kernel

private def application : MandatePerformance.Ref := ⟨ref.contract,ref.user,ref.serviceProvider,ref.component⟩
private def message : MandatePerformance.Message := ⟨⟨application,event "Zahlungsdienst wirksam beantragt" 30⟩,
  ref.user,ref.serviceProvider,ref.component,.yes⟩
private def proposal : MandatePerformance.Offer := ⟨application,checkedAt,message,.yes,.yes,.no,.yes⟩
private def refusal := event "Bezeichneter Antrag wird endgültig nicht angenommen" 42
private def communication : MandatePerformance.Message :=
  ⟨⟨application,event "Konkrete Ablehnung wird dem Nutzer mitgeteilt" 44⟩,ref.serviceProvider,ref.user,refusal.name,.yes⟩
private def decision : MandatePerformance.NonAcceptance :=
  ⟨proposal,⟨"Anbietendes Institut",application,.yes,.yes,.no,.no⟩,refusal,.yes,⟨some communication,.yes⟩,.yes⟩
private def rejected : RejectedServiceOffer := ⟨ref,terms,decision,.noneInScope .yes,.unknown,.unknown⟩
private def unrelatedRejection : RejectedServiceOffer := {
  rejected with request.coverage.ref.business := "Andere Geschäftskategorie" }
private def refusedButNotCommunicated : RejectedServiceOffer := {
  rejected with request.indication := ⟨none,.yes⟩ }
private def specialPayment : PaymentServiceScope.ReferenceReview := {
  ordinaryReference with special := .identified (.payment675 'f') "Konkret vorgegebene Reichweite" .yes .yes }
private def wrongSubtitle : PaymentServiceScope.ReferenceReview := {
  ordinaryReference with special := .identified (.businessManagement .standardInformation) "Satz 1" .yes .yes }
private def nonReferencedProtection : PaymentServiceScope.ReferenceReview := {
  ordinaryReference with provision := .terminationProtection }

theorem actual_precontractual_non_acceptance_is_checked_without_assuming_a_concluded_payment_contract :
    rejected.mustReportRejection.established ∧ rejected.reportedPromptly.established ∧
    unrelatedRejection.mustReportRejection.established false ∧
    refusedButNotCommunicated.mustReportRejection.established ∧
    refusedButNotCommunicated.reportedPromptly.established false :=
  by decide +kernel

theorem priority_is_restricted_to_the_named_subtitle_and_explicit_reference :
    (specialPayment.preempted transmitted).established ∧
    (wrongSubtitle.preempted transmitted).established false ∧
    (wrongSubtitle.corresponds transmitted).established ∧
    (nonReferencedProtection.corresponds transmitted).established false :=
  by decide +kernel

#print axioms the_actual_account_information_contract_is_kept_separate_from_another_service
#print axioms account_information_exceptions_do_not_need_a_separate_mandate_law_classification
#print axioms provider_and_definition_checks_stay_available_while_mandate_classification_is_open
#print axioms the_exact_value_and_its_two_disclosed_exemptions_are_checked_separately
#print axioms actual_precontractual_non_acceptance_is_checked_without_assuming_a_concluded_payment_contract
#print axioms priority_is_restricted_to_the_named_subtitle_and_explicit_reference

end GermanLegalLean.Verification.IndependentPaymentServiceScope
