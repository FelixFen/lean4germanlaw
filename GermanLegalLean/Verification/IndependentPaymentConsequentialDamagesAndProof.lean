import GermanLegalLean.Statutes.BGB.PaymentConsequentialDamages
import GermanLegalLean.Statutes.BGB.PaymentExecutionProof
import GermanLegalLean.Verification.IndependentPaymentExecution

/-! Independent cases for §§ 675z and 676 BGB from the pinned BGB source.
Exercise the amount of a real ancillary loss, the role of the liable actor,
and the technical proof burden before and after a proven agreement. -/

namespace GermanLegalLean.Verification.IndependentPaymentConsequentialDamages

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (context october q ref order payment observed event unresolved)
open IndependentExecutionFixtures
open PaymentConsequentialDamages
open PaymentExecutionRemedies (Dossier)
open PaymentTransferAmounts (ComponentReference)

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def actual (territory := inEeaEuros) : Dossier :=
  ⟨⟨q,territory,recipientBank,.yes⟩,.found 40000,.yes,.unknown,.noLawfulExecutionRefusal .yes,.yes⟩
private def a : ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
private def ownClaim : Claim := ⟨a,"Kosten der ausgefallenen Reservierung aus W73",context,.additionalLoss .yes,.yes,.payerProvider⟩
private def sameDirect := {ownClaim with position := .sameAsExecutionRemedy .yes}
private def onlyUA := {ownClaim with position := .sameAsUnauthorizedPaymentRemedy .yes}
private def defect := observed "Tatsächlicher Ausführungsfehler am fälligen Tag" (october 12 52000)
private def loss : Loss :=
  ⟨ownClaim.lossId,observed "Bindend festgestellter Schaden am nächsten Tag" (october 13 0),
    .executionIssue (.defective defect .yes),.found 1500000,.yes,.unknown,.unknown,.yes⟩
private def rights (debtor : String := ref.serviceProvider) : IndependentBasis :=
  ⟨ownClaim.lossId,ref.user,debtor,"§ 280 Abs. 1 BGB (konkreter getrennter Folgeschaden)",.yes⟩
private def rightsClause : CapAgreement :=
  ⟨a,ref,observed "Genau vereinbarte Haftungsgrenze für gewöhnliche Schäden" (october 5),.found 1250000,.yes,.unknown,.unknown⟩
private def noException : CapExceptions := ⟨.no,.no,.no,.no⟩
private def limited : CapReview := .agreed rightsClause noException
private def noClause : CapReview := .noAgreement .yes
private def callerClaim : LossIdentifierDefense := ⟨ownClaim.lossId,.yes,.noDefectiveUserIdentifier .yes⟩
private def equalAmount (sum : Nat) : Nat → Guard := fun amount => .check "Genau die zugeordnete Schadensposition wird verglichen" (amount == sum)
private def award (cap : CapReview := noClause) (total : Nat := 1500000) (entry : Loss := loss) : Guard :=
  ordinaryAmount ownClaim actual entry rights cap callerClaim (equalAmount total)

theorem a_separate_loss_and_the_two_exhaustive_special_remedies_are_allocated_individually :
    (sameDirect.otherBasisDisplaced actual).established ∧
    (onlyUA.otherBasisDisplaced actual).established ∧
    (ownClaim.otherBasisDisplaced actual).established false ∧
    (ownClaim.additionalPosition actual).established ∧
    (award).established ∧
    (ordinaryAmount sameDirect actual loss rights noClause callerClaim (equalAmount 1500000)).established false :=
  by decide +kernel

theorem a_real_cap_and_each_independent_exception_are_distinct_from_proving_the_loss :
    (award limited 1250000).established ∧
    (award limited 1500000).established false ∧
    (award (.agreed rightsClause {noException with intent := .yes})).established ∧
    (award (.agreed rightsClause {noException with grossNegligence := .yes})).established ∧
    (award (.agreed rightsClause {noException with interestDamage := .yes})).established ∧
    (award (.agreed rightsClause {noException with speciallyAssumedRisk := .yes})).established ∧
    unresolved (award (.agreed rightsClause {noException with interestDamage := .unknown})) ∧
    (award noClause 1500000 {loss with cause := .executionIssue (.latenessOnly .yes)}).established ∧
    (award noClause 1500000 {loss with event := observed loss.event.event.name (october 11 59000)}).established false :=
  by decide +kernel

private def chain : Intermediary :=
  ⟨a,ownClaim.lossId,independentRelay,relayInIre.site,.yes,.yes,.no,.yes⟩
private def nominated := {chain with userSpecifiedThisIntermediary := .yes}
private def foreignChain : PaymentInformationTerritory.Transaction := {inEeaEuros with
  sites := [payerSite,{payeeSite with place := .outsideEea,site := "New York"},relayInIre]}
private def partialContribution (sum : Nat) : LossIdentifierDefense :=
  ⟨ownClaim.lossId,.yes,.wrong ⟨a,order.id,ref.user,.yes,.found sum,.yes⟩⟩

theorem intermediary_nomination_requires_the_essential_cause_and_the_right_component :
    (chain.faultAttributed ownClaim actual loss).established ∧
    (nominated.faultAttributed ownClaim actual loss).established false ∧
    (nominated.nominationException ownClaim actual loss).established ∧
    ({nominated with essentialCauseHere := .no}.faultAttributed ownClaim actual loss).established ∧
    (nominated.substituteAmount ownClaim actual loss (rights independentRelay) (partialContribution 3000) (equalAmount 1497000)).established ∧
    (nominated.substituteAmount ownClaim actual loss rights callerClaim (equalAmount 1500000)).established false ∧
    (attributionTerritoriallyExcluded (actual foreignChain)).established ∧
    (chain.faultAttributed ownClaim (actual foreignChain) loss).established false ∧
    (chain.faultAttributed ownClaim (actual withForeignCurrency) loss).established :=
  by decide +kernel

private def outsideReference : PaymentServiceScope.Reference :=
  {ref with contract := "Anderer Zahlungsdienstevertrag für unabhängiges Sparkonto",serviceProvider := "Eigenständiges Drittinstitut"}
private def otherRelationship : PaymentServiceAgreements.Context :=
  {context with contract := {context.contract with
    ref := outsideReference
    concluded := event "Zahlerin hat anderen Vertrag beim Sparkontoanbieter" (october 4)
    basis := .paymentService ⟨outsideReference,.paymentWithoutCredit,.yes,.yes,.no⟩}}
private def outsider := {ownClaim with relationship := otherRelationship}
private def unclearPosition := {ownClaim with position := .sameAsUnauthorizedPaymentRemedy .no}

private def thirdPartyOrder : PaymentOrderAccess.OrderCase :=
  {q with order.route := .throughInitiation outsideReference.serviceProvider .yes}
private def thirdPartySite : PaymentInformationTerritory.ProviderSite :=
  ⟨payment.id,outsideReference.serviceProvider,"Berlin",.initiatingProvider,.eea,.yes⟩
private def thirdPartyPayment : Dossier :=
  {actual with component := ⟨thirdPartyOrder,{inEeaEuros with sites := inEeaEuros.sites ++ [thirdPartySite]},recipientBank,.yes⟩}
private def forInitiator := {outsider with role := .initiationProvider}

theorem unproved_absence_of_a_cap_cannot_be_turned_into_a_specific_agreement :
    (award).established ∧
    unresolved ((CapReview.noAgreement .no).applies ownClaim actual loss) ∧
    unresolved (award (.noAgreement .no) 1250000) :=
  by decide +kernel

theorem rejection_of_one_special_remedy_does_not_establish_an_independent_loss :
    unresolved (unclearPosition.otherBasisDisplaced actual) ∧
    unresolved (unclearPosition.additionalPosition actual) ∧
    unresolved (ordinaryAmount unclearPosition actual loss rights noClause callerClaim (equalAmount 1500000)) :=
  by decide +kernel

theorem a_distinct_provider_must_actually_have_the_transaction_related_role :
    (ownClaim.additionalPosition actual).established ∧
    (outsider.additionalPosition actual).established false ∧
    (ordinaryAmount outsider actual loss (rights outsideReference.serviceProvider) noClause callerClaim (equalAmount 1500000)).established false ∧
    (forInitiator.additionalPosition actual).established false ∧
    (forInitiator.additionalPosition thirdPartyPayment).established :=
  by decide +kernel

#print axioms a_separate_loss_and_the_two_exhaustive_special_remedies_are_allocated_individually
#print axioms a_real_cap_and_each_independent_exception_are_distinct_from_proving_the_loss
#print axioms intermediary_nomination_requires_the_essential_cause_and_the_right_component
#print axioms unproved_absence_of_a_cap_cannot_be_turned_into_a_specific_agreement
#print axioms rejection_of_one_special_remedy_does_not_establish_an_independent_loss
#print axioms a_distinct_provider_must_actually_have_the_transaction_related_role

end GermanLegalLean.Verification.IndependentPaymentConsequentialDamages

namespace GermanLegalLean.Verification.IndependentPaymentExecutionProof

open GermanLegalLean GermanLegalLean.BGB
open IndependentPaymentOrderAccess (context october q ref order payment observed event unresolved)
open IndependentExecutionFixtures
open PaymentExecutionProof
open PaymentTransferAmounts (ComponentReference)

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def component : PaymentTransferContext.Context := ⟨q,inEeaEuros,recipientBank,.yes⟩
private def neverOccurred := {component with order.payment.movementOccurred := .no}
private def reference : ComponentReference := ⟨ref,payment.id,inEeaEuros.component⟩
private def bankProof : Dispute := ⟨reference,order.id,.payerProvider,context,ref.user,ref.serviceProvider,.yes⟩
private def payeeProof : Dispute := ⟨reference,order.id,.payeeProvider,payeeContext,payment.payee,recipientBank,.yes⟩
private def law : BurdenRule := .statutory .yes
private def recorded := observed "Eigenes Nachweisprotokoll zu W73" (october 9 59000)
private def booking := observed "W73 nachweislich auf dem einschlägigen Konto verbucht" (october 9 59500)
private def technical : TechnicalRecords :=
  ⟨reference,order.id,ref.serviceProvider,recorded,.found (some booking),.yes,.yes,.yes,.yes,.unknown,.unknown⟩
private def disputedBooking := {technical with booking := .found (some (observed recorded.event.name (october 9 59500)))}
private def noDupBooking := {technical with booking := .found none}

private def clause : PaymentTermsMandatory.Clause :=
  ⟨ref,payment.id,"Tatsächlich vereinbarter Verzicht im Geschäftskundenverhältnis",⟨.payment676 none,none,none,.yes⟩,
    .excludingThisNormInWholeOrPart,event "Rechtlich bestätigte Geschäftskundenabrede" (october 3 50000),
    .given .no,.yes,.yes,.lawfullyAssessed .yes⟩
private def phantomParagraph := {clause with target.paragraph := some 4}
private def phantomSentence := {clause with target.sentence := some 2}
private def aliasClause := {clause with agreed.name := context.contract.concluded.name}

theorem disputed_proper_execution_has_three_technical_requirements_without_assuming_completion :
    (bankProof.providerHasBurden neverOccurred law).established ∧
    (payeeProof.providerHasBurden component law).established ∧
    ({payeeProof with provider := ref.serviceProvider}.providerHasBurden component law).established false ∧
    (technical.satisfies bankProof component law).established ∧
    (noDupBooking.satisfies bankProof neverOccurred law).established false ∧
    unresolved ({technical with booking := .unknown}.satisfies bankProof component law) ∧
    ({technical with noRelevantTechnicalDisruption := .no}.satisfies bankProof component law).established false ∧
    (disputedBooking.satisfies bankProof component law).gaps.any (·.evidence == Evidence.disputed) :=
  by decide +kernel

theorem precisely_that_stated_proof_burden_can_be_waived_by_a_nonconsumer :
    (bankProof.providerHasBurden component law).established ∧
    (bankProof.providerHasBurden component (.businessUser clause)).established false ∧
    (bankProof.providerHasBurden component (.businessUser {clause with target.sentence := some 1})).established false ∧
    (bankProof.providerHasBurden component (.businessUser {clause with userRole := .given .yes})).established ∧
    unresolved (bankProof.providerHasBurden component (.businessUser phantomParagraph)) ∧
    unresolved (bankProof.providerHasBurden component (.businessUser phantomSentence)) :=
  by decide +kernel

theorem a_contradictory_date_for_the_same_contract_event_keeps_the_waiver_open :
    (bankProof.providerHasBurden component (.businessUser clause)).established false ∧
    unresolved (bankProof.providerHasBurden component (.businessUser aliasClause)) ∧
    (bankProof.providerHasBurden component (.businessUser aliasClause)).gaps.any (·.evidence == Evidence.disputed) :=
  by decide +kernel

#print axioms disputed_proper_execution_has_three_technical_requirements_without_assuming_completion
#print axioms precisely_that_stated_proof_burden_can_be_waived_by_a_nonconsumer
#print axioms a_contradictory_date_for_the_same_contract_event_keeps_the_waiver_open

end GermanLegalLean.Verification.IndependentPaymentExecutionProof
