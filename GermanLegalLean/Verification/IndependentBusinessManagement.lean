import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.StandardBusinessInformation
import GermanLegalLean.Statutes.BGB.SecuritiesOrderFinality

namespace GermanLegalLean.Verification.IndependentBusinessManagement

open GermanLegalLean
open GermanLegalLean.BGB
open PaidBusinessManagement StandardBusinessInformation SecuritiesOrderFinality
open PerformanceBreach (Occurrence)

set_option maxRecDepth 8000
set_option maxHeartbeats 25000000

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def endPosition : Tick := 110
private def management : Agreement :=
  ⟨⟨"Geschäft M12","Vertragspartnerin N","Geschäftsbesorger B","Rechtsgeschäft für N bearbeiten"⟩,
    .service,event "Annahme der entgeltlichen Geschäftsbesorgung" 38,endPosition,.yes,.yes,.yes⟩
private def rejectionReference : ReferenceReview := ⟨management.ref.id,.rejectionNotice,.noneInScope .yes,.unknown⟩
private def dismissal : Agreement := {
  management with concluded := ⟨"Vermittler lehnt den Antrag ab",38,.no⟩,operativeAsThisBusinessManagementAgreement := .no }
private def instructionInformation : ReferenceReview := ⟨management.ref.id,.information,.noneInScope .yes,.unknown⟩
private def wrongSubtitle : ReferenceReview := {
  instructionInformation with exception := .identified (.payment675 'c') "Abs. 1" .yes .yes }
private def ordinaryTermination : ReferenceReview := {
  rejectionReference with provision := .terminationProtection,obligatedPartyCanTerminateWithoutNotice := .no }

theorem the_conditional_termination_extension_is_assessed_for_the_obligated_party :
    (instructionInformation.corresponds management).established ∧
    (ordinaryTermination.corresponds management).established false ∧
    ({ordinaryTermination with obligatedPartyCanTerminateWithoutNotice := .yes}.corresponds management).established :=
  by decide +kernel

private def approach : MandatePerformance.Message :=
  ⟨⟨management.ref,event "Antrag auf entgeltlichen Dienstvertrag geht zu" 17⟩,
    management.ref.principal,management.ref.agent,management.ref.business,.yes⟩
private def proposedManagement : MandatePerformance.Offer :=
  ⟨management.ref,endPosition,approach,.yes,.yes,.no,.yes⟩
private def coversThisService : MandatePerformance.CoveredService :=
  ⟨"Öffentlich angebotenes Standardgeschäft M12",management.ref,.yes,.no,.yes,.no⟩
private def refusalEvent := event "Der Geschäftsbesorger lehnt diesen Antrag ab" 38
private def refusalNotice : MandatePerformance.Message :=
  ⟨⟨management.ref,event "Konkrete Nachricht der Ablehnung wird empfangen" 43⟩,
    management.ref.agent,management.ref.principal,refusalEvent.name,.yes⟩
private def nonAcceptance : MandatePerformance.NonAcceptance :=
  ⟨proposedManagement,coversThisService,refusalEvent,.yes,⟨some refusalNotice,.yes⟩,.yes⟩
private def precontract : RejectedOfferReview := ⟨nonAcceptance,.service,.yes,.noneInScope .yes,.unknown,.unknown⟩
private def noIndication : RejectedOfferReview := {
  precontract with request.indication := ⟨none,.yes⟩ }
private def gratuitousEvidence : RejectedOfferReview := {
  precontract with request.offer.gratuitous := .yes }

theorem a_concretely_rejected_paid_offer_requires_notice_without_a_concluded_contract :
    (rejectionReference.corresponds management).established ∧
    (rejectionReference.corresponds dismissal).established false ∧
    precontract.mustReportRejection.established ∧
    precontract.reportedPromptly.established ∧
    noIndication.mustReportRejection.established ∧
    noIndication.reportedPromptly.established false ∧
    ({precontract with request.definitiveNonAcceptance := .no}.mustReportRejection).established false :=
  by decide +kernel

theorem the_paid_route_reports_incompatible_gratuitous_evidence_without_blocking_if_missing :
    !gratuitousEvidence.mustReportRejection.established ∧
    !gratuitousEvidence.mustReportRejection.established false ∧
    gratuitousEvidence.mustReportRejection.gaps.any (·.evidence == .disputed) ∧
    ({precontract with request.offer.gratuitous := .unknown}.mustReportRejection).established :=
  by decide +kernel

private def outsideWithUnknownRemainder := {
  instructionInformation with exception := .identified (.payment675 'c') "Abs. 1" .yes .unknown }
private def insideSpecific := {
  instructionInformation with
  exception := .identified (.businessManagement .standardInformation) "Konkret festgestellte Abweichung" .yes .yes }

theorem a_different_subtitle_cannot_displace_and_absence_of_other_rules_must_be_assessed :
    (wrongSubtitle.preempted management).established false ∧
    (wrongSubtitle.corresponds management).established ∧
    !(outsideWithUnknownRemainder.corresponds management).established ∧
    !(outsideWithUnknownRemainder.corresponds management).established false ∧
    (insideSpecific.preempted management).established :=
  by decide +kernel

private def consultation : AdviceCase :=
  ⟨"Gesonderte Empfehlung E3","Ratgebender M","Kundin K","Zusätzlicher Aufwand S9",.recommendation,endPosition,
    event "Empfehlung erteilt" 24,event "Empfehlung umgesetzt" 48,event "Zusatzkosten angefallen" 59,
    .yes,.yes,.yes,.yes,.unknown,.unknown⟩
private def separateGround : ResponsibilityReview :=
  ⟨consultation.id,consultation.adviser,consultation.addressee,consultation.damageId,.contract "Beratungsvertrag A24",.yes⟩

theorem genuine_separate_responsibility_and_exclusion_of_liability_from_advice_alone_coexist :
    consultation.adviceAloneCreatesNoLiability.established ∧
    (separateGround.remainsApplicable consultation).established ∧
    ({separateGround with damage := "Anderer Verlust"}.remainsApplicable consultation).established false :=
  by decide +kernel

private def registration : GameRegistration :=
  ⟨"Anmeldevertrag M3","Anmeldedienst J","Kundin K","Unabhängiger Veranstalter W","Einsendewettbewerb",
    event "Beide einigen sich über Anmeldung" 40,endPosition,.yes,.yes,.yes⟩
private def textFacts : Form.DeclarationFacts :=
  {readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,
   personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}
private def texts : RegistrationDocuments :=
  ⟨registration.contract,registration.serviceProvider,registration.customer,registration.conclusion,textFacts,textFacts,.yes⟩
private def lacksText := {texts with declarationOfCustomer.sufficientlyAccessibleRetention := .no}

theorem game_registration_for_a_third_party_requires_two_correctly_linked_texts :
    registration.textFormRequired.established ∧
    ({registration with externalOperator := registration.serviceProvider}.textFormRequired).established false ∧
    (texts.textFormComplied registration).established ∧
    (lacksText.invalidForMissingTextForm registration .no).established :=
  by decide +kernel

private def services : Review :=
  ⟨"Verwalter S","Regelmäßig ausgeführter Versand von Bescheinigungen",endPosition,
    .offered (event "Der Versand ist öffentlich angeboten" 22) .yes,.yes,.yes⟩
private def fee : PricePosition := ⟨services.provider,services.standardOperation,"Preis für die Erstellung",.fee,.yes⟩
private def postage : PricePosition := {fee with component := "Tatsächlich von der Zustellung betroffene Auslage",kind := .expense}
private def noExceptions : Exceptions := ⟨.found none,.found none⟩
private def setPrice : PriceDetermination :=
  ⟨services.provider,services.standardOperation,fee.component,.fee,
    .judgment (event "Das Gericht hat den Preis bestimmt" 60) .yes,.yes⟩
private def exemption : Exceptions := {noExceptions with determination := .found (some setPrice)}
private def disclosed : Disclosure := ⟨postage.provider,postage.business,postage.component,postage.kind,
  event "Textauskunft zur Auslage bereitgestellt" 71,.addressed textFacts,.found 0,.yes,.yes⟩

private def ephemeralDisclosure : Disclosure := {
  disclosed with distribution := .addressed {textFacts with unchangedReproduction := .no} }

theorem the_price_information_and_its_exemptions_belong_to_the_exact_position :
    (fee.informationOwed services noExceptions).established ∧
    (fee.informationOwed services exemption).established false ∧
    !(postage.informationOwed services exemption).established false ∧
    (disclosed.suffices postage services noExceptions).established ∧
    ({disclosed with informationChargeCents := .found 100}.suffices postage services noExceptions).established false ∧
    (ephemeralDisclosure.suffices postage services noExceptions).established false :=
  by decide +kernel

private def securities : Order :=
  ⟨"System T8","Teilnehmer U","Wertpapierauftrag V7",.claimsToDeliveryOfSecurities "Auslieferungsanspruch A9",
   .otherTransfer,event "Anweisung dem System übermittelt" 49,endPosition,.yes,.yes,.yes,.yes⟩
private def cutoff : SystemCutoff := ⟨securities.system,securities.id,"Konkrete Regel für die Anweisung V7",.found 80,.yes⟩
private def attempt (atTime : Tick) : WithdrawalAttempt :=
  ⟨securities.system,securities.id,securities.participant,event "Widerruf erteilt" atTime,
    .found (event "Widerruf im System wirksam zu prüfen" atTime),.yes,.yes,.unknown⟩

theorem finality_applies_inclusively_and_to_the_right_system_participant_and_transfer :
    ((attempt 80).barred securities cutoff).established ∧
    ((attempt 79).barred securities cutoff).established false ∧
    ((attempt 48).barred securities cutoff).established false ∧
    ((attempt 85).barred securities {cutoff with system := "Anderes System"}).established false ∧
    ((attempt 85).barred {securities with subjectMatter := .other} cutoff).established false ∧
    ({(attempt 85) with participant := "Andere Beteiligte"}.barred securities cutoff).established false :=
  by decide +kernel

#print axioms the_conditional_termination_extension_is_assessed_for_the_obligated_party
#print axioms a_concretely_rejected_paid_offer_requires_notice_without_a_concluded_contract
#print axioms the_paid_route_reports_incompatible_gratuitous_evidence_without_blocking_if_missing
#print axioms a_different_subtitle_cannot_displace_and_absence_of_other_rules_must_be_assessed
#print axioms genuine_separate_responsibility_and_exclusion_of_liability_from_advice_alone_coexist
#print axioms game_registration_for_a_third_party_requires_two_correctly_linked_texts
#print axioms the_price_information_and_its_exemptions_belong_to_the_exact_position
#print axioms finality_applies_inclusively_and_to_the_right_system_participant_and_transfer

end GermanLegalLean.Verification.IndependentBusinessManagement
