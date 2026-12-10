import GermanLegalLean.Statutes.BGB.TreatmentInformation
import GermanLegalLean.Statutes.BGB.TreatmentConsent

namespace GermanLegalLean.BGB.IndependentTreatmentContracts

open TreatmentContracts TreatmentInformation TreatmentConsent
open AdultCarePatientDirectives (Directive DirectiveRecord Direction Revocation)
open KinshipAndParentage (Event)

private def ref : TreatmentRef := ⟨"Besondere Abrede P19","Dr. Mira Berger","Cem Roth","Ambulante Behandlung K77"⟩
private def contract : TreatmentContract := ⟨ref,100,Event.known 9,.yes,.yes,.yes⟩
private def position : MeasureRef := ⟨ref,"Eingriff P5"⟩
private def event (id topic actor recipient : String) (t : Tick) : TreatmentEvent :=
  ⟨ref,id,topic,actor,recipient,Event.known t⟩

private def treatment : StandardReview :=
  ⟨position,event "Durchführung P5" position.measure "Dr. Cora Bauer" ref.patient 49,"Dr. Cora Bauer",.yes,
    some 49,.yes,.yes,.statutory .yes⟩

private def costFee : AgreedFee := ⟨position,some 27000,.yes,.determined 18000 ["Dritter K20"] .yes⟩

private def good (g : Guard) : Bool := g.established
private def bad (g : Guard) : Bool := g.established false
private def unresolved (g : Guard) : Bool := !good g && !bad g

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000

theorem the_treatment_promise_fee_allocation_and_current_standard_are_separate :
    let obligation := Promise.mk position .yes
    let complete := {costFee with allocation := .determined 27000 ["Dritter K20"] .yes}
    let unresolvedInsurer := {costFee with allocation := .determined 18000 ["Dritter K20"] .unknown}
    let laterStandard := {treatment with professionalStandardAtPerformance := some 57}
    let replacement := {treatment with agreement := .agreed "Qualifizierte Abrede S8" .yes .yes}
    let service : SupplementaryReview := ⟨ref,"Vergütung nach Leistung","§ 614 BGB",.nonEmploymentService,.yes⟩
    good (obligation.owed contract) ∧ costFee.patientCents contract = some 9000 ∧
    complete.patientCents contract = some 0 ∧ bad (complete.patientOwes contract) ∧
    unresolved (unresolvedInsurer.patientOwes contract) ∧ good (treatment.statutoryMet contract) ∧
    unresolved (laterStandard.statutoryMet contract) ∧ good (replacement.agreedMet contract) ∧
    bad (replacement.statutoryApplies contract) ∧ good (service.applies contract) ∧
    bad ({service with kind := .employmentWithin622}.applies contract) ∧
    bad ({service with noControllingTreatmentRule := .no}.applies contract) := by decide

private def errorKey : InformationKey := ⟨ref,.possibleError,"Ereignisverdacht F21",45⟩
private def errorInformation : ErrorInformation := ⟨errorKey,.yes,.yes,.no,⟨errorKey,.noneAfterReview .yes,.yes⟩,
  event "Information E20" errorKey.occasion ref.provider ref.patient 46,.yes,.yes⟩
private def formerSpouse : PersonRole := .relative "Lena Berger" .spouseOrFormerSpouse .yes
private def caseUse : EvidentiaryUse := ⟨ref,"Strafverfahren S67",errorInformation.disclosure.id,80,.criminal,.yes,
  formerSpouse,formerSpouse,.yes,.no,none⟩
private def assentToUse (person : String) : TreatmentEvent :=
  event "Verwendungserklärung S67" (caseUse.proceeding ++ " · " ++ caseUse.informationId) person caseUse.proceeding 65

theorem recognizable_circumstances_and_actually_established_error_have_separate_consequences :
    let unknownError := {caseUse with actualErrorEstablished := .unknown}
    let outsider := {caseUse with defendant := .other "Nichtangehöriger"}
    let authorization := {caseUse with providerAgreed := .yes,consent := some (assentToUse ref.provider)}
    let wrongConsentActor := {authorization with consent := some (assentToUse "Lena Berger")}
    good (errorInformation.owed contract) ∧ unresolved (unknownError.restricted errorInformation contract) ∧
    bad ({errorInformation with patientAskedAboutTheseCircumstances := .no}.owed contract) ∧
    good ({errorInformation with neededToAvertRiskToPatientsHealth := .yes,patientAskedAboutTheseCircumstances := .no}.owed contract) ∧
    bad ({errorInformation with recognizableCircumstancesSuggestError := .no}.owed contract) ∧
    good (caseUse.restricted errorInformation contract) ∧ good (caseUse.barredWithoutConsent errorInformation contract) ∧
    good (authorization.allowedByConsent errorInformation contract) ∧
    unresolved (wrongConsentActor.allowedByConsent errorInformation contract) ∧
    bad (outsider.restricted errorInformation contract) ∧ bad ({caseUse with kind := .civil}.restricted errorInformation contract) ∧
    good ((Relation.collateralKin 3).covered) ∧ bad ((Relation.collateralAffinity 3).covered) := by decide

private def costKey : InformationKey := ⟨ref,.costs,"Kostenschätzung N881",16⟩
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }

private def estimated : CostInformation :=
  let transmitted := event "Schätzung N881 übermittelt" costKey.occasion ref.provider ref.patient 23
  ⟨costKey,⟨ref,Event.known 35⟩,.no,.yes,⟨costKey,.noneAfterReview .yes,.yes⟩,transmitted,
    some 22100,.yes,.yes,some ⟨transmitted,text⟩,.required "Rechtlich einschlägige weitergehende Vorschrift" .yes .no⟩

theorem cost_information_depends_on_pre_treatment_evidence_timing_and_scope :
    let lateTransmission := {estimated.transmission with event := Event.known 47}
    let late := {estimated with transmission := lateTransmission,textDeclaration := some ⟨lateTransmission,text⟩}
    let wronglyAddressed := {estimated with transmission := {estimated.transmission with recipient := "Fremder Patient"}}
    let timelyWaiver := event "Verzicht" costKey.occasion ref.patient ref.provider 15
    let waived := {estimated with exceptions := ⟨costKey,.expressWaiver timelyWaiver .yes .yes,.yes⟩}
    good (estimated.owed contract) ∧ good (estimated.provided contract) ∧ bad (late.provided contract) ∧
    bad (wronglyAddressed.provided contract) ∧ bad (waived.owed contract) ∧
    good (estimated.stricterFormApplies contract) ∧ bad (estimated.stricterFormFulfilled contract) := by decide

private def measure : Intervention := ⟨position,"anhängige Untersuchung P5 im Lebenszustand A1",.medicalIntervention,49,"AG Ort XVII 881"⟩
private def individual : CapacityReview := ⟨measure,49,.yes⟩
private def current : Review := ⟨measure,individual,⟨measure,[],.yes⟩,⟨measure,.noneAfterAssessment .yes⟩,
  ⟨measure,.no,.no,.unknown,.unknown⟩,none,.unknown,.unknown⟩

private def consentAct := event "Persönliche Erklärung K1" position.measure ref.patient ref.provider 35
private def informationAct := event "Gespräch A1" position.measure "Dr. Cora Bauer" ref.patient 28
private def disclosure : DisclosureReview :=
  ⟨measure,consentAct.id,ref.patient,35,.explained informationAct .yes .yes⟩
private def consentFile : ConsentFile :=
  ⟨measure,consentAct,⟨measure,35,.yes⟩,.yes,.yes,disclosure,[],.yes⟩
private def authorizedConsent := "Jana Pries"
private def authority : Representative :=
  .otherAuthority ⟨authorizedConsent,"Wirksame Vertretungsmacht nach geprüftem Rechtsgrund",measure,35,.yes⟩
private def actingForPatient : ConsentFile :=
  ⟨measure,event "Vertretung K2" position.measure authorizedConsent ref.provider 35,⟨measure,35,.no⟩,
    .yes,.yes,⟨measure,"Vertretung K2",authorizedConsent,35,
      .explained (event "Gespräch A2" position.measure "Dr. Cora Bauer" authorizedConsent 27) .yes .yes⟩,[],.yes⟩
private def currentlyIncapable : Review := {current with capacityAtMeasure := ⟨measure,49,.no⟩}
private def emergency : Review := {current with urgent := ⟨measure,.yes,.yes,.yes,.yes⟩}
private def validWithdrawal : Withdrawal :=
  ⟨consentAct.id,event "Formloser Widerruf W7" position.measure ref.patient ref.provider 42,.yes,.yes⟩

private def advanceDirective (direction : Direction) : DirectiveRecord :=
  let decision := measure.adultKey measure.boundary
  let instrument : Directive := {
    document := "Patientenverfügung P77"
    clause := "Festlegung zu Eingriff P5"
    direction
    made := ⟨decision.case.docket,decision.case.person,"Errichtung P77",decision.case.person,"eigene Unterlagen","Patientenverfügung P77",
      Event.known 5,.yes⟩
    adultAtMaking := .yes
    capableAtMaking := .yes
    written := .yes
    anticipatesInability := .yes
    specificMeasureAtMaking := .yes
    notImmediatelyImminentAtMaking := .yes }
  {instrument,revocationsReviewed := .yes,matchFinding := some ⟨instrument.key,instrument.clause,decision,.yes⟩}

theorem ordinary_consent_requires_the_actual_authorized_actor_and_that_actors_prior_information :
    let valid := {current with ordinaryConsent := some consentFile}
    let wrongRecipient := {consentFile with disclosure := {disclosure with recipient := "Nicht der Patient"}}
    let tooLate := {consentFile with disclosure := {disclosure with
      basis := .explained {informationAct with event := Event.known 38} .yes .yes}}
    let qualifiedWaiver := {consentFile with disclosure := {disclosure with basis := .excused "§ 630e Absatz 3, ausdrücklicher Verzicht" .yes}}
    let proxy := {currentlyIncapable with ordinaryConsent := some actingForPatient,representative := authority}
    let stalePower := Representative.otherAuthority ⟨authorizedConsent,"Andere wirklich geprüfte Zeit",measure,48,.yes⟩
    good (valid.consentAllowsMeasure contract) ∧ good (qualifiedWaiver.personal measure contract) ∧
    unresolved (wrongRecipient.personal measure contract) ∧ bad (tooLate.personal measure contract) ∧
    good (proxy.representativeConsent contract) ∧
    unresolved ({proxy with representative := stalePower}.representativeConsent contract) ∧
    bad ({proxy with capacityAtMeasure := individual}.representativeConsent contract) := by decide

theorem patient_directives_require_this_situation_and_can_bind_by_refusal_or_be_revoked :
    let refusal := advanceDirective .refuse
    let authorization := advanceDirective .consent
    let decision := measure.adultKey measure.boundary
    let revoked : Revocation := ⟨refusal.instrument.key,
      ⟨decision.case.docket,ref.patient,"Widerruf P77",ref.patient,ref.provider,refusal.instrument.document,Event.known 33,.yes⟩,
      .yes,.yes⟩
    let withRefusal := {currentlyIncapable with
      directives := ⟨measure,[⟨refusal,.unknown⟩],.yes⟩
      urgent := emergency.urgent}
    let noLongerOpposed := {withRefusal with directives := ⟨measure,[⟨{refusal with revocations := [revoked]},.unknown⟩],.yes⟩}
    let doesNotFit := {authorization with
      matchFinding := some ⟨authorization.instrument.key,authorization.instrument.clause,{decision with situation := "Andere Behandlungssituation"},.yes⟩}
    let yesDirective := {currentlyIncapable with directives := ⟨measure,[⟨authorization,.yes⟩],.yes⟩}
    let unknownPriorDisclosure := {yesDirective with directives := ⟨measure,[⟨authorization,.unknown⟩],.yes⟩}
    good (withRefusal.directiveDirection contract .refuse) ∧ bad (withRefusal.emergencyPermission contract) ∧
    bad (noLongerOpposed.directiveDirection contract .refuse) ∧
    good (yesDirective.directiveDirection contract .consent) ∧ unresolved (unknownPriorDisclosure.directiveDirection contract .consent) ∧
    unresolved ({yesDirective with directives := ⟨measure,[⟨doesNotFit,.yes⟩],.yes⟩}.directiveDirection contract .consent) := by decide

theorem ordinary_withdrawal_changes_the_subsequent_permission_only :
    let withdrawn := {consentFile with withdrawals := [validWithdrawal]}
    let later := {consentFile with withdrawals := [{validWithdrawal with
      act := {validWithdrawal.act with event := Event.known 61}}]}
    good (withdrawn.withdrawn measure contract) ∧ bad (withdrawn.personal measure contract) ∧
    bad (later.withdrawn measure contract) ∧ good (later.personal measure contract) := by decide

theorem an_earlier_treatment_cannot_prove_performance_under_this_later_contract :
    let beforeContract := {treatment with
      performance := {treatment.performance with event := Event.known 4}
      professionalStandardAtPerformance := some 4}
    bad (beforeContract.performed contract) ∧ bad (beforeContract.statutoryMet contract) := by decide

theorem a_prior_confirmed_withdrawal_defeats_emergency_permission_as_well :
    let withdrawalFile := {consentFile with withdrawals := [validWithdrawal]}
    let asserted := {emergency with ordinaryConsent := some withdrawalFile}
    good (withdrawalFile.withdrawn measure contract) ∧ bad (asserted.personalConsent contract) ∧
    bad (asserted.emergencyPermission contract) ∧ bad (asserted.consentAllowsMeasure contract) := by decide

theorem the_conflicting_ordinary_consent_file_leaves_the_emergency_route_unresolved :
    let conflicted := {emergency with ordinaryConsent := some consentFile,noPersonalConsentAfterExaminingFile := .yes}
    unresolved (conflicted.personalConsent contract) ∧ unresolved (conflicted.emergencyPermission contract) ∧
    unresolved (conflicted.consentAllowsMeasure contract) := by decide

theorem only_this_transmissions_text_form_addresses_this_case :
    let wrongMessage := {estimated.transmission with id := "Fremde Schätzung"}
    let wrongDate := {estimated.transmission with event := Event.known 20}
    let wrongRecipient := {estimated.transmission with recipient := "Fremde Person"}
    good (estimated.provided contract) ∧
    unresolved ({estimated with textDeclaration := none}.provided contract) ∧
    unresolved ({estimated with textDeclaration := some ⟨wrongMessage,text⟩}.provided contract) ∧
    unresolved ({estimated with textDeclaration := some ⟨wrongDate,text⟩}.provided contract) ∧
    unresolved ({estimated with textDeclaration := some ⟨wrongRecipient,text⟩}.provided contract) := by decide

#print axioms only_this_transmissions_text_form_addresses_this_case

#print axioms the_treatment_promise_fee_allocation_and_current_standard_are_separate
#print axioms recognizable_circumstances_and_actually_established_error_have_separate_consequences
#print axioms cost_information_depends_on_pre_treatment_evidence_timing_and_scope
#print axioms ordinary_consent_requires_the_actual_authorized_actor_and_that_actors_prior_information
#print axioms patient_directives_require_this_situation_and_can_bind_by_refusal_or_be_revoked
#print axioms ordinary_withdrawal_changes_the_subsequent_permission_only
#print axioms an_earlier_treatment_cannot_prove_performance_under_this_later_contract
#print axioms a_prior_confirmed_withdrawal_defeats_emergency_permission_as_well
#print axioms the_conflicting_ordinary_consent_file_leaves_the_emergency_route_unresolved

end GermanLegalLean.BGB.IndependentTreatmentContracts
