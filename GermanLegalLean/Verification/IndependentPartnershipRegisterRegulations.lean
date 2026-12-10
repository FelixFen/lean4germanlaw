import GermanLegalLean.Statutes.BGB.PartnershipRegisterRegulations

namespace GermanLegalLean.Verification.IndependentPartnershipRegisterRegulations

open GermanLegalLean GermanLegalLean.BGB PartnershipRegisterRegulations

set_option maxRecDepth 15500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def a : TerritorialScope := .fictionalLand "Eichenmark"
private def b : TerritorialScope := .fictionalLand "Lindenmark"
private def outsider : TerritorialScope := .fictionalLand "Tannenmark"
private def dateNow : Tick := 1704071400
private def ctxt : PartnershipRegisterRegulations.Context := ⟨"Fiktive Landesverordnung zum elektronischen Register",dateNow,.yes,1704067200,none⟩
private def range : Period := ⟨1704069000,none,.yes⟩
private def ordinance : Regulation := ⟨"EVG Eichenmark 2",.government a,.ordinance,1704068500,range,.stateTechnology,.yes,.yes⟩
private def federalRegulation : Regulation :=
  ⟨"GesRV 16.12.2022",.federalJusticeMinistry,.ordinance,1671148800,⟨1704067200,none,.yes⟩,.federalRegisterProcedure,.yes,.yes⟩
private def actualColumns : FederalProvision := ⟨federalRegulation,.partnership,.directGesRV .sheetPattern,.yes,.yes⟩
private def actualFields : FederalProvision := ⟨federalRegulation,.partnership,.directGesRV .recordingFields,.yes,.yes⟩
private def actualPublication : FederalProvision := ⟨federalRegulation,.partnership,.directGesRV .publicationSystem,.yes,.yes⟩
private def actualFolders : FederalProvision := ⟨federalRegulation,.partnership,.hrvByGesRV .electronicRegisterAndFolders,.yes,.yes⟩
private def pattern : Proposal :=
  ⟨a,.partnership,.sheetPattern,ordinance,none,.detailedRegisterOperation,.unknown,.yes⟩
private def explicitPattern : FederalReview := ⟨[actualColumns,actualPublication],.sheetPattern,dateNow,.unknown,[]⟩
private def wronglyDenyFederal := {explicitPattern with completeReviewProvesNoCorrespondingProvision := .yes}
private def undecided : FederalReview := ⟨[],.sheetPattern,dateNow,.unknown,[]⟩

theorem recorded_federal_pattern_and_explicitly_reviewed_noncoverage_are_legally_different_from_absence_of_data :
    (actualColumns.appliesTo ctxt .sheetPattern).established ∧
    (actualFields.appliesTo ctxt .recordingFields).established ∧
    (actualFolders.appliesTo ctxt .electronicRegisterAndFolders).established ∧
    (actualPublication.appliesTo ctxt .systemForRetrieval).established false ∧
    (pattern.federalBarrier ctxt explicitPattern).established ∧
    (pattern.authorized ctxt explicitPattern).established false ∧
    disputed (pattern.federalBarrier ctxt wronglyDenyFederal) ∧
    unresolved (pattern.authorized ctxt undecided) ∧
    unresolved (pattern.federalBarrier ctxt {explicitPattern with assessedAt := dateNow - 1}) ∧
    (pattern.authorized ctxt {explicitPattern with assessedAt := dateNow - 1}).established false :=
  by decide +kernel

private def abridged : PresentedLayout :=
  ⟨ordinance.id,a,[.sequence,.societyIdentity,.representatives],.yes⟩
private def outsideLayout := {abridged with land := outsider}

theorem actual_mandatory_register_columns_can_be_compared_against_a_fully_identified_fictional_pattern :
    (abridged.exactlyCompared pattern ctxt explicitPattern).established ∧
    (abridged.missingColumns == [.formAndEvents,.dateAndRemarks]) = true ∧
    (outsideLayout.exactlyCompared pattern ctxt explicitPattern).established false ∧
    unresolved ({abridged with completeLayoutVerified := .unknown}.exactlyCompared pattern ctxt explicitPattern) :=
  by decide +kernel

private def detail : Topic := .transmissionDetail .electronicSubmission "Rückmeldung der technischen Checksumme einer Datei im fiktiven Vorgang"
private def proper : Proposal := {pattern with topic := detail, technique := .transmissionDetail}
private def noneTrue : FederalReview := ⟨[actualPublication],detail,dateNow,.yes,[⟨ordinance.issuedAt,detail,.yes⟩]⟩
private def grantName := "Eichenmarker Zuständigkeitsverordnung 1"
private def grantRule : Regulation :=
  ⟨grantName,.government a,.ordinance,1704067250,⟨1704067500,none,.yes⟩,.delegateTechnology,.yes,.yes⟩
private def delegation : Delegation := ⟨a,.justiceAdministration a,grantRule,.technology [.electronicSubmission]⟩
private def delegated := {proper with ordinance := {ordinance with organ := .justiceAdministration a}, delegation := some delegation}
private def delayed := {delegation with ordinance := {grantRule with period := ⟨1704068600,none,.yes⟩}}
private def wrongScope := {delegation with scope := .technology [.retention]}
private def inheritedAssert := {proper with topic := .substantiveCompanyLaw, technique := .detailedRegisterOperation}

theorem technical_power_has_a_concrete_limited_subject_and_delegation_must_exist_when_the_actual_ordinance_is_issued :
    (proper.authorized ctxt noneTrue).established ∧
    unresolved (proper.authorized ctxt {noneTrue with otherAbsenceFindings := []}) ∧
    (delegated.authorized ctxt noneTrue).established ∧
    ({delegated with delegation := some delayed}.authorized ctxt noneTrue).established false ∧
    ({delegated with delegation := some wrongScope}.authorized ctxt noneTrue).established false ∧
    unresolved ({delegated with delegation := none}.authorized ctxt noneTrue) ∧
    (inheritedAssert.authorized ctxt {noneTrue with topic := .substantiveCompanyLaw}).established false ∧
    unresolved ({delegated with ordinance := {delegated.ordinance with instrument := .legislation}}.authorized ctxt noneTrue) :=
  by decide +kernel

private def endedFederalReg : Regulation :=
  ⟨"Hypothetische befristete Bundesverordnung zur Dateiprüfrückmeldung",.federalJusticeMinistry,.ordinance,
    1704067250,⟨1704067500,some 1704071100,.yes⟩,.federalRegisterProcedure,.yes,.yes⟩
private def endedFederal : FederalProvision :=
  ⟨endedFederalReg,.partnership,.assessedOther detail "Fiktiver exakt gleicher Gegenstand, Abs. 1",.yes,.yes⟩
private def reviewNow : FederalReview := ⟨[endedFederal],detail,dateNow,.yes,[]⟩
private def reviewThen : FederalReview := ⟨[endedFederal],detail,ordinance.issuedAt,.no,[]⟩
private def atIssue := {ctxt with legalAt := ordinance.issuedAt}

theorem historical_corresponding_federal_regulation_blocks_issuance_even_after_its_expiry :
    (proper.federalBarrier atIssue reviewThen).established ∧
    (proper.federalBarrierAtIssuance ctxt reviewNow).established ∧
    (proper.federalBarrier ctxt reviewNow).established false ∧
    (proper.authorized ctxt reviewNow).established false :=
  by decide +kernel

private def access : AccessContext := ⟨ctxt,a,.partnership⟩
private def lawfulAgency := Authority.competentAgency a "Landesinterne Registerstelle 7"
private def secondAgency := Authority.competentAgency a "Landesinterne Stelle 9"
private def accessOrdinance := {ordinance with id := "Darstellungszuständigkeit ab 1704069000", citation := .stateAccessChange}
private def shift : ResponsibilityChange := ⟨a,.partnership,.designateSystem,accessOrdinance,lawfulAgency,none,.yes⟩
private def override : ResponsibilityReview :=
  ⟨access,[shift],[.designateSystem,.processAccess],⟨1704067200,none,.yes⟩,.yes⟩
private def conflictReview := {override with currentOrdinances := [shift,{shift with nominated := secondAgency}]}
private def system : System := ⟨"Fiktives gesichertes Portal L7",.electronicAccess⟩
private def claim := SystemDesignation.mk a lawfulAgency system "Formelle Bestimmung R18" 1704069250
    ⟨1704070000,none,.yes⟩ .yes .yes
private def premature := {claim with determinedAt := 1704068100}
private def publicDesig := {claim with system := ⟨system.id,.statutoryPublication⟩}

theorem task_specific_contemporaneous_authority_is_distinct_from_actual_operation_and_different_state_ordinances_can_disagree :
    (override.competent .designateSystem lawfulAgency).established ∧
    (override.competent .processAccess (.justiceAdministration a)).established ∧
    (override.competent .processAccess lawfulAgency).established false ∧
    conflictReview.conflicting .designateSystem ∧
    disputed (conflictReview.competent .designateSystem lawfulAgency) ∧
    (claim.established override).established ∧
    (premature.established override).established false ∧
    premature.technicalReady.established ∧
    (publicDesig.established override).established false :=
  by decide +kernel

private def choiceA : LandChoice := ⟨a,.justiceAdministration a,system,1704069350,.yes⟩
private def choiceB : LandChoice := ⟨b,.justiceAdministration b,system,1704069351,.yes⟩
private def center : CentralSystem := ⟨"Dokument gemeinsamer Portalbestimmung",system,[choiceA,choiceB],⟨1704070000,none,.yes⟩,.yes⟩
private def noAgreementWithB := {center with choices := [choiceA,{choiceB with validRepresentationAndConsent := .unknown}]}
private def laterDecisionByB := {center with choices := [choiceA,{choiceB with decisionAt := 1704070100}]}

theorem same_portal_technical_use_is_insufficient_without_effective_choices_of_the_actual_participating_states :
    (center.sharedAt access).established ∧
    (center.sharedAt {access with land := outsider}).established false ∧
    unresolved (noAgreementWithB.sharedAt access) ∧
    (laterDecisionByB.sharedAt access).established false ∧
    ({center with choices := [choiceA,{choiceB with system := ⟨"Unabhängiges anderes Portal",.electronicAccess⟩}]}.sharedAt access).established false :=
  by decide +kernel

private def assented (land : TerritorialScope) (id : String) : LandAssent :=
  ⟨land,.justiceAdministration land,id,1704069500,.yes⟩
private def bilateral : InterStateAgreement := ⟨"Eichenmark und Lindenmark",a,b,assented a "Eichenmark und Lindenmark",
  assented b "Eichenmark und Lindenmark",.competentAgency b "Tatsächliche Portalabwicklung B",.processAccess,
  ⟨1704070000,none,.yes⟩,.yes⟩
private def operator : CompanyRegisterAgreement :=
  ⟨"Eichenmark und ermittelter Betreiber",a,assented a "Eichenmark und ermittelter Betreiber",
  .companyRegister "Konkret festgestellter Betreiber", "Konkret festgestellter Betreiber",1704069750,.processAccess,
  ⟨1704070000,none,.yes⟩,.yes,.yes⟩

theorem specific_actual_agreements_on_processing_are_distinct_from_technical_hosting_designation_and_other_states :
    (bilateral.transfer access).established ∧ (operator.transfer access).established ∧
    ({bilateral with scope := .designateSystem}.transfer access).established false ∧
    ({bilateral with otherParty := assented outsider bilateral.id}.transfer access).established false ∧
    ({operator with operator := .privateHost "Konkret festgestellter Betreiber"}.transfer access).established false ∧
    ({operator with operatorAgreedAt := 1704070200}.transfer access).established false ∧
    unresolved ({operator with operatorHasValidlyAgreedToTheIdentifiedTransfer := .unknown}.transfer access) :=
  by decide +kernel


private def assigned : ProcessingReview := ⟨access,[.interState bilateral],⟨1704070000,none,.yes⟩,.yes⟩
private def conflictingAgreements := {assigned with agreements := [.interState bilateral,.companyRegister operator]}
private def alternativeNotYetEstablished := {conflictingAgreements with agreements :=
  [.interState bilateral,.companyRegister {operator with operatorHasValidlyAgreedToTheIdentifiedTransfer := .unknown}]}

theorem two_simultaneous_assignments_of_the_same_task_are_detected_and_uncertain_alternatives_remain_open :
    (assigned.transferredTo bilateral.recipient).established ∧
    (assigned.transferredTo operator.operator).established false ∧
    conflictingAgreements.conflicting ∧
    disputed (conflictingAgreements.transferredTo bilateral.recipient) ∧
    disputed (conflictingAgreements.transferredTo operator.operator) ∧
    unresolved (alternativeNotYetEstablished.transferredTo bilateral.recipient) :=
  by decide +kernel


private def unclassifiedFederal : FederalProvision :=
  ⟨federalRegulation,.partnership,.assessedOther .unknown "Zeitlich einschlägige, sachlich noch zu prüfende Bundesakte",.yes,.yes⟩
private def disputedFederal : FederalProvision :=
  {unclassifiedFederal with matter := .assessedOther .disputed "Geltende Bundesakte mit streitigem Regelungsgegenstand"}
private def openDomesticOverride := {override with currentOrdinances := [{shift with registry := .unknown}]}

theorem an_uncertain_register_and_a_potentially_applicable_federal_or_domestic_ordinance_are_kept_open :
    unresolved ({proper with register := .unknown}.authorized ctxt noneTrue) ∧
    disputed ({proper with register := .disputed}.authorized ctxt noneTrue) ∧
    ({proper with register := .commercial}.authorized ctxt noneTrue).established false ∧
    unresolved (proper.authorized ctxt {noneTrue with provisions := [unclassifiedFederal]}) ∧
    disputed (proper.authorized ctxt {noneTrue with provisions := [disputedFederal]}) ∧
    unresolved (openDomesticOverride.competent .designateSystem (.justiceAdministration a)) ∧
    unresolved (openDomesticOverride.competent .designateSystem lawfulAgency) ∧
    (openDomesticOverride.competent .processAccess (.justiceAdministration a)).established :=
  by decide +kernel

#print axioms an_uncertain_register_and_a_potentially_applicable_federal_or_domestic_ordinance_are_kept_open

#print axioms two_simultaneous_assignments_of_the_same_task_are_detected_and_uncertain_alternatives_remain_open

#print axioms recorded_federal_pattern_and_explicitly_reviewed_noncoverage_are_legally_different_from_absence_of_data
#print axioms actual_mandatory_register_columns_can_be_compared_against_a_fully_identified_fictional_pattern
#print axioms technical_power_has_a_concrete_limited_subject_and_delegation_must_exist_when_the_actual_ordinance_is_issued
#print axioms historical_corresponding_federal_regulation_blocks_issuance_even_after_its_expiry
#print axioms task_specific_contemporaneous_authority_is_distinct_from_actual_operation_and_different_state_ordinances_can_disagree
#print axioms same_portal_technical_use_is_insufficient_without_effective_choices_of_the_actual_participating_states
#print axioms specific_actual_agreements_on_processing_are_distinct_from_technical_hosting_designation_and_other_states

end GermanLegalLean.Verification.IndependentPartnershipRegisterRegulations
