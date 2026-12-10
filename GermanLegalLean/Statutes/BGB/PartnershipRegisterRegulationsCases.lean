import GermanLegalLean.Statutes.BGB.PartnershipRegisterRegulations

namespace GermanLegalLean.BGB.PartnershipRegisterRegulationsCases

open PartnershipRegisterRegulations

private def now : Tick := 1796860800
private def context : PartnershipRegisterRegulations.Context :=
  { id := "Geprüfte Registerverordnung und Abrufaufgabe", legalAt := now, pinnedBgbApplicable := .yes }
private def landA : TerritorialScope := .fictionalLand "Auenland"
private def landB : TerritorialScope := .fictionalLand "Birkenland"
private def landC : TerritorialScope := .fictionalLand "Cederland"
private def current : Period := ⟨now - 60,some (now + 60),.yes⟩
private def earlier : Period := ⟨now - 100,some (now + 80),.yes⟩

private def localRegulation (id : String) (basis : PartnershipRegisterRegulations.Basis)
    (organ : Authority := .government landA) (issued := now - 80) (period := current) : Regulation :=
  ⟨id,organ,.ordinance,issued,period,basis,.yes,.yes⟩

private def knownFederal : Regulation :=
  ⟨"GesRV 16.12.2022",.federalJusticeMinistry,.ordinance,1671148800,
    ⟨1704067200,none,.yes⟩,.federalRegisterProcedure,.yes,.yes⟩

private def federal (issue : FederalMatter) : FederalProvision :=
  ⟨knownFederal,.partnership,issue,.yes,.yes⟩

private def knownCorpus : List FederalProvision :=
  [.directGesRV .sheetPattern,.directGesRV .recordingFields,
    .directGesRV .filingStatementOfPurpose,.directGesRV .filingPartnerPriorEntry,
    .directGesRV .publicationSystem,.hrvByGesRV .electronicRegisterAndFolders,
    .hrvByGesRV .retentionOrdering].map federal

private def federalReview (topic : Topic) (verifiedAbsence : Evidence := .unknown) : FederalReview :=
  { provisions := knownCorpus
    topic := topic
    assessedAt := now
    completeReviewProvesNoCorrespondingProvision := verifiedAbsence
    otherAbsenceFindings :=
      if verifiedAbsence == .yes then
        [⟨now - 110,topic,.yes⟩,⟨now - 80,topic,.yes⟩,⟨now - 70,topic,.yes⟩]
      else [] }

private def proposal (id : String) (topic : Topic) (technology : Technique := .detailedRegisterOperation) :
    Proposal :=
  ⟨landA,.partnership,topic,localRegulation id .stateTechnology,none,technology,.yes,.yes⟩

private def localPattern := proposal "Fiktive Registermusterverordnung A1" .sheetPattern
private def changedPattern : PresentedLayout :=
  ⟨localPattern.ordinance.id,landA,[.sequence,.societyIdentity,.formAndEvents,.dateAndRemarks],.yes⟩
private def samePattern : PresentedLayout :=
  ⟨localPattern.ordinance.id,landA,federalColumns,.yes⟩

private def publication := proposal "Fiktiver Ersatz des Bekanntmachungssystems A2" .publicationSystem
private def purpose := proposal "Fiktive Anmeldeangabe zum Gesellschaftsgegenstand A3" .filingStatementOfPurpose
private def priorRegistration := proposal "Fiktive Regel über eine anzumeldende eGbR als Gesellschafterin A4" .filingPartnerPriorEntry
private def electronicFile := proposal "Fiktive Regel über Registerordner A5" .electronicRegisterAndFolders
private def orderOfDocuments := proposal "Fiktive Reihenfolge der gespeicherten Dokumente A6" .retentionOrdering

private def technicalMaintenance := proposal "Fiktive Auenländer Übertragungsregel T7"
  (.transmissionDetail .electronicMaintenance "Gesondert geprüfter örtlicher technischer Übergabeschritt")
  .transmissionDetail
private def technicalApplication := proposal "Fiktive Anmeldungsregel T8"
  (.filingDetail "Gesondert geprüfte technische Behandlung eines lokalen Entwurfs")
private def technicalSubmission := proposal "Fiktive Einreichungsform T9" .submissionsTechnicalFormat
  (.documentEncoding ["Format F1 für dieses fiktive maschinelle Gerichtsverfahren"])
private def technicalRetention := proposal "Fiktive Aufbewahrungsregel T10"
  (.documentRetention "Gesondert geprüfter technischer Archivübergang")

private def onceCovered : FederalReview :=
  let historical : Regulation :=
    { knownFederal with
      id := "Fiktive Bundesverordnung Z12"
      issuedAt := now - 150
      period := ⟨now - 140,some (now - 74),.yes⟩ }
  let e := { federal (.assessedOther technicalApplication.topic "Fiktive technische Bundesverordnung Z12") with
    regulation := historical }
  { federalReview technicalApplication.topic .yes with
    provisions := e :: knownCorpus, otherAbsenceFindings := [] }

private def uncertainFederalMatter : FederalReview :=
  let unresolved : FederalProvision :=
    { federal (.assessedOther .unknown "Noch nicht eingeordnete fiktive Bundesverordnung F88") with
      exactLegalExtentVerified := .unknown }
  { federalReview technicalApplication.topic .yes with provisions := unresolved :: knownCorpus }

private def unclearRegister : Proposal := { technicalApplication with register := .unknown }

private def techDelegation : Delegation :=
  ⟨landA,.justiceAdministration landA,
    localRegulation "Fiktive Weiterübertragungsverordnung A72" .delegateTechnology
      (.government landA) (now - 100) earlier,
    .technology [.electronicApplication]⟩

private def delegatedApplication : Proposal :=
  { technicalApplication with
    ordinance := localRegulation "Fiktive Verordnung der Landesjustizverwaltung über Anmeldung A76"
      .stateTechnology (.justiceAdministration landA) (now - 70)
    delegation := some techDelegation }

private def appliedTooSoon : Proposal :=
  { delegatedApplication with ordinance.issuedAt := now - 110 }

private def delegatedWrongMatter : Proposal :=
  { delegatedApplication with topic := technicalRetention.topic }

private def wrongCitation : Proposal :=
  { technicalMaintenance with ordinance.citation := .another "Bezug nur auf die technische Betriebsanweisung" }

private def beforeApplicableBgb : Proposal :=
  { technicalMaintenance with ordinance.issuedAt := 1704067199 }

private def legislativeRoute : Proposal :=
  { technicalMaintenance with ordinance.instrument := .legislation }

private def domestic : AccessContext := ⟨context,landA,.partnership⟩
private def centralPort : System := ⟨"Fiktives zentrales Abrufportal AB",.electronicAccess⟩
private def publicationSystem : System := ⟨"Fiktives System für registerrechtliche Bekanntmachungen",.statutoryPublication⟩

private def generalOffice : ResponsibilityReview :=
  ⟨domestic,[],[.designateSystem,.processAccess],earlier,.yes⟩

private def inspectionAgency : Authority := .competentAgency landA "Fiktive Registerkoordinationsstelle Auenland"
private def otherAgency : Authority := .competentAgency landA "Fiktive zentrale Gerichtsdatenstelle Auenland"
private def actOverride : ResponsibilityChange :=
  ⟨landA,.partnership,.designateSystem,localRegulation "Fiktive Zuständigkeitsverordnung Z72" .stateAccessChange,
    inspectionAgency,none,.yes⟩

private def laterAlternative : ResponsibilityChange :=
  { actOverride with
    ordinance := localRegulation "Fiktive konkurrierende Zuständigkeitsverordnung Z73" .stateAccessChange
    nominated := otherAgency }

private def withOverride : ResponsibilityReview := { generalOffice with currentOrdinances := [actOverride] }
private def disputedOffice : ResponsibilityReview :=
  { generalOffice with currentOrdinances := [actOverride,laterAlternative] }
private def processNotSearched : ResponsibilityReview :=
  { generalOffice with assessedTasks := [.designateSystem] }
private def accessDelegation : Delegation :=
  ⟨landA,.justiceAdministration landA,localRegulation "Fiktive Weiterübertragung der Abrufänderungsbefugnis Z82"
    .delegateAccessChange (.government landA) (now - 100) earlier,
    .access [.designateSystem]⟩

private def delegatedChange : ResponsibilityChange :=
  { actOverride with
    ordinance := localRegulation "Fiktive Änderung durch Landesjustizverwaltung Z84"
      .stateAccessChange (.justiceAdministration landA) (now - 70)
    delegation := some accessDelegation }

private def improperlyDelegatedChange : ResponsibilityChange := { delegatedChange with delegation := some techDelegation }

private def actualChoice : SystemDesignation :=
  ⟨landA,inspectionAgency,centralPort,"Festlegungsentscheidung G15",now - 54,⟨now - 52,none,.yes⟩,.yes,.yes⟩

private def beforeResponsibilityChanged : SystemDesignation :=
  { actualChoice with determinedAt := now - 65 }

private def oldChoiceByDefaultOffice : SystemDesignation :=
  { actualChoice with authority := domestic.defaultAuthority, determinedAt := now - 75 }

private def technicalOnly : SystemDesignation := { actualChoice with itWasActuallyDesignated := .unknown }

private def choosing (land : TerritorialScope) : LandChoice :=
  ⟨land,.justiceAdministration land,centralPort,now - 40,.yes⟩

private def shared : CentralSystem :=
  ⟨"Fiktive gemeinsame Systembestimmung Z7",centralPort,[choosing landA,choosing landB],⟨now - 35,none,.yes⟩,.yes⟩

private def assent (land : TerritorialScope) (act : String) : LandAssent :=
  ⟨land,.government land,act,now - 47,.yes⟩

private def stateTransfer : InterStateAgreement :=
  let id := "Fiktive Ländervereinbarung V25"
  ⟨id,landA,landB,assent landA id,assent landB id,.competentAgency landB "Fiktive Abrufstelle Birkenland",
    .processAccess,⟨now - 35,none,.yes⟩,.yes⟩

private def companyTransfer : CompanyRegisterAgreement :=
  let id := "Fiktive Vereinbarung Unternehmensregister X25"
  let holder := "Fiktiver zuständiger Betreiber des Unternehmensregisters"
  ⟨id,landA,assent landA id,.companyRegister holder,holder,now - 45,.processAccess,
    ⟨now - 38,none,.yes⟩,.yes,.yes⟩

private def companyScopeOnlyHost : CompanyRegisterAgreement :=
  { companyTransfer with operator := .privateHost "Fiktiver technischer Dienstleister" }

private def reviewWithBothTransfers : ProcessingReview :=
  ⟨domestic,[.interState stateTransfer,.companyRegister companyTransfer],earlier,.yes⟩

private def reviewWithStateTransfer : ProcessingReview :=
  { reviewWithBothTransfers with agreements := [.interState stateTransfer] }

private def known (g : Guard) : Bool := g.established
private def negative (g : Guard) : Bool := g.established false
private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

theorem federal_sheet_rule_blocks_the_exact_matter_independent_of_a_visible_difference :
    known (localPattern.federalBarrier context (federalReview .sheetPattern)) = true ∧
    negative (localPattern.authorized context (federalReview .sheetPattern)) = true ∧
    (changedPattern.missingColumns == [.representatives]) = true ∧
    (changedPattern.finding localPattern context (federalReview .sheetPattern)).supported = true ∧
    (samePattern.finding localPattern context (federalReview .sheetPattern)).supported = false := by decide +kernel

theorem separately_assessed_residual_technical_powers_and_both_subcategories :
    known (technicalMaintenance.authorized context (federalReview technicalMaintenance.topic .yes)) = true ∧
    known (technicalApplication.authorized context (federalReview technicalApplication.topic .yes)) = true ∧
    known (technicalSubmission.authorized context (federalReview technicalSubmission.topic .yes)) = true ∧
    known (technicalRetention.authorized context (federalReview technicalRetention.topic .yes)) = true ∧
    openQuestion (technicalSubmission.authorized context (federalReview technicalSubmission.topic)) = true ∧
    negative ({ technicalSubmission with expectedFitnessForCourtProcessing := .no }.authorized
      context (federalReview technicalSubmission.topic .yes)) = true ∧
    negative (wrongCitation.authorized context (federalReview wrongCitation.topic .yes)) = true ∧
    negative (beforeApplicableBgb.authorized context (federalReview beforeApplicableBgb.topic .yes)) = true ∧
    openQuestion (legislativeRoute.authorized context (federalReview legislativeRoute.topic .yes)) = true := by decide +kernel

theorem relevant_scope_date_and_conflicting_federal_filings_are_distinguished :
    known (electronicFile.federalBarrier context (federalReview electronicFile.topic)) = true ∧
    known (orderOfDocuments.federalBarrier context (federalReview orderOfDocuments.topic)) = true ∧
    known (purpose.federalBarrier context (federalReview purpose.topic)) = true ∧
    known (priorRegistration.federalBarrier context (federalReview priorRegistration.topic)) = true ∧
    openQuestion (localPattern.federalBarrier context {federalReview .sheetPattern with assessedAt := now - 1}) = true ∧
    openQuestion (localPattern.federalBarrier context {federalReview .sheetPattern with
      provisions := [{ federal (.directGesRV .sheetPattern) with bundesratAgreed := .unknown }]}) = true ∧
    (localPattern.federalBarrier context (federalReview .sheetPattern .yes)).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem delegated_rule_must_have_exact_land_power_and_be_in_force_when_issued :
    known (techDelegation.effective context) = true ∧
    known (delegatedApplication.authorized context (federalReview delegatedApplication.topic .yes)) = true ∧
    negative (appliedTooSoon.authorized context (federalReview appliedTooSoon.topic .yes)) = true ∧
    negative (delegatedWrongMatter.authorized context (federalReview delegatedWrongMatter.topic .yes)) = true ∧
    known (accessDelegation.effective context) = true ∧ known (delegatedChange.effective domestic) = true ∧
    negative (improperlyDelegatedChange.effective domestic) = true := by decide +kernel

theorem domestic_competence_is_task_and_date_specific_and_detects_conflicting_assignments :
    known (generalOffice.competent .designateSystem domestic.defaultAuthority) = true ∧
    known (generalOffice.competent .processAccess domestic.defaultAuthority) = true ∧
    known (withOverride.competent .designateSystem inspectionAgency) = true ∧
    negative (withOverride.competent .designateSystem domestic.defaultAuthority) = true ∧
    known (withOverride.competent .processAccess domestic.defaultAuthority) = true ∧
    openQuestion (processNotSearched.competent .processAccess domestic.defaultAuthority) = true ∧
    disputedOffice.conflicting .designateSystem = true ∧
    (disputedOffice.competent .designateSystem otherAgency).gaps.any (·.evidence == .disputed) = true ∧
    known (actualChoice.established withOverride) = true ∧
    negative (beforeResponsibilityChanged.established withOverride) = true ∧
    known (oldChoiceByDefaultOffice.established withOverride) = true ∧
    known technicalOnly.technicalReady = true ∧ openQuestion (technicalOnly.established withOverride) = true := by decide +kernel

theorem separate_federal_publication_and_common_state_retrieval_can_coexist :
    known (publication.federalBarrier context (federalReview .publicationSystem)) = true ∧
    known (shared.sharedAt domestic) = true ∧
    negative ({ shared with system := publicationSystem }.sharedAt domestic) = true ∧
    negative (shared.sharedAt { domestic with land := landC }) = true ∧
    negative ({ shared with choices := [choosing landA,choosing landA] }.sharedAt domestic) = true ∧
    negative ({ shared with choices := [choosing landA,{ choosing landB with decisionAt := now + 4 }] }.sharedAt domestic) = true := by decide +kernel

theorem both_processing_agreements_are_bound_to_the_right_parties_tasks_and_times :
    known (stateTransfer.transfer domestic) = true ∧
    negative ({ stateTransfer with otherParty.namedAgreement := "Andere Vereinbarung" }.transfer domestic) = true ∧
    negative ({ stateTransfer with scope := .designateSystem }.transfer domestic) = true ∧
    negative ({ stateTransfer with otherParty.assentedAt := now + 1 }.transfer domestic) = true ∧
    known (companyTransfer.transfer domestic) = true ∧
    negative (companyScopeOnlyHost.transfer domestic) = true ∧
    negative ({ companyTransfer with operatorInSignedAgreement := "Fremder Betreiber" }.transfer domestic) = true ∧
    negative ({ companyTransfer with operatorAgreedAt := now + 1 }.transfer domestic) = true := by decide +kernel

theorem current_absence_does_not_cure_a_former_federal_reservation :
    negative (technicalApplication.federalBarrier context onceCovered) = true ∧
    known (technicalApplication.federalBarrierAtIssuance context onceCovered) = true ∧
    negative (technicalApplication.authorized context onceCovered) = true ∧
    openQuestion (technicalApplication.authorized context
      { federalReview technicalApplication.topic .yes with otherAbsenceFindings := [] }) = true := by decide +kernel

theorem two_established_cooperation_paths_for_the_same_task_remain_disputed :
    (reviewWithBothTransfers.conflicting) = true ∧
    (reviewWithBothTransfers.transferredTo stateTransfer.recipient).gaps.any
      (·.evidence == .disputed) = true ∧
    known (reviewWithStateTransfer.transferredTo stateTransfer.recipient) = true := by decide +kernel

theorem unclear_registry_and_unclassified_potential_federal_rule_keep_the_question_open :
    openQuestion (unclearRegister.authorized context (federalReview technicalApplication.topic .yes)) = true ∧
    openQuestion (technicalApplication.authorized context uncertainFederalMatter) = true ∧
    openQuestion ({ withOverride with currentOrdinances := [{actOverride with registry := .unknown}] }.competent
      .designateSystem domestic.defaultAuthority) = true := by decide +kernel

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"REGISTER707D-" ++ id,description,findings,some now,(findings.flatMap (·.guard.premises)).eraseDups,
    ["Länder, Verordnungen, Portale und Vorgangsakten in diesen Fällen sind fiktiv. Als real bezeichnete Bundesnormen sind quellengebunden. Die Prüfung untersucht den genau bezeichneten Zuständigkeitspfad und die erfasste Teilfrage."]⟩

def cases : List PackageCase := [
  row "FEDERAL-PATTERN-AND-MISSING-REPRESENTATION-COLUMN"
    "GesRV § 2 Abs. 2 und § 4 normieren das Registermuster. Eine fiktive Landesregelung lässt die Spalte zu Vertretung und Gesellschaftern weg."
    (localPattern.findings context (federalReview .sheetPattern) ++
      [changedPattern.finding localPattern context (federalReview .sheetPattern)]),
  row "SAME-FEDERAL-PATTERN-STILL-OCCUPIES-THE-MATTER"
    "Der Gegenentwurf behält die fünf erfassten Spalten. Die maßgebliche Teilmaterie ist bundesrechtlich geregelt, auch wenn dieser begrenzte Spaltenvergleich keine Abweichung ergibt."
    (localPattern.findings context (federalReview .sheetPattern) ++
      [samePattern.finding localPattern context (federalReview .sheetPattern)]),
  row "FEDERAL-WORKFLOW-BY-HRV-REFERENCE"
    "GesRV § 1 Abs. 1 verbindet die entsprechende Anwendung der HRV. Die konkrete Bundesregel über die elektronische Führung der Register und Registerordner ist hier einschlägig."
    (electronicFile.findings context (federalReview electronicFile.topic)),
  row "FEDERAL-DOCUMENT-ORDER-AND-SCOPE"
    "Die entsprechende Anwendung des § 9 Abs. 1 HRV betrifft die zeitliche Folge und die Art der im Registerordner abrufbaren Dokumente."
    (orderOfDocuments.findings context (federalReview orderOfDocuments.topic)),
  row "FEDERAL-FILING-SHOULD-STATE-PURPOSE"
    "Die Bundesregel des § 3 Abs. 1 GesRV erfasst die Sollangabe in der Anmeldung bei nicht aussagekräftigem Namen. Die Rechtsfolge eines fehlerhaften Gesellschaftsvertrags ist eine andere Frage."
    (purpose.findings context (federalReview purpose.topic)),
  row "FEDERAL-PRIOR-REGISTRATION-ASSEMBLES-SPECIFIC-PROCESS"
    "Die bereits eingetragene GbR als Gesellschafterin ist dieselbe registerrechtliche Teilfrage wie in § 3 Abs. 2 GesRV. Ob fehlerhaft gespeicherte Eintragungen dennoch wirken, ist davon getrennt."
    (priorRegistration.findings context (federalReview priorRegistration.topic)),
  row "FICTITIOUS-TECHNICAL-DETAIL-AND-TRANSMISSION"
    "In einem fiktiven, vollständig geprüften technischen Teilbereich der Registerführung ist keine entsprechende Bundesvorschrift als einschlägig festgestellt. Die Landesregierung regelt ein bestimmtes Übermittlungsdetail."
    (technicalMaintenance.findings context (federalReview technicalMaintenance.topic .yes)),
  row "FICTITIOUS-APPLICATION-DETAIL"
    "Das bezeichnete technische Detail der Anmeldung ist in der fiktiven Vollständigkeitsprüfung nicht in derselben Reichweite bundesrechtlich geregelt."
    (technicalApplication.findings context (federalReview technicalApplication.topic .yes)),
  row "FICTITIOUS-ELECTRONIC-DOCUMENT-FORM"
    "Die genaue elektronische Dokumentenform ist im Modell zur Bearbeitung des Gerichts geeignet. Nur für den dargestellten fiktiven Teilbereich ist die fehlende entsprechende Bundesregel vollständig geprüft."
    (technicalSubmission.findings context (federalReview technicalSubmission.topic .yes)),
  row "UNRESOLVED-CORRESPONDING-FEDERAL-DOCUMENT-RULE"
    "Bei unveränderter fiktiver technischer Eignung fehlt die vollständige Prüfung der entsprechenden Bundesregel, einschließlich weiterer einschlägiger Verweise."
    (technicalSubmission.findings context (federalReview technicalSubmission.topic)),
  row "FORM-NOT-COURT-PROCESSABLE"
    "Das fiktive Format erfüllt die Bearbeitungseignung des Gerichts im angegebenen Umfang ausdrücklich nicht."
    ({ technicalSubmission with expectedFitnessForCourtProcessing := .no }.findings
      context (federalReview technicalSubmission.topic .yes)),
  row "FICTITIOUS-RETENTION-DETAIL"
    "Der in der fiktiven Akte eingegrenzte Archivübergang betrifft die Aufbewahrung. Bundesrecht regelt andere Aspekte des Registerordners."
    (technicalRetention.findings context (federalReview technicalRetention.topic .yes)),
  row "CURRENT-ABSENCE-DOES-NOT-CURE-EARLIER-FEDERAL-BARRIER"
    "Eine damals einschlägige fiktive Bundesverordnung galt beim Erlass der Landesverordnung und ist inzwischen außer Kraft. Die aktuelle Fehlanzeige heilt die frühere fehlende Ermächtigung nicht."
    (technicalApplication.findings context onceCovered),
  row "ENACTMENT-TIME-FEDERAL-SCOPE-IS-OPEN"
    "Für die Gegenwart ist das Fehlen einer entsprechenden Bundesregel vollständig geklärt. Für den abweichenden früheren Erlasszeitpunkt fehlt diese Aussage."
    (technicalApplication.findings context
      { federalReview technicalApplication.topic .yes with otherAbsenceFindings := [] }),
  row "UNKNOWN-TYPE-OF-REGISTER"
    "Die im konkreten Verordnungsentwurf bezeichnete Registerart ist noch nicht rechtlich eingeordnet. Die übrigen fiktiven Angaben erlauben deshalb keine abschließende Einordnung dieser Ermächtigung."
    (unclearRegister.findings context (federalReview technicalApplication.topic .yes)),
  row "UNCLASSIFIED-CANDIDATE-FEDERAL-REGULATION"
    "Bei der Bundesrechtsprüfung liegt zusätzlich eine möglicherweise einschlägige fiktive Verordnung vor. Ihr Regelungsgegenstand ist noch nicht bestimmt. Die zuvor behauptete Fehlanzeige reicht derzeit nicht aus."
    (technicalApplication.findings context uncertainFederalMatter),
  row "ORIGINAL-AUTHORITY-OUTSIDE-THE-ENACTMENT-WINDOW"
    "Die fiktive Verordnung wurde vor dem Beginn des geprüften BGB-Fassungsbereichs erlassen. Für ihren Erlass begründet die heutige geltende Fassung keine nachträgliche Ermächtigung."
    (beforeApplicableBgb.findings context (federalReview beforeApplicableBgb.topic .yes)),
  row "SAME-TOPIC-FEDERAL-FINDINGS-DISAGREE"
    "Eine belegte entsprechende Bundesvorschrift und eine bestätigte vollständige Fehlanzeige betreffen genau dasselbe Registermuster und denselben Zeitpunkt."
    (localPattern.findings context (federalReview .sheetPattern .yes)),
  row "ORDINANCE-OF-FEDERAL-MINISTRY-WITH-APPROVAL-OPEN"
    "Bei genau derselben Regel wird die erforderliche Zustimmung des Bundesrates in der allein vorgelegten Akte offen gelassen."
    (localPattern.findings context {federalReview .sheetPattern with
      provisions := [{ federal (.directGesRV .sheetPattern) with bundesratAgreed := .unknown }]}),
  row "DELEGATION-FOR-THE-EXACT-FILING-DETAIL"
    "Die Landesregierung überträgt wirksam nur die technische Anmeldung. Die Justizverwaltung erlässt darauf zeitlich und sachlich bezogen ihre fiktive Anmeldungsverordnung."
    (techDelegation.finding context :: delegatedApplication.findings context
      (federalReview delegatedApplication.topic .yes)),
  row "NEITHER-LATER-NOR-UNRELATED-DELEGATION"
    "Andere gegenständliche Reichweite und noch nicht wirksame Weiterübertragung ergeben für die fiktiv geprüften Alternativen keine gestützte Ermächtigung."
    (appliedTooSoon.findings context (federalReview appliedTooSoon.topic .yes) ++
      delegatedWrongMatter.findings context (federalReview delegatedWrongMatter.topic .yes)),
  row "INCORRECT-CITATION-AND-SEPARATE-LAND-LAW"
    "Eine fiktive Verordnung nennt nur die technische Anordnung als Grundlage. Die gesonderte Form eines Landesgesetzes verlangt eine eigene Prüfung nach Art. 80 Abs. 4 GG."
    (wrongCitation.findings context (federalReview wrongCitation.topic .yes) ++
      legislativeRoute.findings context (federalReview legislativeRoute.topic .yes)),
  row "TWO-DISTINCT-STATUTORY-STARTING-POWERS"
    "Systembestimmung und Abwicklung sind zwei Aufgaben. Für beide ist das gesetzliche Ausgangsorgan bezeichnet, daneben liegt für diesen Zeitpunkt die vollständige Prüfung der abweichenden Verordnungen vor."
    [domestic.defaultFinding .designateSystem,domestic.defaultFinding .processAccess,
      generalOffice.finding .designateSystem domestic.defaultAuthority,
      generalOffice.finding .processAccess domestic.defaultAuthority],
  row "ORDINANCE-CHANGES-SYSTEM-DESIGNATION-ONLY"
    "Die fiktive Zuständigkeitsverordnung ändert nur die Systembestimmung. Für die Verarbeitung der Abrufvorgänge bleibt die Landesjustizverwaltung zuständig."
    ([actOverride.finding domestic,withOverride.finding .designateSystem inspectionAgency,
      withOverride.finding .processAccess domestic.defaultAuthority] ++ actualChoice.findings withOverride),
  row "CURRENT-OFFICE-CANNOT-BACKDATE-ITS-AUTHORITY"
    "Dieselbe mittlerweile zuständige fiktive Stelle hatte die Befugnis am früheren konkreten Tag der Festlegung noch nicht."
    (beforeResponsibilityChanged.findings withOverride),
  row "EARLIER-LAWFUL-DESIGNATION-CAN-STILL-APPLY"
    "Die früher zuständige Landesjustizverwaltung hat das bezeichnete System zuvor rechtmäßig festgelegt. Das spätere Wechseln der Bestimmungszuständigkeit beseitigt eine inzwischen fortgeltende Festlegung im Fall nicht."
    (oldChoiceByDefaultOffice.findings withOverride),
  row "COMPETING-CURRENT-ASSIGNMENTS"
    "Zwei im Fall wirksam belegte fiktive Zuständigkeitsverordnungen weisen dieselbe Aufgabe verschiedenen Stellen zu. Eine rechtliche Auflösung ist nicht vorgegeben."
    [actOverride.finding domestic,laterAlternative.finding domestic,
      disputedOffice.finding .designateSystem inspectionAgency,disputedOffice.finding .designateSystem otherAgency],
  row "ACCESS-DELEGATION-IS-NOT-TECHNOLOGY-DELEGATION"
    "Eine wirksame Weiterübertragung der Befugnis zur Änderung der Abrufzuständigkeit trägt die fiktive Regel. Die selbständig bestehende technische Ermächtigung genügt hierfür nicht."
    [accessDelegation.finding context,delegatedChange.finding domestic,improperlyDelegatedChange.finding domestic],
  row "TECHNICAL-READINESS-WITHOUT-ACTUAL-DESIGNATION"
    "Das fiktive System funktioniert technisch. Die tatsächliche rechtswirksame Festlegung bleibt ohne entsprechende Akte offen."
    (technicalOnly.findings withOverride),
  row "REAL-PUBLICATION-SYSTEM-AND-FICTITIOUS-CENTRAL-RETRIEVAL"
    "§ 5 GesRV betrifft die Bekanntmachung. Zwei fiktive Länder haben ein davon funktional verschiedenes zentrales System für den elektronischen Abruf derselben Registerart bestimmt."
    (shared.finding domestic :: publication.findings context (federalReview .publicationSystem)),
  row "CENTRAL-SYSTEM-DOES-NOT-INCLUDE-UNCOVERED-LAND"
    "Das dritte fiktive Land hat an der konkreten übereinstimmenden Systembestimmung der ersten zwei Länder nicht mitgewirkt."
    [shared.finding { domestic with land := landC }],
  row "STATE-AGREEMENT-EXECUTION-ONLY"
    "Zwei fiktive Länder vereinbaren wirksam nur die Übertragung der elektronischen Abwicklung an die konkret zuständige Stelle des anderen Landes."
    [stateTransfer.finding domestic],
  row "OTHER-STATE-AGREEMENT-ON-WRONG-ROLE-OR-DOCKET"
    "Die Alternative erfasst die Systembestimmung oder den Beleg einer anderen Vereinbarung. Der genau geprüfte gesetzliche Übertragungsweg betrifft allein die Abwicklung."
    [{ stateTransfer with scope := .designateSystem }.finding domestic,
      { stateTransfer with otherParty.namedAgreement := "Fremde Vereinbarung" }.finding domestic],
  row "AGREEMENT-WITH-THE-ACTUAL-COMPANY-REGISTER-OPERATOR-IN-THE-SCENARIO"
    "Die fiktive Vereinbarung bindet genau den im Fall bestätigten Betreiber des Unternehmensregisters und überträgt diesem die bestimmte Abrufabwicklung."
    [companyTransfer.finding domestic],
  row "COMPETING-AGREEMENTS-FOR-THE-SAME-PROCESSING"
    "Eine fiktive Ländervereinbarung und eine zweite fiktive Vereinbarung mit dem Betreiber betreffen dieselbe Abrufabwicklung und übertragen sie an verschiedene Empfänger. Der konkrete Zuständigkeitsbefund ist streitig."
    [stateTransfer.finding domestic,companyTransfer.finding domestic,
      reviewWithBothTransfers.finding stateTransfer.recipient,reviewWithBothTransfers.finding companyTransfer.operator],
  row "EXACT-AGREEMENT-CONFIRMS-THE-RECIPIENT"
    "Die fiktive Akte enthält nur die passende wirksame Ländervereinbarung. Für den geprüften Ausschnitt ist die konkrete andere Landesstelle Empfängerin der Aufgabe."
    [reviewWithStateTransfer.finding stateTransfer.recipient],
  row "PRIVATE-HOST-IS-NOT-COMPANY-REGISTER"
    "Ein technischer privater Host übernimmt in der fiktiven Betriebsakte Aufgaben. Der konkrete Weg zum Unternehmensregister und dessen rechtlich zuständiger Betreiber sind damit nicht belegt."
    [companyScopeOnlyHost.finding domestic]]

def package : Package := ⟨"partnership-register-regulations",
  "Ermächtigung, Bundesvorschriften und elektronischer Abruf im Gesellschaftsregister",cases⟩

end GermanLegalLean.BGB.PartnershipRegisterRegulationsCases
