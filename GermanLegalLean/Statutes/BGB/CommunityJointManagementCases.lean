import GermanLegalLean.Statutes.BGB.CommunityJointManagement

namespace GermanLegalLean.BGB.CommunityJointManagementCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunityJointManagement
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GV24","Feride Kaya","Ludwig Stern"⟩
private def couple : Couple := ⟨spouses,190,650,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag L22",.known 190,650,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Vereinbarung der Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin K27","Notariat M2","Urkunde V22",
  ⟨spouses.first,spouses.first,"Termin K27",.known 190,.yes⟩,⟨spouses.second,spouses.second,"Termin K27",.known 190,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 42,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 205,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,400,.yes⟩
private def explicit : JointManagement := ⟨community,.joint "Gemeinschaftliche Verwaltung durch Vereinbarung V3" .yes⟩
private def fallback : JointManagement := ⟨community,.noProvision .yes⟩
private def alone : JointManagement := ⟨community,.sole spouses.first "Alleinverwaltung der Ehefrau S25" .yes⟩
private def commonAsset : Classification := ⟨community,
  ⟨spouses,contract.id,"Maschine S4",spouses.first,"Bewegliche Sache des Gesamtguts",.initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def prospective : JointActionReview := ⟨explicit,"Verfügung D18",.disposition commonAsset,none⟩
private def signed : JointParticipation := ⟨prospective.id,contract.id,spouses.first,spouses.second,400,.yes⟩
private def disposed := {prospective with participation := some signed}
private def litigates : JointActionReview := ⟨fallback,"Rechtsstreit S27",.litigation "Az. F6" .yes,none⟩
private def entitledToPossess : JointActionReview := ⟨fallback,"Besitz B2",.possession commonAsset .yes,none⟩

private def declaration : JointDeclaration := ⟨fallback,"Kündigung der Gegenseite K57",spouses.second,.known 390,.yes,
  some {fallback with community.reviewedAt := 390}⟩
private def prospectiveReceipt : JointDeclaration := {declaration with emitted := {},managementAtEmission := none}
private def preCommunity : JointManagement := {fallback with community.reviewedAt := 198}
private def beforeStart : JointDeclaration := {declaration with emitted := .known 198,managementAtEmission := some preCommunity}
private def underSoleManagement : JointDeclaration :=
  {declaration with managementAtEmission := some {alone with community.reviewedAt := 390}}
private def currentSole : JointDeclaration := {declaration with management := alone}
private def cooperation : CooperationReview := ⟨explicit,spouses.first,spouses.second,"Erforderliche Sicherung der Maschine S4",.yes⟩
private def otherDirection : CooperationReview := {cooperation with actor := spouses.second,beneficiary := spouses.first}

private def petition : JointCourtPetition := ⟨explicit,.poolTransaction .yes,"Sicherungsauftrag H33",spouses.first,spouses.second,
  "Familiengericht Stufe M42","Aktenzeichen A14",.known 375,.whileJointlyManaged {explicit with community.reviewedAt := 375},
  .yes,.yes,.yes,.yes⟩
private def earlyPetition : JointCourtPetition := {petition with
  filed := .known 198
  legalFilingContext := .whileJointlyManaged {explicit with community.reviewedAt := 198}}
private def substitutionProcess : JointCourtPetition :=
  {petition with cause := .poolLitigation .yes,action := litigates.id}
private def substitutionPersonal : JointCourtPetition := {petition with
  cause := .personalTransaction .yes .yes,action := "Notwendiges persönliches Geschäft S7",asking := spouses.second,other := spouses.first}

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 32500
set_option maxHeartbeats 48000000

theorem joint_powers_and_the_use_of_those_powers_are_separate :
    prospective.jointPower.established ∧ openGuard prospective.actedTogether ∧
    disposed.actedTogether.established ∧
    ({disposed with participation := some {signed with secondActor := spouses.first}}.actedTogether).established false ∧
    litigates.jointPower.established ∧
    ({litigates with management := alone}.jointPower).established false ∧
    ({litigates with subject := .litigation "Az. F6" .no}.jointPower).established false := by decide

theorem common_possession_is_about_things_in_this_pool :
    entitledToPossess.jointPower.established ∧
    ({entitledToPossess with subject := .possession commonAsset .no}.jointPower).established false ∧
    openGuard ({entitledToPossess with subject := .possession commonAsset .unknown}.jointPower) := by decide

theorem one_recipient_suffices_but_emission_is_a_separate_fact :
    declaration.sufficientRecipient.established ∧ declaration.fulfillsAddresseeRequirement.established ∧
    prospectiveReceipt.sufficientRecipient.established ∧ openGuard prospectiveReceipt.fulfillsAddresseeRequirement ∧
    ({declaration with addressee := "Unbeteiligte Person N18"}.sufficientRecipient).established false ∧
    ({declaration with mustBeAddressedToTheTwoSpouses := .no}.sufficientRecipient).established false ∧
    beforeStart.sufficientRecipient.established ∧ beforeStart.fulfillsAddresseeRequirement.established false ∧
    underSoleManagement.fulfillsAddresseeRequirement.established false ∧
    currentSole.sufficientRecipient.established false ∧ currentSole.fulfillsAddresseeRequirement.established := by decide

theorem proper_administration_can_require_each_spouses_cooperation :
    cooperation.obliged.established ∧ otherDirection.obliged.established ∧
    ({cooperation with neededForProperManagementOfThisPool := .no}.obliged).established false ∧
    openGuard ({cooperation with neededForProperManagementOfThisPool := .unknown}.obliged) ∧
    ({cooperation with beneficiary := spouses.first}.obliged).established false := by decide

theorem court_replacement_covers_three_subjects_and_requires_competence_and_unjustified_refusal :
    petition.replacement.established ∧ substitutionProcess.replacement.established ∧ substitutionPersonal.replacement.established ∧
    ({petition with withoutSufficientReason := .no}.replacement).established false ∧
    ({petition with competentFamilyCourt := .no}.replacement).established false ∧
    ({petition with filed := .known 415}.replacement).established false ∧
    earlyPetition.replacement.established false ∧
    openGuard ({earlyPetition with legalFilingContext := .earlier .unknown}.replacement) ∧
    ({earlyPetition with legalFilingContext := .earlier .yes}.replacement).established ∧
    ({substitutionPersonal with cause := .personalTransaction .yes .no}.replacement).established false ∧
    openGuard ({substitutionPersonal with cause := .personalTransaction .yes .unknown}.replacement) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"GV-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "BEABSICHTIGTE-GEMEINSAME-VERFUEGUNG" "Die Verfügung über eine Sache des Gesamtguts ist geplant. Tatsächliche Mitwirkung wird eigenständig geprüft."
    prospective.rules,
  demo "BEIDE-EHEGATTEN-WIRKEN-AN-VERFUEGUNG-MIT" "Die Erklärungen beider Ehegatten sind der konkreten Verfügung über das Gesamtgut zugeordnet."
    disposed.rules,
  demo "RECHTSSTREIT-IM-GEMEINSAMEN-VERWALTUNGSMODUS" "Der Streit bezieht sich auf das Gesamtgut. Die Gemeinschaft verwaltet mangels abweichender vertraglicher Bestimmung gemeinsam."
    litigates.rules,
  demo "RECHTSSTREIT-BEI-ALLEINVERWALTUNG" "Der Streit betrifft das Gesamtgut unter einer belegten alleinigen Verwaltung."
    ({litigates with management := alone}.rules),
  demo "BESITZ-AN-ZUGEORDNETER-SACHE-GEBUEHRT-BEIDEN" "Der Vermögensgegenstand ist als zum Gesamtgut gehörende Sache festgestellt."
    entitledToPossess.rules,
  demo "SACHEIGENSCHAFT-DES-VERMOEGENSGEGENSTANDS-OFFEN" "Der Vermögensgegenstand gehört zum Gesamtgut. Die Einordnung als Sache ist ungeklärt."
    ({entitledToPossess with subject := .possession commonAsset .unknown}.rules),
  demo "ERKLAERUNGSABGABE-GEGENUEBER-EINEM-EHEGATTEN" "Die beiden Ehegatten sind die rechtlich zugeordneten Adressaten. Die Erklärung wird einem von ihnen gegenüber abgegeben."
    declaration.rules,
  demo "ADRESSAT-BEKANNT-ABGABE-OFFEN" "Der vorgesehene Adressat ist einer der Ehegatten. Die tatsächliche Abgabe der Erklärung ist noch offen."
    prospectiveReceipt.rules,
  demo "ABGABE-VOR-ENTSTEHUNG-DER-GUETERGEMEINSCHAFT" "Die Einzelperson wäre heute ausreichender Adressat. Die konkrete Abgabe erfolgte jedoch vor Entstehung der Gütergemeinschaft."
    beforeStart.rules,
  demo "ABGABE-BEI-FRUEHERER-ALLEINVERWALTUNG" "Die Ehegatten verwalten heute gemeinsam. Bei der konkreten Abgabe bestand noch eine Alleinverwaltung."
    underSoleManagement.rules,
  demo "ABGABE-BEI-GEMEINSAMER-VERWALTUNG-VOR-WECHSEL" "Bei Abgabe bestand gemeinschaftliche Verwaltung. Die Verwaltungsform wurde danach geändert."
    currentSole.rules,
  demo "EHEGATTEN-MUESSEN-AN-ERFORDERLICHER-MASSNAHME-MITWIRKEN" "Die konkrete Sicherung ist zur ordnungsmäßigen Verwaltung des Gesamtguts erforderlich. Die Mitwirkungspflichten beider werden geprüft."
    [cooperation.rule,otherDirection.rule],
  demo "ERFORDERLICHKEIT-DER-MASSNAHME-OFFEN" "Die Ehegatten verwalten gemeinsam. Die Erforderlichkeit der vorgeschlagenen Maßnahme bleibt ungeklärt."
    [{cooperation with neededForProperManagementOfThisPool := .unknown}.rule],
  demo "ERSATZ-FUER-VERWALTUNGSGESCHAEFT" "Das Rechtsgeschäft ist zur ordnungsmäßigen Gesamtgutsverwaltung erforderlich und die Zustimmung wird ohne ausreichenden Grund verweigert."
    [petition.rule],
  demo "ERSATZ-FUER-GESAMTGUTSRECHTSSTREIT" "Der notwendige Rechtsstreit betrifft die ordnungsmäßige Gesamtgutsverwaltung. Das zuständige Familiengericht hat den zugehörigen Antrag erhalten."
    [substitutionProcess.rule],
  demo "ERSATZ-DER-ZUSTIMMUNG-FUER-PERSOENLICHE-ANGELEGENHEIT" "Das notwendige persönliche Rechtsgeschäft kann ohne Zustimmung nicht für das Gesamtgut wirken. Die Voraussetzungen der gerichtlichen Ersetzung werden geprüft."
    [substitutionPersonal.rule],
  demo "PERSOENLICHER-VORGANG-WIRKT-AUCH-OHNE-ZUSTIMMUNG" "Das notwendige persönliche Geschäft kann nach geprüftem Sachverhalt auch ohne Zustimmung des anderen Ehegatten für das Gesamtgut wirken."
    [{substitutionPersonal with cause := .personalTransaction .yes .no}.rule],
  demo "ZUSTIMMUNG-AUS-AUSREICHENDEM-GRUND-VERWEIGERT" "Für die Ablehnung der Zustimmung besteht ein als ausreichend beurteilter Grund."
    [{petition with withoutSufficientReason := .no}.rule],
  demo "ZUSTAENDIGKEIT-DES-FAMILIENGERICHTS-OFFEN" "Die Zuordnung des angerufenen Gerichts zum konkreten Ersetzungsantrag ist noch nicht geklärt."
    [{petition with competentFamilyCourt := .unknown}.rule],
  demo "ERSATZANTRAG-VOR-ENTSTEHUNG-DER-GUETERGEMEINSCHAFT" "Der Antrag liegt vor der Entstehung der Gütergemeinschaft, für deren Verwaltung die Zustimmung ersetzt werden soll."
    [earlyPetition.rule],
  demo "FORTWIRKUNG-DES-FRUEHEREN-ANTRAGS-OFFEN" "Der rechtlich frühere Antrag ist belegt. Ob er für die heutige Zustimmungsersetzung fortwirkt, ist offen."
    [{earlyPetition with legalFilingContext := .earlier .unknown}.rule]]

def package : Package :=
  ⟨"community-joint-management","Gemeinschaftliche Verwaltung, Mitwirkung und Ersetzung der Zustimmung (§§ 1450–1452 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointManagementCases
