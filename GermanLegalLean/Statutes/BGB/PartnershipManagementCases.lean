import GermanLegalLean.Statutes.BGB.PartnershipManagementExit
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipManagementCases

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipManagement PartnershipManagementExit
open PartnershipFormationAndSeatCases (subject formation active foundingMembers time isOpen)
open PerformanceBreach (Occurrence)

def ballot (who : String) (atTime : Tick) : Ballot :=
  ⟨who,.yes,.yes,.found (time (who ++ " stimmt der konkret geprüften Sache zu") atTime),.yes,.unknown⟩
def chosen : Resolution := ⟨subject,"Anschaffung V-4",time "Der Beschluss über V-4 wird geprüft" 26,foundingMembers 26,
  [ballot "Alma" 22,ballot "Béa" 22,ballot "Caro" 24],.yes⟩
def excludedCaro : Ballot := {ballot "Caro" 25 with eligibleInThisDecision := .no,choice := .noVote}
def noCaro : Ballot := {ballot "Caro" 25 with choice := .no}
def voteDefault := DefaultReview.noOperativeDeviation subject (.chapter .section714) 26 .yes

def normalManagers : ManagementAt := ⟨foundingMembers 29,29,.statutoryAll (.noOperativeDeviation subject (.chapter .section715) 29 .yes)⟩
def managersNamed : Appointment := ⟨subject,formation.founded,["Alma","Béa"],.yes,.yes,.unknown,.unknown,.unknown⟩
def collectiveManagers : ManagementAt := {normalManagers with rule := .assignedSeveralInResidualDoubt managersNamed .yes}
def individualManagers : ManagementAt := {normalManagers with rule := .assignedIndividually managersNamed}
def ordinary : Transaction := ⟨subject,"Kauf von Ersatzmaterial M-1",29,.ordinary,.yes⟩
def exceptional : Transaction := ⟨subject,chosen.motion,29,.extraordinary,.yes⟩
def jointlyGranted : ParticipationFile := ⟨subject,ordinary.matter,29,[⟨"Alma",.yes,.no,.no⟩,⟨"Béa",.yes,.no,.no⟩,⟨"Caro",.yes,.no,.no⟩]⟩
def unavailableB : Participation := ⟨"Béa",.no,.no,.yes⟩
def managerAbsence : ParticipationFile := {jointlyGranted with rows := [⟨"Alma",.yes,.no,.no⟩,unavailableB]}
def managerRefusal : ParticipationFile := {managerAbsence with rows := [⟨"Alma",.yes,.no,.no⟩,{unavailableB with affirmedRefusalForSameBusiness := .yes}]}
def allUnavailable : ParticipationFile := {managerAbsence with rows := [⟨"Alma",.no,.no,.yes⟩,unavailableB]}
def danger : DangerReview := ⟨subject,ordinary.matter,29,.yes,.yes⟩
def objection : Objection := ⟨subject,ordinary.matter,"Béa","Alma",time "Béas rechtlicher Widerspruch geht ein" 27,.yes,.unknown⟩
def earlyEnd : EmergencyExclusion := ⟨subject,"Vertragsklausel E-3",formation.founded,.yes⟩

def removalDecision : Resolution := {chosen with
  motion := "Entzug Einkauf"
  adopted := time "Die anderen Gesellschafter fassen den Beschluss" 26
  ballots := [ballot "Béa" 22,ballot "Caro" 24]}
def ground : ImportantGround := ⟨subject,.management,"Alma",removalDecision.motion,"Grobe Pflichtverletzung im Einkauf",28,.grossBreach,.yes⟩
def removal : Deprivation := ⟨subject,"Alma",removalDecision.motion,.management,.limited "Einkauf",
  removalDecision,ground,time "Der partielle Entzug wird wirksam" 28,.yes,.yes,.yes,.unknown⟩
def inability := {removal with ground := {ground with kind := .inability,subject := "Rechtlich beurteilte Unfähigkeit zur Geschäftsführung im Einkauf"}}
def resignationGround : ImportantGround := ⟨subject,.management,"Alma","Kündigung K7","Unzumutbarkeit der fortgesetzten Geschäftsführung",35,.other,.yes⟩
def quit : Resignation := ⟨subject,"Alma","Kündigung K7",.whole,time "Alma erklärt ihre Geschäftsführungskündigung" 32,
  time "Die Gesellschaft erhält die Führungskündigung" 35,resignationGround,.yes,.yes,.no,.no,.yes,.unknown⟩
def justifiedTiming := {quit with preciselyThisTimingHasImportantGround := .yes}
def actualDamage : UntimelyDamage := ⟨subject,quit.noticeId,"Ausfall der Ersatzorganisation",time "Konkreter ursächlicher Schaden" 41,.yes,.unknown⟩

set_option maxRecDepth 26000
set_option maxHeartbeats 100000000

theorem unanimity_checks_the_actual_entitled_members_and_the_extraordinary_subject :
    (chosen.unanimouslyAdopted active voteDefault).established ∧
    ({chosen with ballots := [ballot "Alma" 22,ballot "Béa" 22,excludedCaro]}.unanimouslyAdopted active voteDefault).established ∧
    ({chosen with ballots := [ballot "Alma" 22,ballot "Béa" 22,noCaro]}.unanimouslyAdopted active voteDefault).established false ∧
    isOpen ({chosen with ballots := [ballot "Alma" 22,ballot "Béa" 22]}.unanimouslyAdopted active voteDefault) ∧
    (normalManagers.statutoryMemberPower active "Alma").established ∧
    (normalManagers.statutoryMemberDuty active "Alma").established ∧
    (ordinary.ordinaryManagementScope normalManagers active).established ∧
    (exceptional.needsMembersResolution normalManagers active).established ∧
    (exceptional.extraordinaryResolution normalManagers active chosen .unknown).established := by decide +kernel

theorem ordinary_cooperation_and_the_two_emergency_paths_use_different_fact_patterns :
    (ordinary.jointlyAgreed normalManagers active jointlyGranted "Alma").established ∧
    (ordinary.jointlyAgreed collectiveManagers active jointlyGranted "Alma").established ∧
    (ordinary.urgentManagerAction collectiveManagers active managerAbsence danger "Alma").established ∧
    ({ordinary with kind := .constitution}.urgentManagerAction collectiveManagers active managerAbsence danger "Alma").established false ∧
    isOpen ({ordinary with kind := .extraordinary}.urgentManagerAction collectiveManagers active managerAbsence danger "Alma") ∧
    (ordinary.urgentManagerAction collectiveManagers active managerRefusal danger "Alma").established false ∧
    (ordinary.memberEmergencyPower collectiveManagers active allUnavailable danger "Caro").established ∧
    (ordinary.memberEmergencyPower collectiveManagers active managerAbsence danger "Caro").established false ∧
    (ordinary.memberEmergencyPower collectiveManagers active allUnavailable {danger with dangerToCompanyOrEstateIfThisBusinessWaits := .no} "Caro").established false ∧
    (earlyEnd.invalid active 29).established := by decide +kernel

theorem a_later_objection_has_no_effect_on_already_timed_management_action :
    (ordinary.otherManagerMayObject individualManagers active "Alma" "Béa").established ∧
    (objection.mustLeaveBusinessUndone ordinary individualManagers active).established ∧
    (objection.mustLeaveBusinessUndone ordinary collectiveManagers active).established false ∧
    ({objection with reached := time "Widerspruch nach dem maßgeblichen Zeitpunkt" 32}.mustLeaveBusinessUndone ordinary individualManagers active).established false ∧
    isOpen ({objection with reached := time "Widerspruch bei derselben Zeitmarke" 29}.mustLeaveBusinessUndone ordinary individualManagers active) := by decide +kernel

theorem deprivation_by_the_others_and_resignation_by_the_manager_have_separate_effects :
    (removal.managementRemoved active).established ∧ (inability.managementRemoved active).established ∧
    (removal.effect active .externalRepresentation deprivationSource).established false ∧
    (quit.canEndManagement active (foundingMembers 35)).established ∧
    (quit.permittedTiming active (foundingMembers 35)).established false ∧
    (actualDamage.owed quit active (foundingMembers 35)).established ∧
    (justifiedTiming.permittedTiming active (foundingMembers 35)).established ∧
    (actualDamage.owed justifiedTiming active (foundingMembers 35)).established false ∧
    (quit.operativeDespiteWaiver active (foundingMembers 35)).established := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "714-715-BESCHLUSS-UND-GESCHÄFT" "Die Gesellschafter stimmen über ein außergewöhnliches Geschäft ab. Die Variante mit fehlendem Stimmrecht unterscheidet den tatsächlich erforderlichen Mitgliederkreis und die nachgewiesene Zustimmung." 29 [
    result "einstimmiger-beschluss" "Die Zustimmung aller rechtlich stimmberechtigten Mitglieder trägt diesen Beschluss" [unanimousSource]
      ({chosen with ballots := [ballot "Alma" 22,ballot "Béa" 22,excludedCaro]}.unanimouslyAdopted active voteDefault),
    result "gesetzliche-befugnis" "Im gesetzlichen Ausgangsfall gehört Alma zu den geschäftsführungsbefugten Gesellschaftern" [managementPowerSource]
      (normalManagers.statutoryMemberPower active "Alma"),
    result "gesetzliche-pflicht" "Für Alma wird nach der gesetzlichen Ausgangsregel auch die Geschäftsführungspflicht geprüft" [managementDutySource]
      (normalManagers.statutoryMemberDuty active "Alma"),
    result "gewöhnlich" "Der konkret gewöhnliche Materialkauf fällt in den sachlichen Geschäftsführungsbereich" [ordinarySource]
      (ordinary.ordinaryManagementScope normalManagers active),
    result "außergewöhnlich" "Der für dieses bestimmte außergewöhnliche Geschäft erforderliche Beschluss aller Gesellschafter liegt vor" [exceptionalSource]
      (exceptional.extraordinaryResolution normalManagers active chosen .unknown)],
  demo "715-715A-ZUSTIMMUNG-GEFAHR-WIDERSPRUCH" "Die Varianten betreffen gewöhnliche gemeinsame Mitwirkung, nicht erreichbare Mitgeschäftsführende, wirksamen Widerspruch in Einzelgeschäftsführung und schließlich die belegte Verhinderung sämtlicher tatsächlich bestimmter Geschäftsführender." 29 [
    result "gemeinsame-mitwirkung" "Die geschäftsführungsbefugten Gesellschafter haben beim gewöhnlichen Materialkauf wirksam gemeinsam mitgewirkt"
      [jointSource] (ordinary.jointlyAgreed normalManagers active jointlyGranted "Alma"),
    result "vertraglicher-zweifel" "Bei wirksamer Zuweisung an mehrere Mitglieder und rechtlich relevantem Zweifel gilt der gemeinsame Weg für diese Mitglieder"
      [assignedJointSource] (ordinary.jointlyAgreed collectiveManagers active jointlyGranted "Alma"),
    result "eilfall-befugte-person" "Die bereits geschäftsführungsbefugte Person darf bei konkret drohendem Schaden und nicht erreichbarer Mitwirkung allein handeln"
      [managerDangerSource] (ordinary.urgentManagerAction collectiveManagers active managerAbsence danger "Alma"),
    result "verweigerung" "Die ausdrücklich verweigerte Zustimmung einer mitgeschäftsführungsbefugten Person steht der gewöhnlichen Notbefugnis der ebenfalls Geschäftsführenden nicht entgegen"
      [managerDangerSource] (ordinary.urgentManagerAction collectiveManagers active managerRefusal danger "Alma"),
    result "widerspruchsrecht" "Béa darf im Fall tatsächlicher Einzelgeschäftsführungsbefugnis dem von Alma beabsichtigten Geschäft widersprechen"
      [objectionSource] (ordinary.otherManagerMayObject individualManagers active "Alma" "Béa"),
    result "unterlassen" "Der konkrete wirksame Widerspruch begründet die Pflicht, das Geschäft intern zu unterlassen"
      [stopSource] (objection.mustLeaveBusinessUndone ordinary individualManagers active),
    result "notbefugnis-weiteres-mitglied" "Auch Caro darf bei Verhinderung aller geschäftsführungsbefugten Mitglieder und drohender Gefahr die geeignete Notmaßnahme treffen"
      [emergencySource] (ordinary.memberEmergencyPower collectiveManagers active allUnavailable danger "Caro"),
    result "gesetzliche-grenze" "Ein gesellschaftsvertraglicher Ausschluss dieser gesetzlichen Notgeschäftsführungsbefugnis ist unwirksam"
      [mandatoryEmergencySource] (earlyEnd.invalid active 29)],
  demo "715-ENTZUG-UND-KÜNDIGUNG" "Die übrigen Beteiligten beschließen einen aus wichtigem Grund konkret begrenzten Entzug. In der getrennten Kündigungsvariante bleiben Gesetzesgrund, Zeitpunkt, tatsächlicher Schaden und früherer Verzicht eigenständig." 41 [
    result "teilentzug" "Die anderen Mitglieder können den bezeichneten Bereich der Geschäftsführung bei belegtem wichtigem Grund entziehen"
      [deprivationSource,grossViolationSource] (removal.managementRemoved active),
    result "unfähigkeit" "Die rechtlich erkannte Unfähigkeit zur ordnungsgemäßen Führung dieses Bereichs trägt den Entzug als wichtigen Grund"
      [inabilitySource] (inability.managementRemoved active),
    result "ausgeübte-kündigung" "Das geschäftsführende Mitglied hat sein Kündigungsrecht aus konkret festgestelltem wichtigem Grund ausgeübt"
      [resignationSource] (quit.canEndManagement active (foundingMembers 35)),
    result "ausnahme-zum-zeitpunkt" "Ein eigens festgestellter wichtiger Grund zu diesem Zeitpunkt erlaubt die Kündigung im tatsächlich gewählten Zeitpunkt"
      [resignationTimingSource] (justifiedTiming.permittedTiming active (foundingMembers 35)),
    result "schadensersatz-zur-unzeit" "Der nachgewiesene Schaden aufgrund der unzeitigen Kündigung ist unter den festgestellten Voraussetzungen zu ersetzen"
      [resignationDamageSource] (actualDamage.owed quit active (foundingMembers 35)),
    result "kündigungsverzicht" "Der vorangegangene Kündigungsverzicht beseitigt das bei diesem Ereignis aus wichtigem Grund zulässige Recht nicht"
      [resignationWaiverSource] (quit.operativeDespiteWaiver active (foundingMembers 35))]]

def package : Package := ⟨"partnership-management","Beschlussfassung, Geschäftsführung und Notbefugnisse nach §§ 714–715a BGB",cases⟩

end GermanLegalLean.BGB.PartnershipManagementCases
