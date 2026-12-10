import GermanLegalLean.Statutes.BGB.SpousalHealthProcedure

namespace GermanLegalLean.BGB.SpousalHealthCases

open SpousalHealthAuthority SpousalHealthProcedure
open KinshipAndParentage (Event)

private def id : EpisodeId := ⟨⟨"Ehe E81","Nora Hering","Amir Helm"⟩,"Ereignis E229","Nora Hering","Amir Helm"⟩
private def doctor := "Dr. Lene Dieck"
private def matter := "Vorgang V17"

private def firstFile : InitialExercise :=
  ⟨id,"Erste Ausübung E130",doctor,.known 130,.yes,.yes,some ⟨"Bestätigung C132",132,130⟩⟩

private def context (atTime : Tick) : Episode := ⟨id,atTime,105,.yes,.yes,.illness,.yes,.yes,.no,some firstFile⟩
private def examiner (atTime : Tick) : TreatingPhysician := ⟨id,doctor,atTime,.yes⟩

private def chronological : HealthPeriod :=
  ⟨id,doctor,"Bestätigung C132",130,132,340,.yes,.yes⟩

private def laterCertificate : HealthPeriod :=
  ⟨id,"Dr. Irma Heger","Zweitbescheinigung C346",345,346,500,.yes,.yes⟩

private def query (request : SpousalHealthAuthority.Subject) (atTime : Tick := 185) : Review :=
  ⟨context atTime,⟨id,matter,atTime,request⟩,examiner atTime,.absent .yes,.absent .yes,.absent .yes,some chronological⟩

private def consent : Review := query (.medical .examination .consent doctor)
private def prohibit : Review := query (.medical .intervention .prohibit doctor)
private def information : Review := query (.medical .treatment .receiveInformation doctor)

private def service (kind : ContractKind) (facts : Evidence := .yes) : ProviderContract :=
  ⟨id,"Behandlungsvertrag B32","Klinik Mühle",kind,facts⟩

private def concludeHospital : Review := query (.service .conclude (service .hospital))
private def enforceEmergencyCare : Review := query (.service .enforce (service .urgentNursing))
private def liberty : Review := query (.institutional .yes .yes)
private def assertClaim : Review := query (.claim .assert "Versicherer I41" .yes)
private def assignClaim : Review := query (.claim (.assign (service .treatment)) "Versicherer I41" .yes)
private def directPayment : Review := query (.claim (.demandPayment (service .urgentRehabilitation)) "Versicherer I41" .yes)

private def rejection : PrivateBarrierFinding :=
  ⟨id,id.patient,"Erklärung E78",matter,.rejection,.known 120,.yes,
    ⟨id,"Erklärung E78",matter,185,id.spouse,doctor,.no,.yes⟩⟩

private def proxy : PrivateBarrierFinding :=
  ⟨id,id.patient,"Vollmacht P33",matter,.proxy,.known 127,.yes,
    ⟨id,"Vollmacht P33",matter,185,id.spouse,doctor,.yes,.no⟩⟩

private def carer : CareAppointment :=
  ⟨id,"Bestellung B42","Ina Vollmer","Betreuungsgericht Linde",matter,.known 178,.yes,.yes⟩

private def records : RecordsRequest :=
  ⟨id,matter,"Krankenunterlagen zur Untersuchung U15",id.spouse,doctor,.inspect,.yes,none⟩

private def initial : PhysicianInvocation :=
  ⟨id,"Erste Ausübung E130",matter,doctor,id.spouse,.known 130,.yes,.yes,.yes,.yes⟩

private def certificate : WrittenCertificate :=
  ⟨initial.id,"Bestätigung C132",doctor,.known 132,some 130,.yes,.yes⟩

private def presentation : Presentation :=
  ⟨initial.id,certificate.record,id.spouse,.known 133,.yes⟩

private def assurances : WrittenAssurance :=
  ⟨initial.id,id,"Versicherung S134",id.spouse,doctor,.known 134,.yes,.yes⟩

private def handover : DocumentHandover :=
  ⟨initial.id,certificate.record,assurances.record,id.spouse,.known 135⟩

private def procFile : ProceduralFile := ⟨initial,some certificate,some presentation,some assurances,some handover⟩

private def assertedRepeat : ProceduralFile :=
  ⟨{initial with id := "Erneute Ausübung E345",doctor := laterCertificate.doctor,exercise := .known 345},
    some ⟨"Erneute Ausübung E345",laterCertificate.record,laterCertificate.doctor,.known 346,some 345,.yes,.yes⟩,
    none,none,none⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 16500
set_option maxHeartbeats 11000000

theorem causal_inability_and_in_scope_medical_steps_have_distinct_evidence :
    consent.scopeRule.supported ∧ prohibit.scopeRule.supported ∧ information.scopeRule.supported ∧
    {consent with episode.cause := .unconsciousness}.scopeRule.supported ∧
    {consent with episode.cause := .other}.scopeRule.guard.established false ∧
    {consent with episode.legalInabilityDueToCauseAtReview := .no}.scopeRule.guard.established false ∧
    openGuard {consent with episode.legalInabilityDueToCauseAtReview := .unknown}.scopeRule.guard ∧
    (query .outside).scopeRule.guard.established false := by decide

theorem medical_contract_actions_and_illness_claims_require_the_exact_care_scope :
    let wrongRecipient := query (.claim (.assign {service .treatment with caseId.episode := "anderer Vorgang"}) "Versicherer I41" .yes)
    let nonUrgentRecipient := query (.claim (.demandPayment (service .urgentRehabilitation .no)) "Versicherer I41" .yes)
    let kinds : List ContractKind := [.treatment,.hospital,.urgentRehabilitation,.urgentNursing]
    concludeHospital.scopeRule.supported ∧ enforceEmergencyCare.scopeRule.supported ∧
    kinds.all (fun kind => (query (.service .conclude (service kind))).scopeRule.supported &&
      (query (.service .enforce (service kind))).scopeRule.supported &&
      (query (.service .conclude (service kind .no))).scopeRule.guard.established false &&
      (query (.service .enforce (service kind .no))).scopeRule.guard.established false) ∧
    (query (.service .enforce (service .urgentNursing .no))).scopeRule.guard.established false ∧
    assertClaim.scopeRule.supported ∧ assignClaim.scopeRule.supported ∧ directPayment.scopeRule.supported ∧
    (query (.claim .assert "Versicherer I41" .no)).scopeRule.guard.established false ∧
    wrongRecipient.scopeRule.guard.established false ∧ nonUrgentRecipient.scopeRule.guard.established false := by decide

theorem institutional_measure_checks_six_weeks_separately_from_the_six_month_clock :
    liberty.scopeRule.supported ∧
    (query (.institutional .yes .no)).scopeRule.guard.established false ∧
    (query (.institutional .no .yes)).scopeRule.guard.established false ∧
    openGuard (query (.institutional .yes .unknown)).scopeRule.guard ∧
    {liberty with period := some {chronological with lastPermittedTime := 184}}.scopeRule.guard.established false := by decide

theorem disclosure_and_access_require_exact_records_and_treating_physician :
    (records.rule consent).supported ∧
    ({records with action := .releaseFromDuty}.rule consent).supported ∧
    ({records with action := .authorizeTransfer,thirdParty := some "Pflegedienst Kiefernweg"}.rule consent).supported ∧
    ({records with relatesToReviewedHandlingMatter := .no}.rule consent).guard.established false ∧
    ({records with action := .authorizeTransfer}.rule consent).guard.established false ∧
    (records.rule {consent with physician.isTreating := .no}).guard.established false ∧
    (records.rule {consent with episode.spousesLiveApart := .yes}).guard.established false := by decide

theorem specific_knowledge_by_either_addressee_matters_and_unrelated_facts_leave_gaps :
    let rejectionKnown := {consent with rejection := .entry rejection .yes}
    let proxyKnown := {consent with proxy := .entry proxy .yes}
    let noKnowledge := {proxy with knowledge.knownBySpouse := .no}
    let otherMatter := {proxy with matter := "andere Behandlungsangelegenheit"}
    (rejectionKnown.knownBarrier .rejection).established ∧ rejectionKnown.scopeRule.guard.established false ∧
    (proxyKnown.knownBarrier .proxy).established ∧ proxyKnown.scopeRule.guard.established false ∧
    {consent with proxy := .entry noKnowledge .yes}.scopeRule.supported ∧
    openGuard {consent with proxy := .entry noKnowledge .unknown}.scopeRule.guard ∧
    openGuard {consent with proxy := .entry otherMatter .yes}.scopeRule.guard ∧
    openGuard {consent with rejection := .entry {rejection with knowledge.doctor := "anderer Arzt"} .yes}.scopeRule.guard := by decide

theorem existing_appointment_and_ban_on_further_exercise_are_temporally_separate :
    let current := {consent with appointment := .entry carer .yes}
    let past := {consent with appointment := .entry {carer with currentAtReview := .no} .yes}
    let futureCarer := {consent with appointment := .entry {carer with effective := .known 228} .yes}
    (current.appointedCarer true).established ∧ (current.appointedCarer false).established ∧
    current.scopeRule.guard.established false ∧
    (past.appointedCarer true).established false ∧ (past.appointedCarer false).established ∧
    past.scopeRule.guard.established false ∧ futureCarer.scopeRule.supported ∧
    {consent with appointment := .entry {carer with coversThisMatter := .no} .yes}.scopeRule.supported := by decide

theorem expiry_starts_at_the_physicians_determined_onset_and_recovery_works_earlier :
    let last := query consent.item.request 340
    let later := query consent.item.request 341
    let recovered := {consent with episode.legalInabilityDueToCauseAtReview := .no}
    last.scopeRule.supported ∧ later.expiration.established ∧ later.scopeRule.guard.established false ∧
    recovered.recovered.established ∧ recovered.scopeRule.guard.established false ∧
    openGuard {consent with period := some {chronological with onsetWasDeterminedByPhysician := .unknown}}.scopeRule.guard ∧
    openGuard {consent with period := some {chronological with certifiedAt := 186}}.scopeRule.guard := by decide

theorem physician_documentation_duties_are_independent_of_compliance_and_calendar_evidence :
    let unrecorded : ProceduralFile := {invocation := initial}
    let initialWithoutPeriod := {consent with period := none,episode.initialExercise := some {firstFile with certificate := none}}
    (initial.dutyRules initialWithoutPeriod).all (·.supported) ∧
    (unrecorded.rules initialWithoutPeriod).any (fun row =>
      row.id == "physician-confirmed-conditions-and-latest-onset-in-writing" && openGuard row.guard) ∧
    ({initial with initialDocumentationForThisEpisode := .no}.dutyRules consent).all (fun row => row.guard.established false) ∧
    (procFile.rules consent).all (·.supported) ∧
    (handover.completed certificate assurances initial consent).established ∧
    ({handover with assurance := "falsches Dokument"}.completed certificate assurances initial consent).established false ∧
    ({handover with handedOver := .known 133}.completed certificate assurances initial consent).established false := by decide

theorem historical_marriage_and_the_same_first_certificate_are_needed_for_documentation_and_expiry :
    let priorWedding := {consent with episode.weddingAt := 131}
    let after := query consent.item.request 370
    let triedAgain := {after with period := some laterCertificate}
    (initial.dutyRules priorWedding).all (fun row => row.guard.established false) ∧
    (certificate.completed initial priorWedding certifySource).established false ∧
    (initial.dutyRules {consent with episode.initialExercise := some {firstFile with marriageExistedAtExercise := .no}}).all
      (fun row => row.guard.established false) ∧
    after.expiration.established ∧ after.scopeRule.guard.established false ∧
    openGuard triedAgain.scopeRule.guard ∧
    (assertedRepeat.invocation.dutyRules triedAgain).all (fun row => row.guard.established false) ∧
    (fun s => (s.completed assertedRepeat.invocation triedAgain certifySource).established false)
      (assertedRepeat.certificate.getD certificate) ∧
    {consent with physician.doctor := "Neue behandelnde Ärztin"}.scopeRule.supported := by decide

theorem completed_marital_documentation_remains_a_fact_after_the_marriage_ends :
    let afterMarriage := {consent with episode.marriageLegallyExistsAtReview := .no}
    afterMarriage.scopeRule.guard.established false ∧
    (procFile.rules afterMarriage).all (·.supported) ∧
    (handover.completed certificate assurances initial afterMarriage).established := by decide

theorem written_assurance_is_documented_separately_from_actual_exclusions :
    let apart := {consent with episode.spousesLiveApart := .yes}
    (assurances.noEarlierExerciseStated initial apart).established ∧
    (assurances.noExclusionStated initial apart).established ∧
    apart.scopeRule.guard.established false ∧
    ({assurances with writtenNoEarlierExerciseForThisEpisode := .no}.noEarlierExerciseStated initial consent).established false ∧
    ({assurances with writtenNoStatutoryExclusion := .no}.noExclusionStated initial consent).established false := by decide

theorem corresponding_rules_apply_only_to_the_proper_health_subject :
    (CorrespondingRule.wishes.applies assertClaim).established ∧
    (CorrespondingRule.patientDirective.applies consent).established ∧
    (CorrespondingRule.discussion.applies prohibit).established ∧
    (CorrespondingRule.medicalApproval.applies consent).established ∧
    (CorrespondingRule.institutionalApproval.applies liberty).established ∧
    (CorrespondingRule.institutionalApproval.applies consent).established false ∧
    (CorrespondingRule.medicalApproval.applies enforceEmergencyCare).established false ∧
    (CorrespondingRule.patientDirective.applies {consent with episode.spousesLiveApart := .yes}).established false := by decide

private def demo (id description : String) (r : Review) (extra : List (Branch String) := []) : PackageCase :=
  ⟨"SH-" ++ id,description,r.scopeRule :: extra,some r.item.atTime,[],[]⟩

def cases : List PackageCase := [
  demo "MEDICAL-CONSENT" "Die medizinisch bedingte rechtliche Unfähigkeit betrifft eine konkrete Untersuchung. Voraussetzungen und Fehlerfreiheit der Vertretungsakte sind für den Fall belegt."
    consent (correspondingRules consent),
  demo "MEDICAL-PROHIBITION" "Der Ehegatte ist für die konkrete Untersagung eines ärztlichen Eingriffs zuständig. Die Patientenentscheidung und gerichtliche Genehmigung werden entsprechend zugeordnet."
    prohibit (correspondingRules prohibit),
  demo "RECEIVES-MEDICAL-INFORMATION" "Der Ehegatte möchte die ärztliche Aufklärung zu einer konkret bezeichneten Behandlung entgegennehmen."
    information,
  demo "NO-MEDICAL-INABILITY" "Der Patient kann die konkrete Angelegenheit nach rechtlichem Befund selbst besorgen."
    {consent with episode.legalInabilityDueToCauseAtReview := .no}
    [{prohibit with episode.legalInabilityDueToCauseAtReview := .no}.scopeRule],
  demo "MEDICAL-INABILITY-OPEN" "Es fehlen Feststellungen zur rechtlichen Unfähigkeit für die konkrete Erklärung."
    {consent with episode.legalInabilityDueToCauseAtReview := .unknown}
    [{information with episode.legalInabilityDueToCauseAtReview := .unknown}.scopeRule],
  demo "HOSPITAL-CONTRACT" "Die Ableitung betrifft den Abschluss eines konkret zugeordneten Krankenhausvertrags."
    concludeHospital (correspondingRules concludeHospital),
  demo "TREATMENT-AND-REHABILITATION-CONTRACTS" "Der geltend gemachte Behandlungsvertrag und der Vertrag für eine eilige Rehabilitationsmaßnahme werden nach ihren jeweils erfassten Vorgängen beurteilt."
    (query (.service .conclude (service .treatment)))
    [(query (.service .enforce (service .treatment))).scopeRule,(query (.service .conclude (service .urgentRehabilitation))).scopeRule,
     (query (.service .enforce (service .urgentRehabilitation))).scopeRule],
  demo "EMERGENCY-CARE-CONTRACT" "Der Ehegatte möchte den Vertrag über eine dringende Pflegemaßnahme durchsetzen."
    enforceEmergencyCare,
  demo "NONURGENT-NURSING" "Die Pflegemaßnahme, für die der Vertrag durchgesetzt werden soll, ist ausdrücklich nicht eilig."
    (query (.service .enforce (service .urgentNursing .no))),
  demo "INSTITUTIONAL-WITHIN-SIX-WEEKS" "Die konkrete Maßnahme im Krankenhaus ist nach § 1831 Absatz 4 eingeordnet. Die rechtlich bestimmte Dauer überschreitet sechs Wochen nicht."
    liberty (correspondingRules liberty),
  demo "INSTITUTIONAL-LONGER" "Die Zuständigkeit für eine achtwöchige Maßnahme nach § 1831 Absatz 4 wird geprüft."
    (query (.institutional .yes .no)),
  demo "ILLNESS-CLAIM" "Der beim Versicherer geltend gemachte Anspruch steht dem vertretenen Ehegatten aus Anlass seiner Erkrankung zu."
    assertClaim (correspondingRules assertClaim),
  demo "ILLNESS-CLAIM-REFUTED" "Die geltend gemachte Forderung steht dem Patienten nicht aus Anlass dieser Erkrankung zu."
    (query (.claim .assert "Versicherer I41" .no)),
  demo "ASSIGN-ILLNESS-CLAIM" "Der Ehegatte tritt den einschlägigen Anspruch an den Leistungserbringer des zugeordneten Behandlungsvertrags ab."
    assignClaim,
  demo "PAY-REHABILITATION-PROVIDER" "Der Ehegatte verlangt Zahlung an den konkret zugeordneten Leistungserbringer für eine dringende Rehabilitation."
    directPayment,
  demo "WRONG-PAYMENT-PROVIDER" "Der Leistungserbringer gehört einem anderen Krankheitsvorgang an."
    (query (.claim (.demandPayment {service .treatment with caseId.episode := "Anderer Vorgang"}) "Versicherer I41" .yes))
    [(query (.claim (.assign {service .treatment with caseId.episode := "Anderer Vorgang"}) "Versicherer I41" .yes)).scopeRule],
  demo "RECORDS-THREE-LEGAL-EFFECTS" "Arzt, Unterlagen, vertretender Ehegatte und mögliche Datenempfängerin sind konkret zugeordnet."
    consent [({records with action := .releaseFromDuty}.rule consent),records.rule consent,
      ({records with action := .authorizeTransfer,thirdParty := some "Pflegedienst Kiefernweg"}.rule consent)],
  demo "RECORDS-OTHER-HEALTH-MATTER" "Ein Teil der begehrten Unterlagen betrifft eine andere Angelegenheit außerhalb der geprüften Vertretungsbefugnis."
    consent [({records with relatesToReviewedHandlingMatter := .no}.rule consent),
      ({records with action := .releaseFromDuty,relatesToReviewedHandlingMatter := .no}.rule consent),
      ({records with
        action := .authorizeTransfer,thirdParty := some "Pflegedienst Kiefernweg",
        relatesToReviewedHandlingMatter := .no}.rule consent)],
  let apart := {consent with episode.spousesLiveApart := .yes}
  demo "SPOUSES-APART" "Die Ehegatten leben rechtlich getrennt."
    apart apart.exclusionRules,
  let opposed := {consent with rejection := .entry rejection .yes}
  demo "PHYSICIAN-KNOWS-REJECTION" "Die behandelnde Ärztin weiß, dass der Patient die Vertretung gerade durch seinen Ehegatten abgelehnt hat."
    opposed opposed.exclusionRules,
  let mandated := {consent with proxy := .entry proxy .yes}
  demo "SPOUSE-KNOWS-PROXY" "Der Ehegatte kennt die Vollmacht für eine dritte Person. Sie erfasst dieselbe Angelegenheit."
    mandated mandated.exclusionRules,
  let notKnown := {consent with proxy := .entry {proxy with knowledge.knownBySpouse := .no} .yes}
  demo "PROXY-CLEARLY-UNKNOWN-TO-BOTH" "Das Bestehen der einschlägigen Vollmacht ist festgestellt. Ihr Fehlen in der Kenntnis sowohl des vertretenden Ehegatten als auch der behandelnden Ärztin ist ausdrücklich belegt."
    notKnown notKnown.exclusionRules,
  let fileGap := {consent with proxy := .entry {proxy with knowledge.knownBySpouse := .unknown} .yes}
  demo "PROXY-KNOWLEDGE-OPEN" "Ob der Ehegatte von der einschlägigen Vollmacht wusste, blieb offen."
    fileGap fileGap.exclusionRules,
  let appointed := {consent with appointment := .entry carer .yes}
  demo "CARER-NOW-APPOINTED" "Die gerichtliche Betreuung ist im einschlägigen Aufgabenkreis zum Stichtag bestellt."
    appointed appointed.exclusionRules,
  let outside := {consent with appointment := .entry {carer with coversThisMatter := .no} .yes}
  demo "CARER-DIFFERENT-MATTER" "Die gerichtlich bestellte Betreuung betrifft einen anderen Aufgabenkreis."
    outside outside.exclusionRules,
  let later := query consent.item.request 341
  demo "AFTER-CALENDAR-LIMIT" "Seit dem ärztlich bescheinigten spätesten Eintritt sind nach dem im Fall rechtlich bestimmten Fristmaßstab mehr als sechs Monate verstrichen."
    later later.exclusionRules,
  let last := query consent.item.request 340
  demo "EXACTLY-CALENDAR-LIMIT" "Der Prüfzeitpunkt liegt auf der rechtlich festgestellten Höchstmarke. Die Grenze von mehr als sechs Monaten ist noch nicht überschritten."
    last last.exclusionRules,
  let recovered := {consent with episode.legalInabilityDueToCauseAtReview := .no}
  demo "PATIENT-RECOVERED" "Der Patient kann die Angelegenheit wieder selbständig besorgen, bevor die zeitliche Höchstgrenze erreicht ist."
    recovered recovered.exclusionRules,
  let noPeriod := {consent with period := none,episode.initialExercise := some {firstFile with certificate := none}}
  demo "INITIAL-PAPERWORK-OPEN" "Die ärztliche Dokumentationspflicht ist ausgelöst. Die tatsächliche Vorlage, Versicherung und Übergabe sind nicht festgestellt. Der Fristbefund bleibt offen."
    noPeriod (noPeriod.exclusionRules ++ ({invocation := initial} : ProceduralFile).rules noPeriod),
  demo "PAPERWORK-COMPLETE" "Die schriftliche Bestätigung, die Vorlage mit Erklärung, beide Versicherungen und die Aushändigung sind zeitlich zugeordnet."
    consent (procFile.rules consent),
  let premarital := {consent with episode.weddingAt := 131}
  demo "PREMARITAL-INVOCATION" "Die Ehe besteht am Stichtag. Die behauptete erste Inanspruchnahme lag aber vor der Eheschließung."
    premarital (procFile.rules premarital),
  let afterMarriage := {consent with episode.marriageLegallyExistsAtReview := .no}
  demo "PAST-PAPERWORK-AFTER-DIVORCE" "Die ordnungsgemäße Erstdokumentation stammt aus der Zeit der Ehe. Bei der späteren Bewertung ist die Ehe bereits rechtskräftig geschieden."
    afterMarriage (procFile.rules afterMarriage),
  let otherwiseExpired := query consent.item.request 370
  let changedDoctor := {otherwiseExpired with period := some laterCertificate}
  demo "LATER-CERTIFICATE-DOES-NOT-RESET-SAME-EPISODE" "Die für die erste Ausübung dokumentierte Frist endete bereits. Die nachträgliche Bescheinigung eines anderen Arztes trägt für diesen Krankheitsvorgang weder einen Neubeginn noch eine zweite Erstdokumentationspflicht."
    changedDoctor (changedDoctor.exclusionRules ++ assertedRepeat.rules changedDoctor),
  demo "PAPERWORK-WRONG-PART" "Der Arzt hat eine andere schriftliche Versicherung ausgehändigt als diejenige aus diesem Vorgang."
    consent ({procFile with handover := some {handover with assurance := "falsches Dokument"}}.rules consent)
]

def package : Package :=
  ⟨"spousal-health-authority","Gesetzliche Ehegattenvertretung in Gesundheitssorge (§ 1358 BGB)",cases⟩

end GermanLegalLean.BGB.SpousalHealthCases
