import GermanLegalLean.Statutes.BGB.MarriageImpediments

namespace GermanLegalLean.BGB.SpousalHealthAuthority

open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev medicalConsentSource := "bgb.1358.1.1.1.consent-to-medical-measure"
abbrev medicalProhibitionSource := "bgb.1358.1.1.1.prohibit-medical-measure"
abbrev receiveInformationSource := "bgb.1358.1.1.1.receive-medical-information"
abbrev contractSource := "bgb.1358.1.1.2.conclude-treatment-or-urgent-care-contract"
abbrev enforceSource := "bgb.1358.1.1.2.enforce-treatment-or-urgent-care-contract"
abbrev libertySource := "bgb.1358.1.1.3.decision-on-limited-institutional-measure"
abbrev claimSource := "bgb.1358.1.1.4.assert-patients-illness-related-claim"
abbrev assignmentSource := "bgb.1358.1.1.4.assign-claim-to-qualified-provider"
abbrev paymentSource := "bgb.1358.1.1.4.demand-payment-to-qualified-provider"
abbrev confidentialitySource := "bgb.1358.2.1.treating-physician-released-from-confidentiality"
abbrev recordsSource := "bgb.1358.2.2.review-affected-medical-records"
abbrev recordTransferSource := "bgb.1358.2.2.authorize-disclosure-of-affected-records"
abbrev separationSource := "bgb.1358.3.1.1.living-apart-excludes-authority"
abbrev rejectionSource := "bgb.1358.3.1.2a.known-rejection-of-this-spouse"
abbrev proxySource := "bgb.1358.3.1.2b.known-power-of-attorney-within-scope"
abbrev activeCareSource := "bgb.1358.3.1.3.existing-carer-within-scope"
abbrev recoverySource := "bgb.1358.3.1.4.loss-of-initial-conditions"
abbrev expirySource := "bgb.1358.3.1.4.more-than-six-months-since-certified-onset"
abbrev certifySource := "bgb.1358.4.1.1.written-confirmation-of-conditions-and-onset"
abbrev presentSource := "bgb.1358.4.1.2.present-confirmation-and-written-declaration"
abbrev earlierAssuranceSource := "bgb.1358.4.1.3a.obtain-written-assurance-of-no-previous-exercise"
abbrev noExclusionAssuranceSource := "bgb.1358.4.1.3b.obtain-written-assurance-of-no-exclusion"
abbrev handoverSource := "bgb.1358.4.2.hand-over-confirmation-and-assurance"
abbrev careBarSource := "bgb.1358.5.1.no-exercise-after-relevant-carer-is-appointed"
abbrev wishesSource := "bgb.1358.6.1.corresponding-patients-wishes-and-presumed-will"
abbrev directiveSource := "bgb.1358.6.1.corresponding-patient-directive-and-treatment-will"
abbrev discussionSource := "bgb.1358.6.1.corresponding-conversation-on-patient-will"
abbrev medicalApprovalSource := "bgb.1358.6.1.corresponding-approval-for-medical-decisions"
abbrev libertyApprovalSource := "bgb.1358.6.1.corresponding-approval-for-institutional-measure"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

inductive MedicalKind where
  | examination | treatment | intervention
  deriving BEq, Repr

inductive MedicalAct where
  | consent | prohibit | receiveInformation
  deriving BEq, Repr

inductive ContractKind where
  | treatment | hospital | urgentRehabilitation | urgentNursing
  deriving BEq, Repr

inductive ContractAct where
  | conclude | enforce
  deriving BEq, Repr

structure EpisodeId where
  marriage : Key
  episode : String
  patient : String
  spouse : String
  deriving BEq, Repr

structure ProviderContract where
  caseId : EpisodeId
  contract : String
  provider : String
  kind : ContractKind
  legallyQualifiesUnderNumberTwo : Evidence := .unknown
  deriving Repr

def ProviderContract.qualification (c : ProviderContract) (episode : EpisodeId) (source : String) : Guard := .all [
  .check "Konkreter Vertrag und Anbieter gehören zum gleichen vertretenen Ehegatten und Krankheitsvorgang"
    (c.caseId == episode && !c.provider.isEmpty && !c.contract.isEmpty),
  fact source (match c.kind with
    | .treatment => "Es handelt sich um den bezeichneten Behandlungsvertrag"
    | .hospital => "Es handelt sich um den bezeichneten Krankenhausvertrag"
    | .urgentRehabilitation => "Der Vertrag betrifft eine eilige Maßnahme der Rehabilitation"
    | .urgentNursing => "Der Vertrag betrifft eine eilige Pflegemaßnahme") c.legallyQualifiesUnderNumberTwo]

inductive ClaimAct where
  | assert | assign (receiver : ProviderContract) | demandPayment (receiver : ProviderContract)
  deriving Repr

inductive Subject where
  | medical (kind : MedicalKind) (action : MedicalAct) (physician : String)
  | service (action : ContractAct) (contract : ProviderContract)
  | institutional (classifiedUnder1831Four : Evidence) (withinSixWeeks : Evidence)
  | claim (action : ClaimAct) (debtor : String) (patientsIllnessRelatedClaim : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Subject.source : Subject → String
  | .medical _ .consent _ => medicalConsentSource
  | .medical _ .prohibit _ => medicalProhibitionSource
  | .medical _ .receiveInformation _ => receiveInformationSource
  | .service .conclude _ => contractSource
  | .service .enforce _ => enforceSource
  | .institutional .. => libertySource
  | .claim .assert .. => claimSource
  | .claim (.assign _) .. => assignmentSource
  | .claim (.demandPayment _) .. => paymentSource
  | .outside | .unknown | .disputed => medicalConsentSource

def Subject.covered (s : Subject) (episode : EpisodeId) (source : String) : Guard :=
  match s with
  | .medical _ _ physician => .check "Die bezeichnete ärztliche Maßnahme ist einem Arzt zugeordnet" !physician.isEmpty
  | .service _ contract => contract.qualification episode source
  | .institutional classified short => .all [
    fact source "Genau diese Maßnahme ist nach § 1831 Absatz 4 als einschlägig eingeordnet" classified,
    fact source "Die Dauer im konkret geprüften Fall überschreitet die rechtlich bestimmte Grenze von sechs Wochen nicht" short]
  | .claim action debtor entitled => .all [
    .check "Der in Anspruch genommene Dritte ist bezeichnet" (!debtor.isEmpty && debtor != episode.patient && debtor != episode.spouse),
    fact source "Der Anspruch gegen diesen Dritten steht dem vertretenen Ehegatten aus Anlass genau dieser Erkrankung zu" entitled,
    match action with
    | .assert => .top
    | .assign receiver | .demandPayment receiver => receiver.qualification episode source]
  | .outside => .bottom
  | .unknown => gap source "Die konkrete Angelegenheit ist einem bezeichneten gesetzlichen Aufgabentyp zugeordnet"
  | .disputed => fact source "Der gesetzliche Aufgabentyp der konkreten Angelegenheit ist streitig" .disputed

def Subject.conclusion : Subject → String
  | .medical _ .consent _ => "Der Ehegatte darf im geprüften Umfang in die konkrete ärztliche Maßnahme einwilligen."
  | .medical _ .prohibit _ => "Der Ehegatte darf im geprüften Umfang die konkrete ärztliche Maßnahme untersagen."
  | .medical _ .receiveInformation _ => "Der Ehegatte darf die der konkreten Maßnahme zugeordnete ärztliche Aufklärung entgegennehmen."
  | .service .conclude _ => "Der Ehegatte darf im geprüften Umfang den bezeichneten Vertrag für den Patienten abschließen."
  | .service .enforce _ => "Der Ehegatte darf den bezeichneten Vertrag für den Patienten durchsetzen."
  | .institutional .. => "Der Ehegatte ist gesetzlich im geprüften zeitlichen Umfang für die Entscheidung über die Maßnahme nach § 1831 Absatz 4 zuständig."
  | .claim .assert .. => "Der Ehegatte kann den bezeichneten Anspruch gegen den Dritten geltend machen."
  | .claim (.assign _) .. => "Der Ehegatte kann den bezeichneten Anspruch an den zugeordneten Leistungserbringer abtreten."
  | .claim (.demandPayment _) .. => "Der Ehegatte kann Zahlung des bezeichneten Anspruchs an den zugeordneten Leistungserbringer verlangen."
  | .outside | .unknown | .disputed => "Die bezeichnete Tätigkeit fällt unter eine Befugnis zur gesetzlichen Ehegattenvertretung."

inductive IncapacityCause where
  | unconsciousness | illness | other | unknown | disputed
  deriving Repr

def IncapacityCause.qualifies (c : IncapacityCause) (source : String) : Guard :=
  fact source "Rechtliche Unfähigkeit zur Gesundheitssorge beruht auf Bewusstlosigkeit oder Krankheit"
    (match c with
      | .unconsciousness | .illness => .yes
      | .other => .no
      | .unknown => .unknown
      | .disputed => .disputed)

structure InitialCertificate where
  record : String
  certifiedAt : Tick
  certifiedLatestOnset : Tick
  deriving Repr

structure InitialExercise where
  episode : EpisodeId
  invocation : String
  doctor : String
  exercised : Event
  confirmedFirstExerciseForThisEpisode : Evidence := .unknown
  marriageExistedAtExercise : Evidence := .unknown
  certificate : Option InitialCertificate := none
  deriving Repr

structure Episode where
  id : EpisodeId
  asOf : Tick
  weddingAt : Tick
  marriageLegallyExistsAtReview : Evidence := .unknown
  pinnedHealthLawApplies : Evidence := .unknown
  cause : IncapacityCause
  legalInabilityDueToCauseAtReview : Evidence := .unknown
  conditionsInitiallyPresent : Evidence := .unknown
  spousesLiveApart : Evidence := .unknown
  initialExercise : Option InitialExercise := none
  deriving Repr

structure ReviewItem where
  caseId : EpisodeId
  matter : String
  atTime : Tick
  request : Subject
  deriving Repr

def InitialExercise.bound (a : InitialExercise) (e : Episode) (source : String) : Guard := .all [
  .check "Erstmalige Inanspruchnahme ist demselben Krankheitsvorgang und dem aufgerufenen Arzt zugeordnet"
    (a.episode == e.id && !a.invocation.isEmpty && !a.doctor.isEmpty),
  a.exercised.byCutoff source "Die erste Ausübung erfolgte spätestens zum Stichtag" e.asOf,
  (match a.exercised.time with
    | some atTime => .check "Die Inanspruchnahme liegt seit der Eheschließung" (e.weddingAt ≤ atTime)
    | none => gap source "Zeit der Inanspruchnahme ist gegenüber der Eheschließung eingeordnet"),
  fact source "Die Ehe bestand zur Zeit dieser Inanspruchnahme rechtlich" a.marriageExistedAtExercise,
  fact source "Die einschlägige Inanspruchnahme ist dieses Krankheitsvorgangs erste Inanspruchnahme"
    a.confirmedFirstExerciseForThisEpisode]

def InitialExercise.certificateMatches (a : InitialExercise) (record : String) (issued onset : Tick)
    (e : Episode) (source : String) : Guard := .all [
  a.bound e source,
  match a.certificate,a.exercised.time with
  | some c,some invoked => .check "Bestätigung und Eintrittszeitpunkt gehören zur festgestellten ersten Inanspruchnahme"
      (c.record == record && c.certifiedAt == issued && c.certifiedLatestOnset == onset && !record.isEmpty &&
        e.weddingAt ≤ onset && onset ≤ invoked && invoked ≤ issued)
  | _,_ => gap source "Die maßgebliche Erstbescheinigung sowie Eintritts- und Erstellungsdatum sind belegt"]

def Episode.identified (e : Episode) (q : ReviewItem) (source : String) : Guard := .all [
  fact source "Der gepinnte Wortlaut des Notvertretungsrechts gilt für diese Angelegenheit und diesen Zeitpunkt" e.pinnedHealthLawApplies,
  .check "Gesundheitssorge betrifft genau den Krankheitsvorgang, die Ehegatten, die Angelegenheit und den Stichtag"
    (!e.id.episode.isEmpty && !e.id.marriage.marriage.isEmpty && !e.id.patient.isEmpty && !e.id.spouse.isEmpty &&
      e.id.patient != e.id.spouse && e.id.marriage.contains e.id.patient && e.id.marriage.contains e.id.spouse &&
      e.id == q.caseId && e.weddingAt ≤ q.atTime && q.atTime == e.asOf && !q.matter.isEmpty)]

def Episode.bound (e : Episode) (q : ReviewItem) (source : String) : Guard := .all [
  e.identified q source,
  fact source "Die bezeichnete Ehe besteht am bewerteten Zeitpunkt rechtlich" e.marriageLegallyExistsAtReview]

def Episode.qualifies (e : Episode) (q : ReviewItem) (source : String) : Guard := .all [
  e.bound q source,
  e.cause.qualifies source,
  fact source "Der vertretene Ehegatte kann wegen dieser Ursache die konkret geprüfte Angelegenheit rechtlich nicht selbst besorgen"
    e.legalInabilityDueToCauseAtReview]

structure TreatingPhysician where
  episode : EpisodeId
  doctor : String
  atTime : Tick
  isTreating : Evidence := .unknown
  deriving Repr

def TreatingPhysician.linked (p : TreatingPhysician) (e : Episode) (q : ReviewItem) (source : String) : Guard :=
  if p.episode == e.id && p.atTime == q.atTime && !p.doctor.isEmpty then
    fact source "Die bezeichnete Person ist bei diesem Vorgang tatsächlich behandelnder Arzt" p.isTreating
  else gap source "Behandelnder Arzt ist dem Krankheitsvorgang und dem Stichtag zugeordnet"

inductive Record (α : Type) where
  | entry (data : α) (otherApplicableEntriesExcluded : Evidence)
  | absent (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def Record.review (data : Record α) (source label : String) (test : α → Guard) : Guard :=
  match data with
  | .entry a complete =>
    let result := test a
    if result.established false then
      match complete with
      | .yes => result
      | .disputed => fact source label .disputed
      | _ => gap source label
    else result
  | .absent .yes => fact source label .no
  | .absent .disputed | .disputed => fact source label .disputed
  | .absent _ | .unknown => gap source label

structure Knowledge where
  caseId : EpisodeId
  document : String
  matter : String
  atTime : Tick
  spouse : String
  doctor : String
  knownBySpouse : Evidence := .unknown
  knownByPhysician : Evidence := .unknown
  deriving Repr

def Knowledge.present (k : Knowledge) (e : Episode) (q : ReviewItem) (p : TreatingPhysician)
    (document source : String) : Guard :=
  if k.caseId == e.id && k.matter == q.matter && k.atTime == q.atTime && k.document == document then
    .any [
      (if k.spouse == e.id.spouse then fact source "Der konkret vertretende Ehegatte hat Kenntnis" k.knownBySpouse
        else gap source "Der Kenntnisbefund ist dem konkret vertretenden Ehegatten zugeordnet"),
      (if k.doctor == p.doctor then
        let doctor := p.linked e q source
        if doctor.established then fact source "Der behandelnde Arzt hat Kenntnis" k.knownByPhysician
        else gap source "Die Kenntnis ist für den zum Stichtag behandelnden Arzt geprüft"
      else gap source "Der Kenntnisbefund ist dem konkret behandelnden Arzt zugeordnet")]
  else gap source "Die Kenntnis betrifft genau diese Erklärung, Angelegenheit, Person und den maßgeblichen Zeitpunkt"

inductive PrivateBarrier where
  | rejection | proxy
  deriving BEq, Repr

def PrivateBarrier.source : PrivateBarrier → String
  | .rejection => rejectionSource
  | .proxy => proxySource

structure PrivateBarrierFinding where
  episode : EpisodeId
  person : String
  document : String
  matter : String
  kind : PrivateBarrier
  givenAt : Event
  legallyCoversThisSpouseOrMatter : Evidence := .unknown
  knowledge : Knowledge
  deriving Repr

def PrivateBarrierFinding.establishedFor (f : PrivateBarrierFinding) (e : Episode) (q : ReviewItem)
    (p : TreatingPhysician) (kind : PrivateBarrier) : Guard :=
  let source := kind.source
  if f.episode == e.id && f.person == e.id.patient && f.matter == q.matter && !f.document.isEmpty && f.kind == kind then
    .all [f.givenAt.byCutoff source "Die Erklärung des Patienten zur Verfügung über die Vertretung wurde abgegeben" q.atTime,
      fact source (match kind with
        | .rejection => "Der Patient lehnt gerade die Vertretung durch diesen Ehegatten in der geprüften Angelegenheit ab"
        | .proxy => "Die nachgewiesene Vollmacht umfasst die konkret geprüfte Angelegenheit")
        f.legallyCoversThisSpouseOrMatter,
      f.knowledge.present e q p f.document source]
  else gap source "Ablehnung oder Vollmacht ist dem Patienten und genau der geprüften Angelegenheit zugeordnet"

structure CareAppointment where
  episode : EpisodeId
  order : String
  carer : String
  court : String
  matter : String
  effective : Event
  currentAtReview : Evidence := .unknown
  coversThisMatter : Evidence := .unknown
  deriving Repr

def CareAppointment.relevant (a : CareAppointment) (e : Episode) (q : ReviewItem) (source : String) : Guard :=
  if a.episode == e.id && a.matter == q.matter && !a.order.isEmpty && !a.carer.isEmpty && !a.court.isEmpty then
    .all [
      a.effective.byCutoff source "Die gerichtliche Betreuerbestellung ist bis zum maßgeblichen Stichtag wirksam geworden" q.atTime,
      fact source "Der gerichtlich zugewiesene Aufgabenkreis deckt genau diese Angelegenheit" a.coversThisMatter]
  else gap source "Gerichtliche Bestellung ist derselben Person und der konkreten Angelegenheit zugeordnet"

structure HealthPeriod where
  episode : EpisodeId
  doctor : String
  record : String
  certifiedLatestOnset : Tick
  certifiedAt : Tick
  lastPermittedTime : Tick
  onsetWasDeterminedByPhysician : Evidence := .unknown
  endMatchesApplicableSixCalendarMonths : Evidence := .unknown
  deriving Repr

def HealthPeriod.expired (h : HealthPeriod) (e : Episode) (q : ReviewItem) : Guard :=
  let firstFile := match e.initialExercise with
    | some initial => .all [initial.certificateMatches h.record h.certifiedAt h.certifiedLatestOnset e expirySource,
      .check "Der bestätigende Arzt ist der für die erste Inanspruchnahme dokumentierte Arzt" (h.doctor == initial.doctor)]
    | none => gap expirySource "Die für diesen Krankheitsvorgang maßgebliche erste Inanspruchnahme ist bekannt"
  if firstFile.established && h.episode == e.id && h.certifiedLatestOnset ≤ h.lastPermittedTime && h.certifiedAt ≤ q.atTime then
    match h.onsetWasDeterminedByPhysician,h.endMatchesApplicableSixCalendarMonths with
    | .yes,.yes => .all [
      firstFile,
      fact expirySource "Der Arzt hat für genau diesen Vorgang den spätesten Eintritt der Voraussetzungen festgestellt" .yes,
      fact expirySource "Das gesetzliche Ende von sechs Monaten seit genau diesem festgestellten Eintritt ist rechtlich bestimmt" .yes,
      .check "Mehr als sechs Monate sind vom festgestellten Zeitpunkt aus vergangen" (h.lastPermittedTime < q.atTime)]
    | .disputed,_ | _,.disputed => fact expirySource "Ärztlicher Ausgangspunkt oder rechtlicher Fristablauf sind streitig" .disputed
    | _,_ => gap expirySource "Ärztlicher Ausgangspunkt und rechtlicher Fristablauf sind für die Prüfung belegt"
  else if firstFile.premises.any (·.evidence == .disputed) then
    fact expirySource "Die für denselben Krankheitsvorgang vorgelegte Erstbescheinigung ist streitig" .disputed
  else gap expirySource "Ärztlich festgestellter Zeitpunkt und Frist sind der maßgeblichen Erstbescheinigung zugeordnet"

structure Review where
  episode : Episode
  item : ReviewItem
  physician : TreatingPhysician
  rejection : Record PrivateBarrierFinding := .unknown
  proxy : Record PrivateBarrierFinding := .unknown
  appointment : Record CareAppointment := .unknown
  period : Option HealthPeriod := none
  deriving Repr

def Review.separation (r : Review) : Guard := fact separationSource "Die Ehegatten leben bei dieser Angelegenheit rechtlich getrennt"
  r.episode.spousesLiveApart

def Review.knownBarrier (r : Review) (kind : PrivateBarrier) : Guard :=
  let (record,label) := match kind with
    | .rejection => (r.rejection,"Dem Ehegatten oder Arzt ist die Ablehnung dieser Vertretung bekannt")
    | .proxy => (r.proxy,"Dem Ehegatten oder Arzt ist die einschlägige Vollmacht bekannt")
  record.review kind.source label (fun f => f.establishedFor r.episode r.item r.physician kind)

def Review.appointedCarer (r : Review) (mustBeCurrent : Bool) : Guard :=
  let source := if mustBeCurrent then activeCareSource else careBarSource
  r.appointment.review source "Einschlägige Betreuerbestellung ist festgestellt" fun a =>
    .all [a.relevant r.episode r.item source,
      if mustBeCurrent then fact source "Die bezeichnete Betreuerbestellung besteht am Stichtag" a.currentAtReview else .top]

def Review.expiration (r : Review) : Guard :=
  match r.period with
  | some h => h.expired r.episode r.item
  | none => gap expirySource "Ärztlich festgestellter spätester Eintritt und kalenderrechtliche Dauer sind bekannt"

def Review.recovered (r : Review) : Guard := .all [
  r.episode.cause.qualifies recoverySource,
  fact recoverySource "Die Voraussetzungen lagen zu Beginn des Krankheitsvorgangs vor" r.episode.conditionsInitiallyPresent,
  .deny (fact recoverySource "Die rechtliche Unfähigkeit zur selbständigen Gesundheitssorge besteht in dieser Angelegenheit weiter"
    r.episode.legalInabilityDueToCauseAtReview)]

def Review.standing (r : Review) (source : String) : Guard := .all [
  r.episode.qualifies r.item source,r.item.request.covered r.episode.id source,
  .deny r.separation,.deny (r.knownBarrier .rejection),.deny (r.knownBarrier .proxy),
  .deny (r.appointedCarer false),.deny r.expiration]

def Review.scopeRule (r : Review) : Branch String :=
  let source := r.item.request.source
  emit "spousal-statutory-health-authority-for-this-act" r.item.matter r.item.request.conclusion
    [source] (r.standing source) (some r.item.atTime)

def Review.exclusionRules (r : Review) : List (Branch String) :=
  let clause := fun id source outcome test => emit id r.item.matter outcome [source]
    (.all [r.episode.bound r.item source,r.item.request.covered r.episode.id source,test]) (some r.item.atTime)
  [clause "living-apart-excludes-spousal-health-authority" separationSource
    "Getrenntleben schließt die Befugnisse für die konkrete Angelegenheit aus." r.separation,
   clause "known-rejection-excludes-spousal-health-authority" rejectionSource
    "Die bekannte Ablehnung dieser Vertretung schließt die Befugnisse dafür aus." (r.knownBarrier .rejection),
   clause "known-proxy-excludes-spousal-health-authority" proxySource
    "Die bekannte Vollmacht schließt die Befugnisse im konkret erfassten Umfang aus." (r.knownBarrier .proxy),
   clause "appointed-carer-excludes-spousal-health-authority" activeCareSource
    "Die bestehende gerichtliche Betreuung schließt die Befugnisse in ihrem Aufgabenkreis aus." (r.appointedCarer true),
   clause "recovery-excludes-spousal-health-authority" recoverySource
    "Durch Wegfall der ursprünglichen Voraussetzungen besteht die Befugnis hierfür nicht fort." r.recovered,
   clause "expiry-excludes-spousal-health-authority" expirySource
    "Die Sechsmonatsgrenze seit dem ärztlich festgestellten Zeitpunkt ist überschritten." r.expiration,
   clause "exercise-barred-from-the-relevant-carers-appointment" careBarSource
    "Seit der wirksamen einschlägigen Betreuerbestellung darf der Ehegatte die Befugnis in diesem Vorgang nicht mehr ausüben."
    (r.appointedCarer false)]

inductive RecordsAct where
  | releaseFromDuty | inspect | authorizeTransfer
  deriving BEq, Repr

structure RecordsRequest where
  caseId : EpisodeId
  matter : String
  record : String
  requester : String
  provider : String
  action : RecordsAct
  relatesToReviewedHandlingMatter : Evidence := .unknown
  thirdParty : Option String := none
  deriving Repr

def RecordsRequest.permitted (f : RecordsRequest) (r : Review) (source : String) : Guard := .all [
  r.standing source,
  .check "Bezeichnete Dokumente, Ehegatte und behandelnder Arzt gehören derselben Angelegenheit an"
    (f.caseId == r.episode.id && f.matter == r.item.matter && f.requester == r.episode.id.spouse &&
      f.provider == r.physician.doctor && !f.record.isEmpty),
  r.physician.linked r.episode r.item source,
  fact source "Der Geheimnis- oder Unterlagenvorgang betrifft diese vom Vertretungsrecht erfasste Angelegenheit"
    f.relatesToReviewedHandlingMatter,
  match f.action with
  | .authorizeTransfer => .check "Die empfangende dritte Person oder Stelle ist bezeichnet" (f.thirdParty.any fun p => !p.isEmpty)
  | _ => .top]

def RecordsRequest.rule (f : RecordsRequest) (r : Review) : Branch String :=
  let (src,id,label) := match f.action with
    | .releaseFromDuty => (confidentialitySource,"physician-released-from-confidentiality",
      "Der behandelnde Arzt ist in dieser Angelegenheit gegenüber dem vertretenden Ehegatten von der Schweigepflicht entbunden.")
    | .inspect => (recordsSource,"spouse-may-inspect-related-records",
      "Der Ehegatte darf die zur vertretenen Angelegenheit gehörenden Krankenunterlagen einsehen.")
    | .authorizeTransfer => (recordTransferSource,"spouse-may-authorize-related-record-transfer",
      "Der Ehegatte darf die Weitergabe der konkret zugeordneten Krankenunterlagen an den bezeichneten Dritten bewilligen.")
  emit id f.record label [src] (f.permitted r src) (some r.item.atTime)

end GermanLegalLean.BGB.SpousalHealthAuthority
