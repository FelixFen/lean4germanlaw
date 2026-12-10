import GermanLegalLean.Statutes.HGB.CommercialRegisterEntry
import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialRegisterAccess

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev publicSource := "hgb.9.1.1.information-purpose-individual-retrieval"
abbrev stateSource := "hgb.9.1.2.state-system-and-administration"
abbrev ordinanceSource := "hgb.9.1.3.state-ordinance-for-competence"
abbrev subdelegationSource := "hgb.9.1.3.ordinance-delegation"
abbrev commonSystemSource := "hgb.9.1.4.joint-state-system"
abbrev agreementSource := "hgb.9.1.5.processing-by-agreement"
abbrev paperSource := "hgb.9.2.1.age-of-paper-file"
abbrev certificationSource := "hgb.9.3.1.court-certifies-conformity"
abbrev eidasSource := "hgb.9.3.2.authentication-by-trust-service"
abbrev printSource := "hgb.9.4.1.register-print"
abbrev transcriptSource := "hgb.9.4.2.paper-transcript"
abbrev waiverSource := "hgb.9.4.3.official-form-unless-waived"
abbrev negativeSource := "hgb.9.5.1.negative-register-certificate"
abbrev companySource := "hgb.9.6.1.company-register-inspection"
abbrev relaySource := "hgb.9.6.2.forwarding-to-register-court"
abbrev depositSource := "hgb.9.6.3.permanent-deposit-copy"

inductive Medium where
  | availableElectronically | paperOnly | unknown | disputed
  deriving Repr

def Medium.paperStatus (medium : Medium) (source : String) : Guard :=
  .fact "Das eingereichte Schriftstück liegt nur in Papierform vor"
    (match medium with
     | .availableElectronically => .no
     | .paperOnly => .yes
     | .disputed => .disputed
     | .unknown => .unknown)
    [source]

inductive RegisterMaterial where
  | entry (enteredInRegister : Evidence)
  | filedDocument (medium : Medium) (filed : Observation) (publicFile : Evidence)
  | other | unresolved
  deriving Repr

structure Material where
  register : CommercialRegister.Assessment
  id : String
  registerSheet : String
  content : RegisterMaterial
  deriving Repr

def Material.belongsToRegister (m : Material) (atTime : Moment) (source : String) : Guard := .all [
  m.register.officialElectronicRegister,
  .check "Die betroffene Eintragung oder Unterlage ist bezeichnet" (!m.id.isEmpty && !m.registerSheet.isEmpty),
  match m.content with
  | .entry present => .fact "Eintragung stammt aus dem bezeichneten Handelsregister" present [source]
  | .filedDocument _ filed publicFile => .all [
    filed.seen atTime "Genau dieses Dokument wurde zum bezeichneten Handelsregister eingereicht" [source],
    .fact "Das eingereichte Dokument unterliegt in dieser Fassung der Registereinsicht" publicFile [source]]
  | .other => .bottom
  | .unresolved => .fact "Zuordnung zum Handelsregister oder zu seinen eingereichten Dokumenten" .unknown [source]]

inductive RetrievalGroups where
  | recorded (groupByItem : List String) | unknown | disputed
  deriving Repr

structure Retrieval where
  informationPurpose : Evidence := .unknown
  groups : RetrievalGroups := .unknown
  deriving Repr

def Retrieval.allowed (r : Retrieval) (source : String) : Guard := .all [
  .fact "Der einzelne Abruf erfolgt zu Informationszwecken" r.informationPurpose [source],
  match r.groups with
  | .recorded groups =>
    .check "Die abgerufenen Unterlagen und Eintragungen gehören zu demselben Registerblatt"
      (groups.all (!·.isEmpty) && groups.eraseDups.length == 1)
  | .unknown => .fact "Einzelabruf ist einem Registerblatt oder einem entsprechenden Gegenstand zugeordnet" .unknown [source]
  | .disputed => .fact "Umfang des Abrufs ist streitig" .disputed [source]]

def Material.publicInspection (m : Material) (r : Retrieval) : Guard := .all [
  m.belongsToRegister m.register.asOf publicSource,r.allowed publicSource,
  match r.groups with
  | .recorded groups => .check "Der Abruf betrifft dieses Registerblatt" (groups.contains m.registerSheet)
  | _ => .top]

structure StateSystem where
  assessment : Assessment
  state : String
  administration : CommercialRegisterEntry.StateAuthority
  defaultCompetence : Evidence := .unknown
  deriving Repr

def StateSystem.originalCompetence (s : StateSystem) : Guard := .all [
  s.assessment.scope stateSource,
  .check "Für das Register ist ein Land bezeichnet" (!s.state.isEmpty),
  .fact "Die gesetzliche Zuständigkeit für die konkrete Aufgabe ist nicht wirksam abweichend geregelt"
    s.defaultCompetence [stateSource],
  match s.administration with
  | .justiceAdministration state => .check "Landesjustizverwaltung handelt für dieses Land" (state == s.state)
  | .unknown => .fact "Zuständige Landesjustizverwaltung" .unknown [stateSource]
  | _ => .bottom]

structure Delegation where
  state : String
  enactedByGovernment : Evidence := .unknown
  byOrdinance : Evidence := .unknown
  effective : Observation := .unknown
  changesRetrievalCompetence : Evidence := .unknown
  deriving Repr

def Delegation.authorises (d : Delegation) (a : Assessment) (state : String) (issued : Observation) :
    Guard := .all [
  a.scope subdelegationSource,
  .check "Die Übertragung betrifft die Landesjustizverwaltung desselben Landes" (!state.isEmpty && d.state == state),
  .fact "Landesregierung hat die Ermächtigung selbst übertragen" d.enactedByGovernment [subdelegationSource],
  .fact "Die Übertragung ist durch Rechtsverordnung erfolgt" d.byOrdinance [subdelegationSource],
  .fact "Übertragung erfasst die Zuständigkeitsregel für das konkrete Abrufverfahren"
    d.changesRetrievalCompetence [subdelegationSource],
  d.effective.seen a.asOf "Wirksamwerden der Übertragung" [subdelegationSource],
  match d.effective.when?, issued.when? with
  | some effective, some made =>
    .check "Die Übertragung war beim Erlass der Zuständigkeitsverordnung wirksam" (effective.noLaterThan made)
  | _, _ => .fact "Zeitverhältnis zwischen Übertragung und Erlass" .unknown [subdelegationSource]]

structure StateOrdinance where
  assessment : Assessment
  state : String
  issuer : CommercialRegisterEntry.StateAuthority
  enacted : Observation
  ordinanceChangesRetrievalCompetence : Evidence := .unknown
  delegation : Option Delegation := none
  deriving Repr

def StateOrdinance.authorised (o : StateOrdinance) : Guard := .all [
  o.assessment.scope ordinanceSource,
  .check "Die Zuständigkeit betrifft ein bezeichnetes Land" (!o.state.isEmpty),
  o.enacted.seen o.assessment.asOf "Erlass der Zuständigkeitsverordnung" [ordinanceSource],
  .fact "Die abweichende Zuständigkeitsregel ergeht als Rechtsverordnung für das Abrufverfahren"
    o.ordinanceChangesRetrievalCompetence [ordinanceSource],
  match o.issuer with
  | .government state => .check "Die Landesregierung handelt für dasselbe Land" (state == o.state)
  | .justiceAdministration state => .all [
    .check "Die Landesjustizverwaltung handelt für dasselbe Land" (state == o.state),
    match o.delegation with
    | some delegation => delegation.authorises o.assessment o.state o.enacted
    | none => .fact "Ermächtigung durch eine einschlägige Übertragungsverordnung" .unknown [subdelegationSource]]
  | .unknown => .fact "Erlassende Stelle" .unknown [ordinanceSource]
  | .other => .bottom]

structure JointSystem where
  assessment : Assessment
  participatingStates : List String
  designatedByParticipants : Evidence := .unknown
  centralElectronicSystem : Evidence := .unknown
  deriving Repr

def JointSystem.allowed (s : JointSystem) : Guard := .all [
  s.assessment.scope commonSystemSource,
  .check "Mehrere eindeutig bezeichnete Länder beteiligen sich"
    (s.participatingStates.all (!·.isEmpty) && s.participatingStates.eraseDups.length >= 2),
  .fact "Die beteiligten Länder haben dieses System bestimmt" s.designatedByParticipants [commonSystemSource],
  .fact "Das System ist zentral, elektronisch und länderübergreifend" s.centralElectronicSystem [commonSystemSource]]

inductive ProcessingRecipient where
  | anotherState (state : String) (responsibleOffice : Evidence)
  | companyRegister (operator : CompanyRegister.Operation) (agreedWithOperator : Evidence)
  | other | unknown
  deriving Repr

structure ProcessingAgreement where
  assessment : Assessment
  state : String
  recipient : ProcessingRecipient
  transferOfProcessingTasks : Evidence := .unknown
  agreementEffective : Observation := .unknown
  deriving Repr

def ProcessingAgreement.allowed (a : ProcessingAgreement) : Guard := .all [
  a.assessment.scope agreementSource,
  .check "Das übertragende Land ist bezeichnet" (!a.state.isEmpty),
  a.agreementEffective.seen a.assessment.asOf "Wirksamkeit der Vereinbarung" [agreementSource],
  .fact "Die Vereinbarung erfasst die konkreten Aufgaben zur Abwicklung des Abrufs"
    a.transferOfProcessingTasks [agreementSource],
  match a.recipient with
  | .anotherState state competent => .all [
    .check "Die empfangende Stelle gehört einem anderen Land an" (!state.isEmpty && state != a.state),
    .fact "Die empfangende Stelle ist in diesem Land zuständig" competent [agreementSource]]
  | .companyRegister operator agreement => .all [
    .check "Die Zuständigkeit des Betreibers ist für den Prüfzeitpunkt der Vereinbarung geprüft"
      (a.assessment.asOf.noLaterThan operator.assessment.asOf && operator.assessment.asOf.noLaterThan a.assessment.asOf),
    operator.electronicOperation,
    .fact "Vereinbarung ist mit dem zuständigen Betreiber des Unternehmensregisters geschlossen" agreement [agreementSource]]
  | .other => .bottom
  | .unknown => .fact "Empfangende Stelle der Abwicklungsaufgaben" .unknown [agreementSource]]

/-- Einreichung und Antrag bilden die beiden tatsächlichen Eckpunkte. Wenn am
    Schalttagsrand der Vorwärts- und der Rückvergleich voneinander abweichen,
    bleibt die rechtliche Einordnung ohne einen eigenen Befund offen. -/
def withinTenYears (filed requested : Moment) (leapBoundary : Evidence) : Guard :=
  let anniversary : Moment := ⟨filed.day.addMonthsClip 120,filed.second⟩
  let lookback : Moment := ⟨requested.day.addMonthsClip (-120),requested.second⟩
  let fromFiling := !anniversary.noLaterThan requested
  let fromRequest := !filed.noLaterThan lookback
  .all [
    .check "Das Schriftstück war bei Antragstellung eingereicht" (filed.noLaterThan requested),
    if fromFiling == fromRequest then
      .check "Einreichung liegt bei Antragstellung weniger als zehn Jahre zurück" fromRequest
    else .fact "Rechtliche Einordnung des Schalttagsrands als weniger als zehn Jahre"
      leapBoundary [paperSource]]

structure CourtRequest where
  material : Material
  requested : Observation
  leapBoundary : Evidence := .unknown
  deriving Repr

def CourtRequest.forMaterial (r : CourtRequest) (source : String) : Guard :=
  let atTime := r.requested.when?.getD r.material.register.asOf
  .all [
    r.requested.seen r.material.register.asOf "Antrag für den konkreten Registerinhalt" [source],
    r.material.belongsToRegister atTime source]

def CourtRequest.paperTransmission (r : CourtRequest) : Guard := .all [
  r.forMaterial paperSource,
  match r.material.content with
  | .filedDocument medium filed _ => .all [
    medium.paperStatus paperSource,
    match filed.when?, r.requested.when? with
    | some time, some request => withinTenYears time request r.leapBoundary
    | _, _ => .fact "Einreichungs- und Antragszeitpunkt für die Zehnjahresgrenze" .unknown [paperSource]]
  | .unresolved => .fact "Nur in Papierform vorhandenes eingereichtes Schriftstück" .unknown [paperSource]
  | _ => .bottom]

def CourtRequest.print (r : CourtRequest) : Guard := .all [
  r.forMaterial printSource,
  match r.material.content with
  | .entry _ => .top
  | .filedDocument medium _ _ => .deny (medium.paperStatus printSource)
  | .unresolved => .fact "Eintragung oder elektronisch vorhandenes Dokument ist bezeichnet" .unknown [printSource]
  | .other => .bottom]

def CourtRequest.transcript (r : CourtRequest) : Guard := .all [
  r.forMaterial transcriptSource,
  match r.material.content with
  | .filedDocument medium _ _ => medium.paperStatus transcriptSource
  | .unresolved => .fact "Nur in Papierform vorhandenes eingereichtes Schriftstück" .unknown [transcriptSource]
  | _ => .bottom]

def CourtRequest.officialForm (r : CourtRequest) (transcript : Bool) (waived : Evidence) : Guard := .all [
  if transcript then r.transcript else r.print,
  .deny (.fact "Der Antragsteller hat auf die Beglaubigung verzichtet" waived [waiverSource])]

structure Certification where
  request : CourtRequest
  certifyingCourt : String
  transmittedContent : Evidence := .unknown
  matchesRegisterContent : Evidence := .unknown
  eidasTrustService : Evidence := .unknown
  deriving Repr

def Certification.courtCertification (c : Certification) : Guard := .all [
  c.request.forMaterial certificationSource,
  .check "Die Beglaubigung erfolgt durch das zuständige Registergericht"
    (c.certifyingCourt == c.request.material.register.collection.keeper),
  .fact "Die geprüften Daten sind übermittelt" c.transmittedContent [certificationSource],
  .fact "Übermittelte Daten stimmen mit genau dem maßgeblichen Registerinhalt überein"
    c.matchesRegisterContent [certificationSource]]

def Certification.authenticated (c : Certification) : Guard := .all [
  c.courtCertification,
  .fact "Die Daten werden durch den einschlägigen eIDAS-Vertrauensdienst authentifiziert"
    c.eidasTrustService [eidasSource]]

inductive NegativeClaim where
  | noFurtherEntry (subjectOfEntry : String) (registeredSubject : Evidence) (furtherEntryExists : Evidence)
  | specificEntryAbsent (entry : String) (entryExists : Evidence)
  deriving Repr

structure NegativeCertificate where
  register : CommercialRegister.Assessment
  claim : NegativeClaim
  requested : Observation
  completeExamination : Evidence := .unknown
  deriving Repr

def NegativeCertificate.required (n : NegativeCertificate) : Guard := .all [
  n.register.officialElectronicRegister,
  n.requested.seen n.register.asOf "Verlangen nach der konkreten Bescheinigung" [negativeSource],
  .fact "Die Prüfung deckt die für diese Bescheinigung nötigen Registereintragungen ab"
    n.completeExamination [negativeSource],
  match n.claim with
  | .noFurtherEntry item registered further => .all [
    .check "Der Gegenstand der Eintragung ist bezeichnet" (!item.isEmpty),
    .fact "Die bezeichnete Eintragung hat diesen Gegenstand" registered [negativeSource],
    .deny (.fact "Weitere Eintragung zu diesem Gegenstand vorhanden" further [negativeSource])]
  | .specificEntryAbsent entry present => .all [
    .check "Die geprüfte konkrete Eintragung ist bezeichnet" (!entry.isEmpty),
    .deny (.fact "Genau diese Eintragung ist erfolgt" present [negativeSource])]]

def companyInspection (d : CompanyRegister.Datum) (r : Retrieval) : Guard :=
  .all [d.websiteAccess,r.allowed companySource]

inductive CourtService where
  | paperTransmission | electronicCertification | print | transcript | negativeCertificate
  | other | unknown
  deriving Repr

structure CourtRelay where
  assessment : Assessment
  register : CommercialRegister.Assessment
  recipientCourt : String
  service : CourtService
  requested : Observation
  deriving Repr

def CourtRelay.allowed (r : CourtRelay) : Guard := .all [
  r.assessment.scope relaySource, r.register.officialElectronicRegister,
  .check "Die Vermittlung führt zum zuständigen Registergericht"
    (r.recipientCourt == r.register.collection.keeper),
  r.requested.seen r.assessment.asOf "Antrag auf eine Leistung nach § 9 Abs. 2 bis 5" [relaySource],
  match r.service with
  | .paperTransmission | .electronicCertification | .print | .transcript | .negativeCertificate => .top
  | .other => .bottom
  | .unknown => .fact "Der Antrag betrifft eine von Abs. 2 bis 5 erfasste Leistung" .unknown [relaySource]]

structure DepositRequest where
  datum : CompanyRegister.Datum
  actuallyDepositedInCompanyRegister : Evidence
  requested : Observation
  deliveryOfCopy : Evidence
  deriving Repr

def DepositRequest.accessByCopy (r : DepositRequest) : Guard := .all [
  r.datum.assessment.scope depositSource,
  r.datum.origin,
  .fact "Die Unterlage ist zur dauerhaften Hinterlegung bestimmt" r.datum.permanentDeposit [depositSource],
  .fact "Genau diese Daten wurden im Unternehmensregister zur dauerhaften Hinterlegung eingestellt"
    r.actuallyDepositedInCompanyRegister [depositSource],
  r.requested.seen r.datum.assessment.asOf "Antrag für die dauerhaft hinterlegten Daten" [depositSource],
  .fact "Die Einsichtnahme erfolgt durch Übermittlung einer Kopie" r.deliveryOfCopy [depositSource]]

end GermanLegalLean.HGB.CommercialRegisterAccess
