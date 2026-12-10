import GermanLegalLean.Statutes.HGB.ForeignCompanyBranchRegistration
import GermanLegalLean.Statutes.HGB.EuropeanBranchRegistration
import GermanLegalLean.Statutes.HGB.DirectorDisqualificationExchange

namespace GermanLegalLean.HGB.ForeignCapitalCompanyBranch

open BGB.AvoidanceGrounds (Moment Observation)
open EuropeanRegisterNetwork (Jurisdiction)
open ForeignCompanyBranchRegistration (ForeignHeadOffice BranchProcess)

abbrev scopeSource := "hgb.13e.1.1.supplementary-capital-company-rules"
abbrev applicantSource := "hgb.13e.2.1.authorised-corporate-applicant"
abbrev existenceSource := "hgb.13e.2.2.proof-of-company-existence"
abbrev branchDataSource := "hgb.13e.2.3.domestic-address-and-branch-purpose"
abbrev agentSource := "hgb.13e.2.4.optional-receiving-agent"
abbrev continuedAuthoritySource := "hgb.13e.2.4.receiving-authority-presumed-until-published-deletion"
abbrev knownRevocationSource := "hgb.13e.2.4.actual-knowledge-of-missing-receiving-authority"
abbrev homeRegisterSource := "hgb.13e.2.5.1.home-register-and-number"
abbrev legalFormSource := "hgb.13e.2.5.2.company-legal-form"
abbrev representativeSource := "hgb.13e.2.5.3.permanent-representatives-and-powers"
abbrev governingLawSource := "hgb.13e.2.5.4.third-country-governing-law"
abbrev changesSource := "hgb.13e.3.1.report-changes-to-permanent-representatives"
abbrev disqualificationSource := "hgb.13e.3.2.third-country-representative-disqualification"
abbrev serveRepresentativeSource := "hgb.13e.3a.1.service-at-branch-address"
abbrev serveAgentSource := "hgb.13e.3a.2.service-at-receiving-agent-address"
abbrev insolvencySource := "hgb.13e.4.1.report-company-insolvency-events"
abbrev filingChoiceSource := "hgb.13e.5.1.single-register-for-articles"
abbrev crossReferenceSource := "hgb.13e.5.2.report-selected-register-and-number"
abbrev forwardingSource := "hgb.13e.6.1.forward-foreign-company-bris-data"
abbrev acknowledgmentSource := "hgb.13e.7.1.acknowledge-incoming-bris-data"
abbrev requestSource := "hgb.13e.7.2.request-missing-change-application"

structure CapitalBranch where
  statutoryBranch : ForeignHeadOffice
  governingLaw : Jurisdiction
  deriving Repr

def CapitalBranch.inScope (b : CapitalBranch) (source : String) : Guard := .all [
  b.statutoryBranch.scope source,
  .check "Die geprüfte Fassung des § 13e gilt für den Vorgang seit dem DiRUG"
    (CommercialRegisterPublication.dirugStart.noLaterThan b.statutoryBranch.assessment.asOf),
  match b.statutoryBranch.kind with
  | .stockCorporation | .limitedLiabilityCompany => .top
  | .unresolved => .fact "Einordnung als ausländische Aktiengesellschaft oder Gesellschaft mit beschränkter Haftung"
      .unknown [source]
  | _ => .bottom]

def CapitalBranch.thirdCountryLaw (b : CapitalBranch) (source : String) : Guard :=
  match b.governingLaw with
  | .thirdCountry => .top
  | .germany | .otherEU | .otherEEA => .bottom
  | .unknown => .fact "Die Gesellschaft unterliegt dem Recht eines Drittstaats" .unknown [source]
  | .disputed => .fact "Einordnung des maßgeblichen Drittstaatenrechts ist streitig" .disputed [source]

inductive ApplicantRole where
  | board | management | other | unresolved
  deriving Repr

structure PermanentRepresentative where
  id : String
  powers : String
  effectiveForBranch : Evidence := .unknown
  deriving Repr

def PermanentRepresentative.documented (r : PermanentRepresentative) : Guard := .all [
  .check "Ständiger Vertreter und Umfang der Vertretungsbefugnis sind bezeichnet" (!r.id.isEmpty && !r.powers.isEmpty),
  .fact "Die Befugnis erfasst gerichtliche und außergerichtliche Vertretung im Tätigkeitsbereich der Zweigniederlassung"
    r.effectiveForBranch [representativeSource]]

structure Application where
  branch : CapitalBranch
  localProcess : BranchProcess
  filing : CommercialRegisterFiling.RegisterApplication
  actor : ApplicantRole
  authorisedForCompany : Evidence := .unknown
  corporateExistenceProved : Evidence := .unknown
  domesticAddress : String
  addressVerified : Evidence := .unknown
  businessPurpose : String
  homeRegistrationRequired : Evidence := .unknown
  homeRegister : String := ""
  homeNumber : String := ""
  companyLegalForm : String := ""
  permanentRepresentatives : List PermanentRepresentative := []
  representativeRegisterComplete : Evidence := .unknown
  governingLawDescription : String := ""
  deriving Repr

def Application.inScope (a : Application) (source : String) : Guard := .all [
  a.branch.inScope source,
  ({ a.localProcess with branch := a.branch.statutoryBranch, operation := .application } : BranchProcess).venue,
  (match a.localProcess.operation with
   | .application => .top
   | .unresolved => .fact "Art des Registervorgangs" .unknown [source]
   | _ => .bottom),
  .check "Die Anmeldung betrifft dieselbe Zweigniederlassung des ausländischen Unternehmens"
    (a.localProcess.branch.ownerId == a.branch.statutoryBranch.ownerId &&
      a.localProcess.branch.branchId == a.branch.statutoryBranch.branchId &&
      a.localProcess.actorCourt == a.filing.filing.register.collection.keeper)]

def Application.applicant (a : Application) : Guard := .all [
  a.inScope applicantSource, a.filing.electronic, a.filing.authenticated,
  .fact "Die handelnde Person ist für das konkret zuständige Organ zur Anmeldung befugt"
    a.authorisedForCompany [applicantSource],
  match a.branch.statutoryBranch.kind, a.actor with
  | .stockCorporation, .board | .limitedLiabilityCompany, .management => .top
  | _, .unresolved | .unresolved, _ => .fact "Für die Anmeldung zuständiges Vertretungsorgan" .unknown [applicantSource]
  | _, _ => .bottom]

def Application.existence (a : Application) : Guard := .all [
  a.inScope existenceSource,
  .fact "Das rechtliche Bestehen genau dieser ausländischen Gesellschaft ist nachgewiesen"
    a.corporateExistenceProved [existenceSource]]

def Application.branchData (a : Application) : Guard := .all [
  a.inScope branchDataSource,
  .check "Geschäftsanschrift und Gegenstand der Zweigniederlassung sind angegeben"
    (!a.domesticAddress.isEmpty && !a.businessPurpose.isEmpty),
  .fact "Die Geschäftsanschrift liegt im Inland und gehört zur Zweigniederlassung" a.addressVerified [branchDataSource]]

def Application.homeRegistration (a : Application) : Guard := .all [
  a.inScope homeRegisterSource,
  match a.homeRegistrationRequired with
  | .no => .top
  | .yes => .check "Das nach Sitzrecht zuständige Register und die Eintragungsnummer sind angegeben"
      (!a.homeRegister.isEmpty && !a.homeNumber.isEmpty)
  | state => .fact "Das Sitzrecht sieht eine Registereintragung der Gesellschaft vor" state [homeRegisterSource]]

def Application.legalForm (a : Application) : Guard := .all [
  a.inScope legalFormSource,
  .check "Die ausländische Rechtsform der Gesellschaft ist in der Anmeldung angegeben" (!a.companyLegalForm.isEmpty)]

def Application.representatives (a : Application) : Guard := .all [
  a.inScope representativeSource,
  .fact "Die Angaben über ständige Vertreter sind vollständig" a.representativeRegisterComplete [representativeSource],
  .all (a.permanentRepresentatives.map PermanentRepresentative.documented)]

def Application.thirdCountryLawIndicated (a : Application) : Guard := .all [
  a.inScope governingLawSource,
  a.branch.thirdCountryLaw governingLawSource,
  .check "Das auf die Gesellschaft anwendbare Recht des Drittstaats ist angegeben" (!a.governingLawDescription.isEmpty)]

structure ReceivingAgent where
  branch : CapitalBranch
  id : String
  address : String
  locatedInGermany : Evidence := .unknown
  actuallyAuthorised : Evidence := .unknown
  deriving Repr

def ReceivingAgent.mayRegister (r : ReceivingAgent) : Guard := .all [
  r.branch.inScope agentSource,
  .check "Empfangsberechtigte Person und ihre Anschrift sind bezeichnet" (!r.id.isEmpty && !r.address.isEmpty),
  .fact "Die Anschrift der empfangsberechtigten Person liegt im Inland" r.locatedInGermany [agentSource],
  .fact "Die Person ist zur Entgegennahme von Willenserklärungen und Zustellungen für diese Gesellschaft berechtigt"
    r.actuallyAuthorised [agentSource]]

structure RegisteredAgentAuthority where
  agent : ReceivingAgent
  thirdPartyId : String
  relevantTime : Moment
  recordedAsAgent : Evidence := .unknown
  deletion : Observation := .unknown
  publication : Option CommercialRegisterPublication.Publication := none
  sameDeletionEntry : Evidence := .unknown
  thirdPartyKnowsMissingAuthority : Evidence := .unknown
  deriving Repr

def RegisteredAgentAuthority.publishedDeletion (a : RegisteredAgentAuthority) : Guard :=
  let source := continuedAuthoritySource
  let published := match a.publication with
    | some result => .all [
      (match result.item with
       | .entry _ => .top
       | _ => .bottom),
      (match a.agent.branch.statutoryBranch.districtForum with
       | some forum => .check "Das Handelsregister der Zweigniederlassung hat die Löschung bekannt gemacht"
           (result.channel.register.collection.keeper == forum.court)
       | none => .fact "Zuständiges Register der Zweigniederlassung" .unknown [source]),
      (match a.deletion.when?, result.legallyEstablishedAt with
       | some deletedAt, some publishedAt => .check "Die Löschung wurde bis zum maßgeblichen Zeitpunkt bekannt gemacht"
           (deletedAt.noLaterThan publishedAt && publishedAt.noLaterThan a.relevantTime)
       | _, _ => .fact "Zeitverhältnis zwischen Löschung und Bekanntmachung" .unknown [source])]
    | none => .fact "Bekanntmachung der konkreten Löschung" .unknown [source]
  .all [
    a.deletion.seen a.relevantTime "Empfangsberechtigung ist im Handelsregister gelöscht" [source],
    .fact "Bekanntmachung betrifft dieselbe Löschung der Empfangsberechtigung" a.sameDeletionEntry [source],
    published]

def RegisteredAgentAuthority.relianceContext (a : RegisteredAgentAuthority) : Guard := .all [
  a.agent.branch.inScope continuedAuthoritySource,
  .check "Die eingetragene empfangsberechtigte Person und der Dritte sind bezeichnet"
    (!a.agent.id.isEmpty && !a.thirdPartyId.isEmpty && a.agent.id != a.thirdPartyId),
  .check "Der maßgebliche Zeitpunkt liegt im geprüften Zeitraum"
    (CommercialRegisterPublication.dirugStart.noLaterThan a.relevantTime &&
      a.relevantTime.noLaterThan a.agent.branch.statutoryBranch.assessment.asOf),
  .fact "Diese Person ist als empfangsberechtigt für dieselbe Gesellschaft eingetragen oder war eingetragen"
    a.recordedAsAgent [continuedAuthoritySource]]

def RegisteredAgentAuthority.knowledgeBarsReliance (a : RegisteredAgentAuthority) : Guard := .all [
  a.relianceContext,
  .fact "Dem konkreten Dritten war die fehlende Empfangsberechtigung bekannt"
    a.thirdPartyKnowsMissingAuthority [knownRevocationSource]]

def RegisteredAgentAuthority.continuesAgainstThirdParty (a : RegisteredAgentAuthority) : Guard := .all [
  a.relianceContext, .deny a.publishedDeletion, .deny a.knowledgeBarsReliance]

structure RepresentativeChange where
  branch : CapitalBranch
  event : Observation
  reportsApplicablePerson : Evidence := .unknown
  changesPersonOrAuthority : Evidence := .unknown
  deriving Repr

def RepresentativeChange.mustReport (c : RepresentativeChange) : Guard := .all [
  c.branch.inScope changesSource,
  c.event.seen c.branch.statutoryBranch.assessment.asOf "Die Änderung ist eingetreten" [changesSource],
  .fact "Die Änderung betrifft die Person eines ständigen Vertreters oder dessen Vertretungsbefugnis"
    c.changesPersonOrAuthority [changesSource],
  .fact "Die gesetzlich anmeldepflichtige Person ist ständiger Vertreter für diese Zweigniederlassung"
    c.reportsApplicablePerson [changesSource]]

structure ThirdCountryRepresentativeCheck where
  branch : CapitalBranch
  legalRepresentative : Evidence := .unknown
  consentRequiredForPropertyAffairs : Evidence := .unknown
  occupationalBanEnforceable : Evidence := .unknown
  banOverlapsBranchBusiness : Evidence := .unknown
  intentionalCoveredConviction : Evidence := .unknown
  imprisonmentAtLeastOneYear : Evidence := .unknown
  exclusionPeriodRunning : Evidence := .unknown
  deriving Repr

def ThirdCountryRepresentativeCheck.required (c : ThirdCountryRepresentativeCheck) : Guard := .all [
  c.branch.inScope disqualificationSource, c.branch.thirdCountryLaw disqualificationSource,
  .fact "Die Person ist gesetzlicher Vertreter der Gesellschaft für den geprüften Vorgang"
    c.legalRepresentative [disqualificationSource]]

def ThirdCountryRepresentativeCheck.disqualified (c : ThirdCountryRepresentativeCheck) : Guard :=
  let source := disqualificationSource
  let ban := DirectorDisqualificationExchange.Impediment.officialOccupationalBan
    c.occupationalBanEnforceable c.banOverlapsBranchBusiness
  let conviction := DirectorDisqualificationExchange.Impediment.qualifyingConviction
    c.intentionalCoveredConviction c.imprisonmentAtLeastOneYear c.exclusionPeriodRunning
  .all [c.required, .any [
    .fact "Für die Vermögensangelegenheiten der betreuten Person gilt ganz oder teilweise ein Einwilligungsvorbehalt"
      c.consentRequiredForPropertyAffairs [source],
    ban.disqualifies source, conviction.disqualifies source]]

def ThirdCountryRepresentativeCheck.complies (c : ThirdCountryRepresentativeCheck) : Guard :=
  .all [c.required, .deny c.disqualified]

inductive ServiceKind where
  | declaration | legalService | other | unresolved
  deriving Repr

def ServiceKind.relevant (kind : ServiceKind) (source : String) : Guard :=
  match kind with
  | .declaration | .legalService => .top
  | .other => .bottom
  | .unresolved => .fact "Einordnung als Willenserklärung oder Zustellung ist offen" .unknown [source]

structure RepresentativeService where
  branch : CapitalBranch
  kind : ServiceKind
  addressedTo : String
  representative : PermanentRepresentative
  registeredBranchAddress : String
  actualAddress : String
  matchesDomesticRegisterRecord : Evidence := .unknown
  deriving Repr

def RepresentativeService.allowed (s : RepresentativeService) : Guard := .all [
  s.branch.inScope serveRepresentativeSource,
  s.kind.relevant serveRepresentativeSource,
  s.representative.documented,
  .check "Erklärung oder Zustellung richtet sich an diesen ständigen Vertreter an der eingetragenen Geschäftsanschrift"
    (!s.registeredBranchAddress.isEmpty && s.actualAddress == s.registeredBranchAddress &&
      s.addressedTo == s.representative.id),
  .fact "Die Anschrift gehört zur inländischen Zweigniederlassung im Handelsregister"
    s.matchesDomesticRegisterRecord [serveRepresentativeSource]]

structure ReceivingAgentService where
  authority : RegisteredAgentAuthority
  kind : ServiceKind
  addressedTo : String
  actualAddress : String
  registeredAddressProved : Evidence := .unknown
  deriving Repr

def ReceivingAgentService.allowed (s : ReceivingAgentService) : Guard := .all [
  s.authority.agent.branch.inScope serveAgentSource,
  s.kind.relevant serveAgentSource,
  .check "Empfangsperson und ihre eingetragene eigene Anschrift stimmen mit dem Zustellungsweg überein"
    (s.addressedTo == s.authority.agent.id && !s.actualAddress.isEmpty && s.actualAddress == s.authority.agent.address),
  .fact "Genau diese Anschrift ist für die empfangsberechtigte Person eingetragen" s.registeredAddressProved [serveAgentSource],
  .any [
    .fact "Die eingetragene Person ist weiterhin empfangsberechtigt" s.authority.agent.actuallyAuthorised [serveAgentSource],
    s.authority.continuesAgainstThirdParty]]

inductive InsolvencyStatus where
  | opened | openingRefused | similarOpened | similarOpeningRefused | other | unresolved
  deriving Repr

inductive InsolvencyReporter where
  | permanentRepresentative (authorised : Evidence)
  | companyLegalRepresentative (authorised : Evidence)
  | other | unresolved
  deriving Repr

structure InsolvencyFiling where
  branch : CapitalBranch
  kind : InsolvencyStatus
  event : Observation
  concernsTheCompanyEstate : Evidence := .unknown
  permanentRepresentativeReported : Evidence := .unknown
  reporter : InsolvencyReporter
  deriving Repr

def InsolvencyFiling.reportRequired (r : InsolvencyFiling) : Guard := .all [
  r.branch.inScope insolvencySource,
  r.event.seen r.branch.statutoryBranch.assessment.asOf "Das gerichtliche Eröffnungs- oder Ablehnungsereignis ist eingetreten" [insolvencySource],
  .fact "Das Verfahren betrifft das Vermögen der Gesellschaft" r.concernsTheCompanyEstate [insolvencySource],
  match r.kind with
  | .opened | .openingRefused | .similarOpened | .similarOpeningRefused => .top
  | .other => .bottom
  | .unresolved => .fact "Anerkennungsfähiger Eröffnungs- oder Ablehnungstatbestand" .unknown [insolvencySource]]

def InsolvencyFiling.responsibleReporter (r : InsolvencyFiling) : Guard := .all [
  r.reportRequired,
  let registered := .fact "Ständige Vertreter sind zur Eintragung angemeldet" r.permanentRepresentativeReported [insolvencySource]
  match r.reporter with
  | .permanentRepresentative authorised => .all [registered,
    .fact "Die Person ist ein angemeldeter ständiger Vertreter" authorised [insolvencySource]]
  | .companyLegalRepresentative authorised => .all [.deny registered,
    .fact "Die Person ist gesetzlicher Vertreter derselben Gesellschaft" authorised [insolvencySource]]
  | .other => .bottom
  | .unresolved => .fact "Gesetzlich zuständige anmeldende Person ist ungeklärt" .unknown [insolvencySource]]

inductive CorporateDocument where
  | articles | companyAgreement | amendmentOfArticles | amendmentOfCompanyAgreement | other | unresolved
  deriving Repr

structure CentralFilingChoice where
  branch : CapitalBranch
  domesticBranchIds : List String
  selectedBranch : String
  selectedRegister : String
  selectedEntryNumber : String
  document : CorporateDocument
  ownershipAndForumConfirmed : Evidence := .unknown
  actuallyChosenByCompany : Evidence := .unknown
  deriving Repr

def CentralFilingChoice.allowed (c : CentralFilingChoice) : Guard := .all [
  c.branch.inScope filingChoiceSource,
  .check "Das Unternehmen hat mehrere verschiedene inländische Zweigniederlassungen und wählt eine von ihnen"
    (c.domesticBranchIds.eraseDups.length >= 2 && c.domesticBranchIds.all (!·.isEmpty) &&
      c.domesticBranchIds.contains c.selectedBranch && !c.selectedRegister.isEmpty),
  .fact "Zweigniederlassungen, ausgewähltes Register und Auswahlblatt sind demselben Unternehmen zugeordnet"
    c.ownershipAndForumConfirmed [filingChoiceSource],
  .fact "Die Gesellschaft hat das Register dieser Zweigniederlassung gewählt" c.actuallyChosenByCompany [filingChoiceSource],
  match c.document with
  | .articles | .companyAgreement | .amendmentOfArticles | .amendmentOfCompanyAgreement => .top
  | .other => .bottom
  | .unresolved => .fact "Urkunde ist Satzung, Gesellschaftsvertrag oder eine ihrer Änderungen" .unknown [filingChoiceSource]]

structure CrossReferenceFiling where
  choice : CentralFilingChoice
  referencingBranch : String
  registerReported : String
  entryNumberReported : String
  properApplicantUnderSection13e : Evidence := .unknown
  filingAtOtherBranchRegister : Evidence := .unknown
  deriving Repr

def CrossReferenceFiling.complies (r : CrossReferenceFiling) : Guard := .all [
  r.choice.allowed,
  .check "Der Verweis erfolgt für eine andere inländische Zweigniederlassung derselben Gesellschaft"
    (r.referencingBranch != r.choice.selectedBranch && r.choice.domesticBranchIds.contains r.referencingBranch),
  .check "Das gewählte Register und die Eintragungsnummer werden genau angegeben"
    (!r.choice.selectedEntryNumber.isEmpty && r.registerReported == r.choice.selectedRegister &&
      r.entryNumberReported == r.choice.selectedEntryNumber),
  .fact "Die Anmeldung erfolgt durch den nach Abs. 2 Satz 1 Anmeldepflichtigen" r.properApplicantUnderSection13e [crossReferenceSource],
  .fact "Die Verweisangabe ist beim Handelsregister der übrigen betroffenen Zweigniederlassung angemeldet"
    r.filingAtOtherBranchRegister [crossReferenceSource]]

structure ForeignCompanyNotice where
  branch : CapitalBranch
  id : String
  foreignCompanyId : String
  localBranchId : String
  responsibleState : String
  administrationState : String
  received : Observation
  receivedThroughBRIS : Evidence := .unknown
  concernsKnownCompanyData : Evidence := .unknown
  forwardingCourt : String
  arrivedAtCourt : Observation
  deriving Repr

def ForeignCompanyNotice.forwardingRequired (n : ForeignCompanyNotice) : Guard := .all [
  n.branch.inScope forwardingSource,
  n.branch.governingLaw.otherContractingState forwardingSource,
  .check "Die Nachricht identifiziert dieselbe Gesellschaft und ihre inländische Zweigniederlassung"
    (!n.id.isEmpty && n.foreignCompanyId == n.branch.statutoryBranch.ownerId &&
      n.localBranchId == n.branch.statutoryBranch.branchId),
  .check "Die zuständige Landesjustizverwaltung empfängt die EU- oder EWR-Mitteilung"
    (!n.responsibleState.isEmpty && n.responsibleState == n.administrationState),
  .fact "Die Daten stammen aus dem BRIS" n.receivedThroughBRIS [forwardingSource],
  .fact "Die Mitteilung enthält Daten dieser Kapitalgesellschaft mit Sitz im Ausland"
    n.concernsKnownCompanyData [forwardingSource],
  n.received.seen n.branch.statutoryBranch.assessment.asOf "BRIS-Mitteilung wurde empfangen" [forwardingSource],
  match n.received.when? with
  | some arrival => .check "Der Empfang liegt im Geltungszeitraum der BRIS-Regelung"
      (CommercialRegisterPublication.dirugStart.noLaterThan arrival)
  | none => .fact "Zeit der BRIS-Mitteilung" .unknown [forwardingSource]]

def ForeignCompanyNotice.correctCourt (n : ForeignCompanyNotice) : Guard := .all [
  n.forwardingRequired,
  match n.branch.statutoryBranch.districtForum with
  | some forum => .check "Die Weiterleitung richtet sich an das Gericht der inländischen Zweigniederlassung"
      (!forum.court.isEmpty && n.forwardingCourt == forum.court)
  | none => .fact "Zuständiges Registergericht der inländischen Zweigniederlassung" .unknown [forwardingSource]]

def ForeignCompanyNotice.courtReceived (n : ForeignCompanyNotice) (source : String) : Guard := .all [
  n.correctCourt,
  n.arrivedAtCourt.seen n.branch.statutoryBranch.assessment.asOf "Die Mitteilung ist beim zuständigen Gericht eingegangen" [source],
  match n.received.when?, n.arrivedAtCourt.when? with
  | some received, some courtReceived => .check "Der gerichtliche Eingang folgt auf die BRIS-Mitteilung"
      (received.noLaterThan courtReceived)
  | _, _ => .fact "Zeitverhältnis zwischen BRIS-Mitteilung und gerichtlichem Empfang" .unknown [source]]

structure ForeignCompanyAcknowledgment where
  notice : ForeignCompanyNotice
  respondingCourt : String
  responseTo : String
  respondedThroughBRIS : Evidence := .unknown
  respondedPromptly : Evidence := .unknown
  sent : Observation
  deriving Repr

def ForeignCompanyAcknowledgment.complies (a : ForeignCompanyAcknowledgment) : Guard := .all [
  a.notice.courtReceived acknowledgmentSource,
  .check "Das zuständige Registergericht bestätigt den Eingang genau dieser Nachricht"
    (a.respondingCourt == a.notice.forwardingCourt && a.responseTo == a.notice.id),
  .fact "Die Bestätigung wird über das System der Registervernetzung zurückgesandt"
    a.respondedThroughBRIS [acknowledgmentSource],
  .fact "Die Eingangsbestätigung erfolgt entsprechend Anhang Nr. 4.4 der Durchführungsverordnung (EU) 2021/1042 unverzüglich"
    a.respondedPromptly [acknowledgmentSource],
  a.sent.seen a.notice.branch.statutoryBranch.assessment.asOf "Die Bestätigung wurde versandt" [acknowledgmentSource],
  match a.notice.arrivedAtCourt.when?, a.sent.when? with
  | some received, some sent => .check "Die Bestätigung folgt auf den gerichtlichen Eingang" (received.noLaterThan sent)
  | _, _ => .fact "Zeitverhältnis zwischen Eingang und Bestätigung" .unknown [acknowledgmentSource]]

structure MissingAmendmentApplication where
  notice : ForeignCompanyNotice
  receivedApplication : Observation
  concernsSameChangedFacts : Evidence := .unknown
  concernsRegistrableChange : Evidence := .unknown
  deriving Repr

def MissingAmendmentApplication.requestRequired (m : MissingAmendmentApplication) : Guard := .all [
  m.notice.courtReceived requestSource,
  .fact "Die mitgeteilte Änderung betrifft eine anzumeldende Tatsache" m.concernsRegistrableChange [requestSource],
  match m.notice.arrivedAtCourt.when? with
  | some received => .deny (.all [
    m.receivedApplication.seen received "Am Tag und zur Zeit des Dateneingangs lag bereits eine Anmeldung vor" [requestSource],
    .fact "Die Anmeldung betraf genau die mitgeteilten geänderten Tatsachen" m.concernsSameChangedFacts [requestSource]])
  | none => .fact "Zeitpunkt des gerichtlichen Dateneingangs für den Anmeldungsabgleich" .unknown [requestSource]]

end GermanLegalLean.HGB.ForeignCapitalCompanyBranch
