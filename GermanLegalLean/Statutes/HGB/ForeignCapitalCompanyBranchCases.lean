import GermanLegalLean.Statutes.HGB.ForeignCapitalCompanyBranch
import GermanLegalLean.Statutes.HGB.ForeignCompanyBranchRegistrationCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicationCases

namespace GermanLegalLean.HGB.ForeignCapitalCompanyBranch.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open CommercialRegisterFiling (RegisterApplication)

def review : Assessment := ForeignCompanyBranchRegistration.Examples.review

def district : DomesticBranchRegistration.Forum :=
  ⟨CommercialRegister.Examples.official.collection.keeper, "HRB 321 Zweig"⟩

def euBranch : CapitalBranch :=
  ⟨{ ForeignCompanyBranchRegistration.Examples.jointStock with districtForum := some district }, .otherEU⟩
def thirdBranch : CapitalBranch :=
  ⟨{ euBranch.statutoryBranch with kind := .limitedLiabilityCompany, homeCountry := "US" }, .thirdCountry⟩
def outsideScope : CapitalBranch :=
  { euBranch with statutoryBranch := { euBranch.statutoryBranch with kind := .otherTradingCompany } }

def representative : PermanentRepresentative := ⟨"Person R", "Vertretung der Zweigniederlassung", .yes⟩
def filing : RegisterApplication := CommercialRegisterFiling.Examples.standard

def validApplication : Application := {
  branch := euBranch
  localProcess := ⟨euBranch.statutoryBranch, .application, district.court, .yes⟩
  filing := filing
  actor := .board
  authorisedForCompany := .yes
  corporateExistenceProved := .yes
  domesticAddress := "Hafenstraße 4, Kiel"
  addressVerified := .yes
  businessPurpose := "Handel mit Ausrüstung"
  homeRegistrationRequired := .yes
  homeRegister := "Register A"
  homeNumber := "77"
  companyLegalForm := "AG"
  permanentRepresentatives := [representative]
  representativeRegisterComplete := .yes
}
def thirdApplication : Application := {
  validApplication with
  branch := thirdBranch
  localProcess := ⟨thirdBranch.statutoryBranch, .application, district.court, .yes⟩
  actor := .management
  companyLegalForm := "LLC"
  governingLawDescription := "Recht des Staates New York"
}
def incompleteApplication : Application := {
  thirdApplication with
  actor := .board
  corporateExistenceProved := .no
  businessPurpose := ""
  homeNumber := ""
  companyLegalForm := ""
  governingLawDescription := ""
  permanentRepresentatives := [{ representative with
  powers := "" }]
}
def noForeignRegister : Application :=
  { validApplication with homeRegistrationRequired := .no, homeRegister := "", homeNumber := "" }
def roleOpen : Application := { validApplication with actor := .unresolved }
def wrongFiling : Application :=
  { validApplication with localProcess := { validApplication.localProcess with operation := .filing } }

def agent : ReceivingAgent := ⟨euBranch, "Person A", "Bürostraße 1, Hamburg", .yes, .yes⟩
def endedAgent : ReceivingAgent := { agent with actuallyAuthorised := .no }
def unregistered : RegisteredAgentAuthority := {
  agent := endedAgent
  thirdPartyId := "Dritter B"
  relevantTime := CommercialRegisterPublication.Examples.laterAccess
  recordedAsAgent := .no
  deletion := .absent
  thirdPartyKnowsMissingAuthority := .no
}
def persisted : RegisteredAgentAuthority := { unregistered with recordedAsAgent := .yes }
def exposedEarlier : RegisteredAgentAuthority := {
  persisted with
  deletion := .occurred CommercialRegisterPublication.Examples.earlierAccess
  publication := some CommercialRegisterPublication.Examples.earlierProof
  sameDeletionEntry := .yes
}
def pendingPublication : RegisteredAgentAuthority := {
  exposedEarlier with
  publication := some CommercialRegisterPublication.Examples.ordinary
  relevantTime := CommercialRegisterPublication.Examples.earlierAccess
}
def knownEnding : RegisteredAgentAuthority := { persisted with thirdPartyKnowsMissingAuthority := .yes }
def unknownKnowledge : RegisteredAgentAuthority := { persisted with thirdPartyKnowsMissingAuthority := .unknown }

def occurrence : Observation := .occurred CommercialRegisterFiling.Examples.filedAt

def change : RepresentativeChange := ⟨euBranch, occurrence, .yes, .yes⟩
def notChanged : RepresentativeChange := { change with changesPersonOrAuthority := .no }
def thirdOfficer : ThirdCountryRepresentativeCheck := ⟨thirdBranch, .yes, .no, .no, .unknown, .no, .unknown, .unknown⟩
def euOfficer : ThirdCountryRepresentativeCheck := { thirdOfficer with branch := euBranch }
def barredOfficer : ThirdCountryRepresentativeCheck :=
  { thirdOfficer with occupationalBanEnforceable := .yes, banOverlapsBranchBusiness := .yes }
def protectedAffairs : ThirdCountryRepresentativeCheck :=
  { thirdOfficer with consentRequiredForPropertyAffairs := .yes }
def qualifyingConviction : ThirdCountryRepresentativeCheck := {
  thirdOfficer with
  intentionalCoveredConviction := .yes
  imprisonmentAtLeastOneYear := .yes
  exclusionPeriodRunning := .yes
}
def expiredConviction : ThirdCountryRepresentativeCheck :=
  { qualifyingConviction with exclusionPeriodRunning := .no }
def unresolvedCoverage : ThirdCountryRepresentativeCheck :=
  { barredOfficer with banOverlapsBranchBusiness := .unknown }

def representativeService : RepresentativeService :=
  ⟨euBranch,.declaration,representative.id,representative,"Hafenstraße 4, Kiel","Hafenstraße 4, Kiel",.yes⟩
def wrongRepresentativeAddress : RepresentativeService :=
  { representativeService with actualAddress := agent.address }
def agentService : ReceivingAgentService := ⟨persisted,.legalService,agent.id,agent.address,.yes⟩
def wrongAgentAddress : ReceivingAgentService :=
  { agentService with actualAddress := representativeService.actualAddress }

def insolvency : InsolvencyFiling := ⟨euBranch,.openingRefused,occurrence,.yes,.yes,.permanentRepresentative .yes⟩
def fallback : InsolvencyFiling :=
  { insolvency with
    kind := .similarOpened
    permanentRepresentativeReported := .no
    reporter := .companyLegalRepresentative .yes }
def mistakenFallback : InsolvencyFiling := { fallback with permanentRepresentativeReported := .yes }
def outsideInsolvency : InsolvencyFiling := { insolvency with concernsTheCompanyEstate := .no }

def choice : CentralFilingChoice :=
  ⟨euBranch,[euBranch.statutoryBranch.branchId,"Zweigstelle B"],euBranch.statutoryBranch.branchId,
    "Register A","HRB 321",.amendmentOfArticles,.yes,.yes⟩
def singleBranch : CentralFilingChoice := { choice with domesticBranchIds := [choice.selectedBranch] }
def notArticles : CentralFilingChoice := { choice with document := .other }
def crossRef : CrossReferenceFiling := ⟨choice,"Zweigstelle B",choice.selectedRegister,choice.selectedEntryNumber,.yes,.yes⟩
def wrongNumber : CrossReferenceFiling := { crossRef with entryNumberReported := "HRB 322" }

def dataReceived : Moment := ⟨date("2026-03-16"),0⟩
def deliveredToCourt : Moment := ⟨date("2026-03-17"),3600⟩
def repliedAt : Moment := ⟨date("2026-03-17"),7200⟩
def notice : ForeignCompanyNotice :=
  ⟨euBranch,"BRIS-Nachricht C",euBranch.statutoryBranch.ownerId,euBranch.statutoryBranch.branchId,"Land A","Land A",
    .occurred dataReceived,.yes,.yes,district.court,.occurred deliveredToCourt⟩
def privateNotice : ForeignCompanyNotice := { notice with receivedThroughBRIS := .no }
def wrongCourt : ForeignCompanyNotice := { notice with forwardingCourt := "Registergericht B" }
def reply : ForeignCompanyAcknowledgment := ⟨notice,district.court,notice.id,.yes,.yes,.occurred repliedAt⟩
def wrongReply : ForeignCompanyAcknowledgment := { reply with responseTo := "Andere Nachricht" }
def lateReply : ForeignCompanyAcknowledgment := { reply with respondedPromptly := .no }

def recordMissing : MissingAmendmentApplication := ⟨notice,.absent,.unknown,.yes⟩
def existingFiling : MissingAmendmentApplication :=
  { recordMissing with receivedApplication := .occurred deliveredToCourt, concernsSameChangedFacts := .yes }
def laterFiling : MissingAmendmentApplication := { existingFiling with receivedApplication := .occurred repliedAt }
def unrelatedFiling : MissingAmendmentApplication := { existingFiling with concernsSameChangedFacts := .no }
def unknownFiling : MissingAmendmentApplication := { existingFiling with concernsSameChangedFacts := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem application_matches_corporate_form_court_and_required_information :
    (euBranch.inScope scopeSource).established ∧ (outsideScope.inScope scopeSource).established false ∧
    validApplication.applicant.established ∧ thirdApplication.applicant.established ∧
    incompleteApplication.applicant.established false ∧ wrongFiling.applicant.established false ∧
    validApplication.existence.established ∧ incompleteApplication.existence.established false ∧
    validApplication.branchData.established ∧ incompleteApplication.branchData.established false ∧
    validApplication.homeRegistration.established ∧ noForeignRegister.homeRegistration.established ∧
    incompleteApplication.homeRegistration.established false ∧ validApplication.legalForm.established ∧
    incompleteApplication.legalForm.established false ∧ validApplication.representatives.established ∧
    incompleteApplication.representatives.established false ∧ thirdApplication.thirdCountryLawIndicated.established ∧
    incompleteApplication.thirdCountryLawIndicated.established false := by decide

theorem authority_and_service_follow_registration_publication_and_actual_knowledge :
    agent.mayRegister.established ∧ endedAgent.mayRegister.established false ∧
    persisted.continuesAgainstThirdParty.established ∧ unregistered.continuesAgainstThirdParty.established false ∧
    exposedEarlier.publishedDeletion.established ∧ exposedEarlier.continuesAgainstThirdParty.established false ∧
    pendingPublication.continuesAgainstThirdParty.established ∧ knownEnding.knowledgeBarsReliance.established ∧
    knownEnding.continuesAgainstThirdParty.established false ∧
    !(unknownKnowledge.continuesAgainstThirdParty.established || unknownKnowledge.continuesAgainstThirdParty.established false) ∧
    representativeService.allowed.established ∧ wrongRepresentativeAddress.allowed.established false ∧
    agentService.allowed.established ∧ wrongAgentAddress.allowed.established false := by decide

theorem representative_changes_disqualification_and_insolvency_are_distinct :
    change.mustReport.established ∧ notChanged.mustReport.established false ∧
    thirdOfficer.required.established ∧ thirdOfficer.complies.established ∧ euOfficer.required.established false ∧
    barredOfficer.complies.established false ∧ insolvency.reportRequired.established ∧
    insolvency.responsibleReporter.established ∧ fallback.responsibleReporter.established ∧
    mistakenFallback.responsibleReporter.established false ∧ outsideInsolvency.reportRequired.established false := by decide

theorem central_filing_requires_correct_cross_reference_for_each_other_branch :
    choice.allowed.established ∧ singleBranch.allowed.established false ∧ notArticles.allowed.established false ∧
    crossRef.complies.established ∧ wrongNumber.complies.established false := by decide

theorem bris_review_checks_the_filing_at_court_receipt_time :
    notice.forwardingRequired.established ∧ notice.correctCourt.established ∧
    privateNotice.forwardingRequired.established false ∧ wrongCourt.correctCourt.established false ∧
    reply.complies.established ∧ wrongReply.complies.established false ∧ lateReply.complies.established false ∧
    recordMissing.requestRequired.established ∧ existingFiling.requestRequired.established false ∧
    laterFiling.requestRequired.established ∧ unrelatedFiling.requestRequired.established ∧
    !(unknownFiling.requestRequired.established || unknownFiling.requestRequired.established false) := by decide

private def mk (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-capital-branch-" ++ id, details, answers, review.asOf.tick?, [], []⟩

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def sample (id details source result : String) (guard : Guard) : PackageCase :=
  mk id details [outcome source result guard]

private def applicationCase (id text : String) (a : Application) : PackageCase := mk id text [
  outcome applicantSource "Das gesetzlich zuständige Organ meldet die Errichtung ordnungsgemäß an" a.applicant,
  outcome existenceSource "Das Bestehen der Gesellschaft ist nachgewiesen" a.existence,
  outcome branchDataSource "Inländische Geschäftsanschrift und Gegenstand sind angegeben" a.branchData,
  outcome homeRegisterSource "Die nach dem Sitzrecht erforderlichen Registerangaben liegen vor" a.homeRegistration,
  outcome legalFormSource "Die Rechtsform ist angegeben" a.legalForm,
  outcome representativeSource "Ständige Vertreter und deren Befugnisse sind vollständig angegeben" a.representatives,
  outcome governingLawSource "Das maßgebliche Drittstaatenrecht ist benannt" a.thirdCountryLawIndicated]

private def authorityCase (id text : String) (a : RegisteredAgentAuthority) : PackageCase := mk id text [
  outcome continuedAuthoritySource "Die Empfangsberechtigung gilt dem Dritten gegenüber als fortbestehend" a.continuesAgainstThirdParty,
  outcome knownRevocationSource "Kenntnis von der fehlenden Empfangsberechtigung schließt den Vertrauensschutz aus" a.knowledgeBarsReliance]

private def officerCase (id text : String) (a : ThirdCountryRepresentativeCheck) : PackageCase := mk id text [
  review.finding "third-country-check-required" [disqualificationSource] "Die inländischen Bestellungshindernisse gelten entsprechend" a.required,
  review.finding "third-country-check-complies" [disqualificationSource] "Die entsprechend geltenden Bestellungshindernisse greifen nicht" a.complies]

private def insolvencyCase (id text : String) (a : InsolvencyFiling) : PackageCase := mk id text [
  review.finding "insolvency-must-be-reported" [insolvencySource] "Der Insolvenzvorgang ist anzumelden" a.reportRequired,
  review.finding "reporter-is-responsible" [insolvencySource] "Die bezeichnete Person ist für die Anmeldung verantwortlich" a.responsibleReporter]

private def forwardingCase (id text : String) (n : ForeignCompanyNotice) : PackageCase := mk id text [
  review.finding "forwarding-required" [forwardingSource] "Die Landesjustizverwaltung muss diese BRIS-Daten weiterleiten" n.forwardingRequired,
  review.finding "forwarded-to-local-court" [forwardingSource] "Die Daten werden an das zuständige Gericht der inländischen Zweigniederlassung geleitet" n.correctCourt]

def cases : List PackageCase := [
  sample "foreign-ag" "Eine ausländische Aktiengesellschaft errichtet eine inländische Zweigniederlassung." scopeSource "Die ergänzenden Vorschriften gelten" (euBranch.inScope scopeSource),
  sample "other-entity" "Die Zweigniederlassung gehört zu einer sonstigen Handelsgesellschaft." scopeSource "Die ergänzenden Vorschriften gelten" (outsideScope.inScope scopeSource),
  applicationCase "board" "Der Vorstand der ausländischen Aktiengesellschaft meldet die Zweigniederlassung mit den erforderlichen Belegen an." validApplication,
  applicationCase "third-country-management" "Der Geschäftsführer einer Drittstaatengesellschaft legt vollständige Informationen einschließlich des anwendbaren Rechts vor." thirdApplication,
  applicationCase "incomplete" "Die GmbH-Anmeldung geht ohne zuständiges Organ, Existenznachweis, Gegenstand und mehrere Pflichtangaben ein." incompleteApplication,
  applicationCase "home-register-not-required" "Das Sitzrecht sieht für diese Gesellschaft keine Registereintragung vor." noForeignRegister,
  applicationCase "actor-open" "Die Organstellung ist noch ungeklärt." roleOpen,
  applicationCase "wrong-kind-of-proceeding" "Die Partei hat eine Unterlage eingereicht, meldet damit die Errichtung aber nicht an." wrongFiling,
  sample "agent" "Die Gesellschaft bestellt eine Empfangsperson mit inländischer Anschrift." agentSource "Die Empfangsperson kann angemeldet werden" agent.mayRegister,
  sample "former-agent" "Die genannte Person ist nicht mehr zum Empfang für die Gesellschaft berechtigt." agentSource "Die Empfangsperson kann angemeldet werden" endedAgent.mayRegister,
  authorityCase "authority-persists" "Der Dritte kennt den Widerruf nicht. Die eingetragene Empfangsbefugnis wurde noch nicht gelöscht." persisted,
  authorityCase "deletion-unpublished" "Die Löschung wurde eingetragen. Im maßgeblichen Zeitpunkt war sie noch nicht bekannt gemacht." pendingPublication,
  authorityCase "published-deletion" "Die konkrete Löschung war bei der Zustellung bereits veröffentlicht." exposedEarlier,
  authorityCase "known-revocation" "Der Dritte weiß bereits vor der Löschung, dass die Empfangsbefugnis entfallen ist." knownEnding,
  authorityCase "knowledge-open" "Ob der Dritte vom Entfallen der Empfangsbefugnis wusste, ist ungeklärt." unknownKnowledge,
  authorityCase "unregistered-agent" "Die frühere Empfangsperson war nicht eingetragen." unregistered,
  sample "representative-change" "Die Befugnisse eines ständigen Vertreters ändern sich." changesSource "Der betroffene Vorgang ist durch den zuständigen Vertreter anzumelden" change.mustReport,
  sample "no-representative-change" "Die mitgeteilte Tatsache betrifft weder eine Person noch deren Vertretungsmacht." changesSource "Der betroffene Vorgang ist durch den zuständigen Vertreter anzumelden" notChanged.mustReport,
  officerCase "third-country-check" "Der gesetzliche Vertreter einer Drittstaatengesellschaft unterliegt der entsprechenden deutschen Prüfung." thirdOfficer,
  officerCase "eu-check-excluded" "Der Vertreter einer Gesellschaft nach dem Recht eines EU-Mitgliedstaats fällt nicht unter diese Drittstaatenprüfung." euOfficer,
  officerCase "third-country-officer-barred" "Ein entsprechend anwendbares deutsches Bestellungshindernis ist festgestellt." barredOfficer,
  officerCase "property-consent-order" "Für die Vermögensangelegenheiten der betreuten Person gilt ein Einwilligungsvorbehalt." protectedAffairs,
  officerCase "qualifying-conviction" "Die vorsätzliche Vergleichstat erfüllt das Strafmaß und der Ausschluss läuft noch." qualifyingConviction,
  officerCase "expired-exclusion" "Die Verurteilung fällt nach Ablauf der Ausschlussfrist nicht mehr ins Gewicht." expiredConviction,
  officerCase "overlap-open" "Es ist noch ungeklärt, ob das Gewerbeverbot die Tätigkeit der Zweigniederlassung erfasst." unresolvedCoverage,
  sample "representative-service" "Der ständige Vertreter erhält die Erklärung an der eingetragenen Geschäftsanschrift der Zweigniederlassung." serveRepresentativeSource "Der Zustellungsweg an den ständigen Vertreter ist eröffnet" representativeService.allowed,
  sample "representative-address-mismatch" "Die Erklärung an den ständigen Vertreter geht an eine andere Anschrift." serveRepresentativeSource "Der Zustellungsweg an den ständigen Vertreter ist eröffnet" wrongRepresentativeAddress.allowed,
  sample "agent-service" "Die Zustellung erfolgt an der eingetragenen eigenen Anschrift der Empfangsperson." serveAgentSource "Der eigene Zustellungsweg an die Empfangsperson ist eröffnet" agentService.allowed,
  sample "agent-address-mismatch" "Die Empfangsperson soll unter der Geschäftsanschrift der Zweigniederlassung erreicht werden, die nicht als ihre Empfangsanschrift eingetragen ist." serveAgentSource "Der eigene Zustellungsweg an die Empfangsperson ist eröffnet" wrongAgentAddress.allowed,
  insolvencyCase "insolvency-refused" "Die Eröffnung über das Gesellschaftsvermögen wurde abgelehnt und ein ständiger Vertreter ist angemeldet." insolvency,
  insolvencyCase "fallback-reporter" "Ein ähnliches Verfahren wurde eröffnet und es ist kein ständiger Vertreter angemeldet." fallback,
  insolvencyCase "wrong-fallback" "Der gesetzliche Vertreter meldet, obwohl ein ständiger Vertreter angemeldet ist." mistakenFallback,
  insolvencyCase "other-estate" "Das Insolvenzverfahren betrifft das Vermögen eines Dritten." outsideInsolvency,
  sample "single-selected-register" "Die Gesellschaft wählt für die Satzungsänderung eines von zwei inländischen Registern." filingChoiceSource "Eine einmalige Einreichung im ausgewählten Register genügt" choice.allowed,
  sample "only-one-branch" "Die Gesellschaft unterhält nur eine inländische Zweigniederlassung." filingChoiceSource "Eine einmalige Einreichung im ausgewählten Register genügt" singleBranch.allowed,
  sample "not-an-articles-document" "Die Gesellschaft will ein anderes Dokument über denselben Wahlweg einreichen." filingChoiceSource "Eine einmalige Einreichung im ausgewählten Register genügt" notArticles.allowed,
  sample "correct-cross-reference" "Beim Register der anderen Zweigniederlassung nennt der Anmeldepflichtige das gewählte Register und die richtige Nummer." crossReferenceSource "Der erforderliche Registerverweis ist ordnungsgemäß angemeldet" crossRef.complies,
  sample "wrong-cross-reference" "Die Verweisanmeldung enthält eine fremde Eintragungsnummer." crossReferenceSource "Der erforderliche Registerverweis ist ordnungsgemäß angemeldet" wrongNumber.complies,
  forwardingCase "matching-bris-forwarding" "Entgegengenommene BRIS-Daten werden an das zuständige inländische Registergericht weitergeleitet." notice,
  forwardingCase "outside-bris" "Die Nachricht über die ausländische Gesellschaft wird direkt per E-Mail zugeschickt." privateNotice,
  forwardingCase "forwarded-to-unrelated-court" "Die BRIS-Nachricht betrifft die Gesellschaft, wird aber an ein unzuständiges Gericht weitergeleitet." wrongCourt,
  sample "matching-ack" "Das örtlich zuständige Registergericht bestätigt genau diese Meldung unverzüglich über BRIS." acknowledgmentSource "Der Eingang wurde ordnungsgemäß über BRIS bestätigt" reply.complies,
  sample "unrelated-ack" "Die Rückmeldung bezeichnet eine andere BRIS-Nachricht." acknowledgmentSource "Der Eingang wurde ordnungsgemäß über BRIS bestätigt" wrongReply.complies,
  sample "late-ack" "Das Gericht bestätigt die Änderungsmeldung schuldhaft verspätet." acknowledgmentSource "Der Eingang wurde ordnungsgemäß über BRIS bestätigt" lateReply.complies,
  sample "missing-application" "Beim BRIS-Eingang liegt keine Anmeldung vor." requestSource "Das Registergericht fordert zur unverzüglichen Anmeldung der geänderten Tatsache auf" recordMissing.requestRequired,
  sample "matching-application" "Bei Eingang beim Registergericht liegt eine Anmeldung derselben Tatsache vor." requestSource "Das Registergericht fordert zur unverzüglichen Anmeldung der geänderten Tatsache auf" existingFiling.requestRequired,
  sample "application-arrived-late" "Die Anmeldung derselben Tatsache geht erst nach der Mitteilung ein." requestSource "Das Registergericht fordert zur unverzüglichen Anmeldung der geänderten Tatsache auf" laterFiling.requestRequired,
  sample "different-fact-application" "Bei BRIS-Eingang liegt lediglich eine Anmeldung einer anderen Tatsache vor." requestSource "Das Registergericht fordert zur unverzüglichen Anmeldung der geänderten Tatsache auf" unrelatedFiling.requestRequired,
  sample "application-subject-open" "Die Zuordnung der rechtzeitig eingegangenen Anmeldung zur mitgeteilten Tatsache ist offen." requestSource "Das Registergericht fordert zur unverzüglichen Anmeldung der geänderten Tatsache auf" unknownFiling.requestRequired
]

end GermanLegalLean.HGB.ForeignCapitalCompanyBranch.Examples

namespace GermanLegalLean.HGB.ForeignCapitalCompanyBranch

def package : BGB.Package :=
  ⟨"foreign-capital-company-branch", "Inländische Zweigniederlassungen ausländischer Kapitalgesellschaften nach § 13e HGB", Examples.cases⟩

end GermanLegalLean.HGB.ForeignCapitalCompanyBranch
