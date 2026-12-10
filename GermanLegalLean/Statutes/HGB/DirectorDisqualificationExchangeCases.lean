import GermanLegalLean.Statutes.HGB.DirectorDisqualificationExchange
import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetworkCases
import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthorityCases

namespace GermanLegalLean.HGB.DirectorDisqualificationExchange.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { EuropeanRegisterNetwork.Examples.review with subject := "BRIS · fiktives Ersuchen 9c" }
def received : Observation := .occurred review.asOf

def request : RequestScope :=
  ⟨review,EuropeanRegisterNetwork.Examples.operator,"Ersuchen 9c","Testperson 9c",
    .gmbhManagingDirector,"Registerstelle im EU-Ausland",.otherEU,.yes,.yes⟩
def protocol : Protocol := ⟨.centralEuropean,.yes,.yes,.yes,.notApplicable⟩
def incoming : Incoming := ⟨request,received,protocol⟩
def board : Incoming := { incoming with scope := { request with role := .agBoardMember } }
def wrongState : Incoming := { incoming with scope := { request with foreignLaw := .thirdCountry } }
def boardWrongState : Incoming := { board with scope := { board.scope with foreignLaw := .thirdCountry } }
def early : Incoming :=
  let asOf : Moment := ⟨date("2023-07-31"),86399⟩
  let office := { CompanyRegister.Examples.delegated with assessment := { review with asOf := asOf } }
  ⟨{ request with assessment := { review with asOf := asOf }, registerOperator := .companyRegister office },
     .occurred asOf,protocol⟩
def wrongRole : Incoming := { incoming with scope := { request with role := .other } }
def roleUnresolved : Incoming := { incoming with scope := { request with role := .unresolved } }
def unencrypted : Incoming := { incoming with protocol := { protocol with encryptedEndToEnd := .no } }
def applicableProcedureOpen : Incoming := { incoming with protocol := { protocol with nationalProcedure := .unresolved } }
def nationalProcedureMissing : Incoming := { incoming with protocol := { protocol with nationalProcedure := .followed .no } }

def courtRequest : Outgoing :=
  ⟨request,EuropeanRegisterNetwork.Examples.official,received,received,protocol⟩
def noCourtRequest : Outgoing := { courtRequest with requested := .absent }
def reply : ForeignReply :=
  ⟨request.id,request.personId,request.foreignAuthorityId,courtRequest.requestingCourt.collection.keeper,received,.yes⟩
def wrongCourtReply : ForeignReply := { reply with destinationCourt := "Ein anderes Registergericht" }
def wrongPersonReply : ForeignReply := { reply with personId := "Andere Testperson" }

def federalQuery : RegisterQuery := ⟨incoming,.federalCentral,.yes,.yes⟩
def tradeQuery : RegisterQuery := { federalQuery with origin := .centralTrade }
def needlessFederalQuery : RegisterQuery := { federalQuery with neededForAnswer := .no }
def unlawfullyScopedTradeQuery : RegisterQuery := { tradeQuery with subjectSpecificPrerequisitesMet := .no }
def applicabilityOpen : RegisterQuery := { tradeQuery with subjectSpecificPrerequisitesMet := .unknown }

def baseFederalReport : RegistryReport :=
  ⟨.federalCentral,request.id,request.personId,received,.yes,.no,[]⟩
def baseTradeReport : RegistryReport := { baseFederalReport with origin := .centralTrade }
def activeConviction : Impediment := .qualifyingConviction .yes .yes .yes
def expiredConviction : Impediment := .qualifyingConviction .yes .yes .no

def boardDisqualified : ResponseAssessment :=
  ⟨board,{ baseFederalReport with impediments := [activeConviction], relevantInformation := .yes },baseTradeReport,.no,.no⟩
def boardBadMatch : ResponseAssessment :=
  { boardDisqualified with federal := { boardDisqualified.federal with personId := "Andere Testperson" } }
def directorBanned : ResponseAssessment :=
  ⟨incoming,baseFederalReport,
    { baseTradeReport with relevantInformation := .yes, impediments := [.officialOccupationalBan .yes .yes] },.no,.no⟩
def directorBadMatch : ResponseAssessment :=
  { directorBanned with trade := { directorBanned.trade with requestId := "Ein anderes Ersuchen" } }

def onlyExpired : ResponseAssessment :=
  ⟨incoming,{ baseFederalReport with impediments := [expiredConviction], relevantInformation := .yes },baseTradeReport,.no,.no⟩
def onlyIncapacity : ResponseAssessment :=
  ⟨incoming,{ baseFederalReport with impediments := [.generalLegalIncapacity] },baseTradeReport,.no,.no⟩
def disputedDuration : ResponseAssessment :=
  let report := { baseFederalReport with
    impediments := [.qualifyingConviction .yes .yes .disputed]
    relevantInformation := .yes
  }
  ⟨incoming,report,baseTradeReport,.no,.no⟩

def missingRegisterReport : ResponseAssessment :=
  { directorBanned with federal := { baseFederalReport with received := .absent } }
def completeWithoutUnneededRegister : ResponseAssessment := { missingRegisterReport with federalNotNeeded := .yes }
def waiverOfRegisterOpen : ResponseAssessment := { missingRegisterReport with federalNotNeeded := .unknown }

def retained : PersonalRecord :=
  ⟨.inbound incoming,request.personId,request.id,.requestingState,received,.yes,.yes,.no⟩
def neededToConduct : PersonalRecord :=
  ⟨.outbound courtRequest,request.personId,request.id,.requestingCourt,received,.yes,.no,.yes⟩
def unwantedData : PersonalRecord := { retained with personId := "Nicht betroffene Person" }
def noLongerNeeded : PersonalRecord := { retained with neededForAnswering := .no }
def needDisputed : PersonalRecord := { retained with neededForAnswering := .disputed }
def promptlyErased : Erasure := ⟨noLongerNeeded,received,received,.yes⟩
def keptAfterPurpose : Erasure := { promptlyErased with erased := .absent }

def ordinance : ExchangeOrdinance :=
  ⟨CompanyRegisterAuthority.Examples.technicalRules,.responseSpecifications,.yes,.yes⟩

private def ordinanceExamples : List (String × String × OrdinanceTopic) := [
  ("response-content","Inhalt und Frist der Beantwortung",.responseSpecifications),
  ("technical-handling","Technische Einzelheiten des Datenempfangs und der Weitergabe",.technicalTransmission),
  ("personal-data","Speicherung, Berichtigung und Löschung personenbezogener Daten",.handlingPersonalData),
  ("assess-register-data","Prüfung der Auskünfte aus Bundes- und Gewerbezentralregister",.disqualificationReview),
  ("request-specifications","Fristen und Form der Durchführung der Ersuchen",.conductingSpecifications)
]

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem incoming_requests_are_role_specific_and_valid_from_the_applicable_date :
    incoming.responsible.established ∧ board.responsible.established ∧ wrongState.responsible.established false ∧
    boardWrongState.responsible.established false ∧ wrongRole.responsible.established false ∧
    early.responsible.established false ∧
    !(roleUnresolved.responsible.established || roleUnresolved.responsible.established false) := by decide

theorem procedure_distinguishes_competence_protocol_and_court_forwarding :
    incoming.procedure.established ∧ unencrypted.responsible.established ∧ unencrypted.procedure.established false ∧
    !(applicableProcedureOpen.procedure.established || applicableProcedureOpen.procedure.established false) ∧
    nationalProcedureMissing.procedure.established false ∧ courtRequest.procedure.established ∧
    noCourtRequest.conduct.established false ∧ (courtRequest.forward reply).established ∧
    (courtRequest.forward wrongCourtReply).established false ∧ (courtRequest.forward wrongPersonReply).established false := by decide

theorem only_needed_authorised_queries_to_the_listed_registers_are_permitted :
    federalQuery.access.established ∧ tradeQuery.access.established ∧ needlessFederalQuery.access.established false ∧
    unlawfullyScopedTradeQuery.access.established false ∧
    !(applicabilityOpen.access.established || applicabilityOpen.access.established false) := by decide

theorem restricted_response_checks_identity_and_separates_status_from_information :
    directorBanned.response = some ⟨true,true⟩ ∧ boardDisqualified.response = some ⟨true,true⟩ ∧
    onlyExpired.response = some ⟨false,true⟩ ∧ onlyIncapacity.response = some ⟨false,false⟩ ∧
    boardBadMatch.response = none ∧ directorBadMatch.response = none ∧ disputedDuration.response = none ∧
    missingRegisterReport.response = none ∧
    completeWithoutUnneededRegister.response = some ⟨true,true⟩ ∧ waiverOfRegisterOpen.response = none ∧
    (directorBanned.releaseAllowed (.limited ⟨true,true⟩)).established ∧
    (directorBanned.releaseAllowed (.limited ⟨false,true⟩)).established false ∧
    (directorBanned.releaseAllowed .substantiveDetails).established false := by decide

theorem data_processing_and_deletion_depend_on_the_purpose_of_each_record :
    (retained.processing .answering).established ∧ (neededToConduct.processing .conducting).established ∧
    (retained.processing .other).established false ∧ (unwantedData.processing .answering).established false ∧
    retained.erasePromptly.established false ∧ neededToConduct.erasePromptly.established false ∧
    noLongerNeeded.erasePromptly.established ∧
    !(needDisputed.erasePromptly.established || needDisputed.erasePromptly.established false) ∧
    promptlyErased.fulfilled.established ∧ keptAfterPurpose.fulfilled.established false := by decide

theorem ordinance_topics_preserve_the_statutory_reply_limits :
    ordinanceExamples.all (fun (_, _, topic) =>
      ({ ordinance with topic := topic } : ExchangeOrdinance).authorised.established) = true ∧
    ordinanceExamples.all (fun (_, _, topic) =>
      ({ ordinance with topic := topic, respectsResponseRestriction := .no } : ExchangeOrdinance).authorised.established false) =
      true ∧
    ({ ordinance with topic := .otherNecessaryRequestRule } : ExchangeOrdinance).authorised.established ∧
    ({ ordinance with topic := .outside } : ExchangeOrdinance).authorised.established false := by decide

private def row (id description : String) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-disqualification-exchange-" ++ id,description,answers,review.asOf.tick?,[],[]⟩

private def finding (id source outcome : String) (guard : Guard) : BGB.Branch String :=
  review.finding id [source] outcome guard

private def inboundCase (id description : String) (request : Incoming) : PackageCase :=
  row id description [
    review.finding "inbound-competence" ([incomingSource,request.scope.role.inboundRoleSource].eraseDups)
      "Unternehmensregister ist für die Antwort auf das konkrete Ersuchen zuständig" request.responsible,
    finding "inbound-procedure" procedureSource
      "Das europäische und gegebenenfalls das ergänzende deutsche Verfahren sind gewahrt" request.procedure]

private def outboundCase (id description : String) (request : Outgoing) (answer : ForeignReply) : PackageCase :=
  row id description [
    finding "outbound-request" outgoingSource "Unternehmensregister führt auf Gerichtsanfrage das Ersuchen durch" request.conduct,
    finding "outbound-procedure" procedureSource "Die Durchführung entspricht den maßgeblichen Verfahren" request.procedure,
    finding "foreign-reply-forward" forwardSource "Antwort ist an das anfragende Registergericht weiterzuleiten"
      (request.forward answer)]

private def registryCase (id description : String) (q : RegisterQuery) : PackageCase :=
  row id description [finding "national-register-information" q.origin.accessSource
    "Die notwendige Auskunft aus dem bezeichneten Register ist für dieses Ersuchen eröffnet" q.access]

private def responseCase (id description : String) (a : ResponseAssessment) (content : ReplyContent) : PackageCase :=
  let permitted := a.releaseAllowed content
  row id description [
    review.finding "restricted-response" [restrictedResponseSource,noDetailsSource]
      "Die beantragte Übermittlung beschränkt sich auf die gesetzlich zulässigen Angaben" permitted,
    review.finding "report-disqualification-status" [disqualificationSource,a.incoming.scope.role.responseSource]
      "Die zulässige Angabe zum Bestellungshindernis ist für die konkret angefragte Organfunktion geklärt"
      a.canStateDisqualification,
    finding "report-relevant-information-status" registerInfoSource
      "Die zulässige Angabe zum Vorhandensein einschlägiger Registerinformationen ist geklärt"
      a.canStateRegisterInformation]

private def dataCase (id description : String) (e : Erasure) (purpose : HandlingPurpose) : PackageCase :=
  row id description [
    finding "personal-data-processing" processingSource "Verarbeitung ist für den konkreten Ersuchenszweck zugelassen"
      (e.data.processing purpose),
    finding "personal-data-deletion" deletionSource "Der Datensatz ist unverzüglich zu löschen" e.data.erasePromptly,
    finding "personal-data-deletion-complied" deletionSource "Die vorgeschriebene Löschung ist unverzüglich erfolgt"
      e.fulfilled]

private def ordinanceCase (id description : String) (o : ExchangeOrdinance) : PackageCase :=
  row id description [
    review.finding "ordinance-for-exchange" o.topic.sources "Verordnungsbestimmung ist von der Ermächtigung erfasst"
      o.authorised]

def cases : List PackageCase := [
  inboundCase "gmbh-incoming" "Eine EU-Behörde ersucht über BRIS um Auskunft zur Bestellung als GmbH-Geschäftsführer." incoming,
  inboundCase "ag-incoming" "Eine EU-Behörde ersucht über BRIS um Auskunft zur Bestellung als AG-Vorstandsmitglied." board,
  inboundCase "third-state-gmbh" "Das Ersuchen zu einer GmbH kommt von einer Stelle eines Drittstaats." wrongState,
  inboundCase "third-state-ag" "Das Ersuchen zu einer AG kommt von einer Stelle eines Drittstaats." boardWrongState,
  inboundCase "early-request" "Der Bewertungszeitpunkt liegt unmittelbar vor Anwendbarkeit der Absätze 1 bis 5." early,
  inboundCase "different-role" "Das Ersuchen betrifft eine andere Organfunktion." wrongRole,
  inboundCase "role-unresolved" "Die betroffene Organfunktion ist noch nicht identifiziert." roleUnresolved,
  inboundCase "not-encrypted" "Das zulässige Ersuchen soll ohne Ende-zu-Ende-Verschlüsselung beantwortet werden." unencrypted,
  inboundCase "national-procedure-open" "Anwendbarkeit einer ergänzenden Verordnung bleibt offen." applicableProcedureOpen,
  inboundCase "national-procedure-missing" "Eine anwendbare ergänzende Verfahrensverordnung wird nachweislich nicht eingehalten."
    nationalProcedureMissing,
  outboundCase "requested-by-court" "Registergericht fragt an. Die konkrete Antwort trifft aus dem ersuchten EU-Staat ein."
    courtRequest reply,
  outboundCase "not-requested-by-court" "Für die Abfrage fehlt die vorausgesetzte Anfrage eines Registergerichts."
    noCourtRequest reply,
  outboundCase "wrong-court" "Die Rückmeldung soll an ein anderes Gericht weitergegeben werden." courtRequest wrongCourtReply,
  outboundCase "wrong-person" "Die Antwort bezieht sich auf eine andere Person." courtRequest wrongPersonReply,
  registryCase "needed-federal-register" "Eine erforderliche Auskunft aus dem Bundeszentralregister ist rechtlich eröffnet."
    federalQuery,
  registryCase "needed-trade-register" "Eine erforderliche Auskunft aus dem Gewerbezentralregister ist rechtlich eröffnet."
    tradeQuery,
  registryCase "unneeded-federal-register" "Für die Antwort werden die angefragten BZR-Daten im Einzelfall nicht benötigt."
    needlessFederalQuery,
  registryCase "trade-register-scope-missing" "Voraussetzungen des § 150c Abs. 3 GewO liegen nicht vor." unlawfullyScopedTradeQuery,
  registryCase "trade-register-scope-open" "Voraussetzungen des § 150c Abs. 3 GewO sind ungeklärt." applicabilityOpen,
  responseCase "gmbh-banned" "Ein wirksames und sachlich einschlägiges Gewerbeverbot ist im GZR belegt."
    directorBanned (.limited ⟨true,true⟩),
  responseCase "ag-conviction" "Ein Bestellungshindernis für den AG-Vorstand ist aus einer einschlägigen Verurteilung belegt."
    boardDisqualified (.limited ⟨true,true⟩),
  responseCase "gmbh-reply-scope-mismatch" "GZR-Auskunft betrifft ein anderes Ersuchen." directorBadMatch (.limited ⟨true,true⟩),
  responseCase "ag-reply-scope-mismatch" "BZR-Auskunft betrifft eine andere Person." boardBadMatch (.limited ⟨true,true⟩),
  responseCase "expired-conviction" "Die Information ist enthalten. Die Rechtswirkung des Ausschlusses ist abgelaufen."
    onlyExpired (.limited ⟨false,true⟩),
  responseCase "civil-capacity-only" "Der Sachverhalt betrifft lediglich die allgemeine Geschäftsfähigkeit."
    onlyIncapacity (.limited ⟨false,false⟩),
  responseCase "disqualification-open" "Fortdauer der Ausschlusswirkung einer Verurteilung ist streitig."
    disputedDuration (.limited ⟨true,true⟩),
  responseCase "incomplete-register-information" "Die BZR-Auskunft ist noch nicht eingegangen."
    missingRegisterReport (.limited ⟨true,true⟩),
  responseCase "unneeded-second-register" "Das Gewerbeverbot ist durch die erforderliche GZR-Auskunft belegt. Eine zusätzliche BZR-Auskunft ist nachweislich entbehrlich."
    completeWithoutUnneededRegister (.limited ⟨true,true⟩),
  responseCase "second-register-need-open" "Ob eine weitere Auskunft zur vollständigen Beantwortung nötig ist, ist ungeklärt."
    waiverOfRegisterOpen (.limited ⟨true,true⟩),
  responseCase "contrary-response" "Die vorgeschlagene Antwort widerspricht dem belegten Bestellungshindernis."
    directorBanned (.limited ⟨false,true⟩),
  responseCase "substantive-details" "Die geplante BRIS-Antwort enthält weitergehende Gründe der Disqualifikation."
    directorBanned .substantiveDetails,
  dataCase "answer-processing" "Ersuchender Mitgliedstaat lieferte weiterhin notwendige Daten zur Beantwortung."
    { promptlyErased with data := retained } .answering,
  dataCase "conduct-processing" "Registergericht lieferte weiterhin notwendige Daten zur Durchführung."
    { promptlyErased with data := neededToConduct } .conducting,
  dataCase "other-processing-purpose" "Personenbezogene Daten sollen für einen anderen Zweck verwendet werden."
    { promptlyErased with data := retained } .other,
  dataCase "wrong-person-processing" "Der zu verarbeitende Datensatz betrifft eine andere Person als das Ersuchen."
    { promptlyErased with data := unwantedData } .answering,
  dataCase "purpose-ended" "Die Daten werden für beide Ersuchenszwecke nicht mehr benötigt. Die Löschung erfolgt unverzüglich."
    promptlyErased .answering,
  dataCase "purpose-ended-data-retained" "Die Daten werden für beide Ersuchenszwecke nicht mehr benötigt und bleiben gespeichert."
    keptAfterPurpose .answering,
  dataCase "retention-need-disputed" "Die fortbestehende Erforderlichkeit für die Beantwortung ist streitig."
    { promptlyErased with data := needDisputed } .answering
] ++ ordinanceExamples.flatMap (fun (id, description, topic) => [
  ordinanceCase id description { ordinance with topic := topic },
  ordinanceCase (id ++ "-excess") ("Die vorgeschlagene Regelung lässt weitergehende Angaben zu. Gegenstand: " ++ description)
    { ordinance with topic := topic, respectsResponseRestriction := .no }
]) ++ [
  ordinanceCase "other-necessary-rule" "Erforderliche, im Katalog nicht ausdrücklich benannte Verfahrensfrage desselben Ersuchens."
    { ordinance with topic := .otherNecessaryRequestRule },
  ordinanceCase "outside-procedure" "Regelung betrifft keinen Zusammenhang mit der Beantwortung oder Durchführung."
    { ordinance with topic := .outside }
]

end GermanLegalLean.HGB.DirectorDisqualificationExchange.Examples

namespace GermanLegalLean.HGB.DirectorDisqualificationExchange

def package : BGB.Package :=
  ⟨"director-disqualification-exchange","BRIS-Ersuchen über disqualifizierte Personen nach § 9c HGB",Examples.cases⟩

end GermanLegalLean.HGB.DirectorDisqualificationExchange
