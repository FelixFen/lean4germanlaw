import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetwork
import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthority

namespace GermanLegalLean.HGB.DirectorDisqualificationExchange

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open EuropeanRegisterNetwork (Jurisdiction Platform Supplier)

abbrev incomingSource := "hgb.9c.1.1.incoming-request"
abbrev gmbhSource := "hgb.9c.1.1.1.gmbh-director"
abbrev agSource := "hgb.9c.1.1.2.ag-board-member"
abbrev outgoingSource := "hgb.9c.1.2.outgoing-request"
abbrev forwardSource := "hgb.9c.1.2.forward-to-requesting-court"
abbrev federalRegisterSource := "hgb.9c.2.1.federal-central-register"
abbrev tradeRegisterSource := "hgb.9c.2.1.central-trade-register"
abbrev procedureSource := "hgb.9c.3.1.applicable-procedures"
abbrev restrictedResponseSource := "hgb.9c.4.1.limited-response"
abbrev disqualificationSource := "hgb.9c.4.1.1.disqualification-status"
abbrev gmbhResponseSource := "hgb.9c.4.1.1.a.gmbh-disqualification-status"
abbrev agResponseSource := "hgb.9c.4.1.1.b.ag-disqualification-status"
abbrev registerInfoSource := "hgb.9c.4.1.2.relevant-register-information"
abbrev noDetailsSource := "hgb.9c.4.2.no-further-disqualification-details"
abbrev processingSource := "hgb.9c.5.1.purpose-bound-processing"
abbrev deletionSource := "hgb.9c.5.2.prompt-deletion"
abbrev ordinanceSource := "hgb.9c.6.1.procedural-ordinance"

inductive Role where
  | gmbhManagingDirector | agBoardMember | other | unresolved
  deriving BEq, Repr

def Role.inboundRoleSource (role : Role) : String :=
  match role with
  | .gmbhManagingDirector => gmbhSource
  | .agBoardMember => agSource
  | _ => incomingSource

def Role.responseSource (role : Role) : String :=
  match role with
  | .gmbhManagingDirector => gmbhResponseSource
  | .agBoardMember => agResponseSource
  | _ => disqualificationSource

def Role.inScope (role : Role) (source : String) : Guard :=
  match role with
  | .gmbhManagingDirector | .agBoardMember => .top
  | .other => .bottom
  | .unresolved => .fact "Ersuchen ist einer in § 9c genannten Organfunktion zugeordnet" .unknown [source]

structure RequestScope where
  assessment : Assessment
  registerOperator : Supplier
  id : String
  personId : String
  role : Role
  foreignAuthorityId : String
  foreignLaw : Jurisdiction
  underArticle13i : Evidence := .unknown
  individualNecessaryData : Evidence := .unknown
  deriving Repr

def RequestScope.operative (r : RequestScope) (source : String) : Guard := .all [
  r.assessment.scope source,
  .check "Absätze 1 bis 5 sind seit dem 1. August 2023 anwendbar (Art. 88 Abs. 1 EGHGB)"
    (Moment.noLaterThan ⟨date("2023-08-01"),0⟩ r.assessment.asOf),
  r.registerOperator.operatorAt r.assessment.asOf source,
  .check "Ersuchen, betroffene Person und ausländische Stelle sind identifiziert"
    (!r.id.isEmpty && !r.personId.isEmpty && !r.foreignAuthorityId.isEmpty),
  r.foreignLaw.otherContractingState source,
  .fact "Das konkrete Ersuchen fällt unter Art. 13i der Richtlinie (EU) 2017/1132"
    r.underArticle13i [source],
  .fact "Abfrage betrifft genau eine Person und verwendet nur erforderliche Identifizierungsdaten"
    r.individualNecessaryData [source]]

inductive NationalProcedure where
  | notApplicable | followed (requirementsMet : Evidence) | unresolved
  deriving Repr

structure Protocol where
  centralPlatform : Platform
  euAnnexSatisfied : Evidence := .unknown
  encryptedEndToEnd : Evidence := .unknown
  linkedToRequest : Evidence := .unknown
  nationalProcedure : NationalProcedure := .unresolved
  deriving Repr

def Protocol.complies (p : Protocol) : Guard := .all [
  p.centralPlatform.central procedureSource,
  .fact "Maßgebliches Verfahren nach Durchführungsverordnung (EU) 2021/1042, Anhang Nr. 16, ist eingehalten"
    p.euAnnexSatisfied [procedureSource],
  .fact "Ersuchen und Antwort werden Ende-zu-Ende verschlüsselt übertragen" p.encryptedEndToEnd [procedureSource],
  .fact "Nachricht ist mit genau derselben BRIS-Anforderung korreliert" p.linkedToRequest [procedureSource],
  match p.nationalProcedure with
  | .notApplicable => .top
  | .followed evidence => .fact "Einschlägige Verordnung nach Absatz 6 ist eingehalten" evidence [procedureSource]
  | .unresolved => .fact "Anwendbarkeit einer Verordnung nach Absatz 6 ist geklärt" .unknown [procedureSource]]

structure Incoming where
  scope : RequestScope
  received : Observation
  protocol : Protocol
  deriving Repr

def Incoming.responsible (r : Incoming) : Guard := .all [
  r.scope.operative incomingSource,
  r.scope.role.inScope r.scope.role.inboundRoleSource,
  r.protocol.centralPlatform.central incomingSource,
  r.received.seen r.scope.assessment.asOf "Konkretes Ersuchen ist über die Plattform eingegangen" [incomingSource]]

def Incoming.procedure (r : Incoming) : Guard := .all [r.responsible, r.protocol.complies]

structure Outgoing where
  scope : RequestScope
  requestingCourt : CommercialRegister.Assessment
  requested : Observation
  sent : Observation
  protocol : Protocol
  deriving Repr

def Outgoing.conduct (o : Outgoing) : Guard := .all [
  o.scope.operative outgoingSource,
  o.requestingCourt.officialElectronicRegister,
  o.requested.seen o.scope.assessment.asOf "Konkrete Anfrage eines Registergerichts" [outgoingSource],
  o.protocol.centralPlatform.central outgoingSource]

def Outgoing.procedure (r : Outgoing) : Guard := .all [r.conduct, r.protocol.complies]

structure ForeignReply where
  requestId : String
  personId : String
  sendingAuthority : String
  destinationCourt : String
  received : Observation
  originVerified : Evidence := .unknown
  deriving Repr

def Outgoing.forward (r : Outgoing) (answer : ForeignReply) : Guard := .all [
  r.conduct,
  .check "Antwort betrifft dasselbe Ersuchen und dieselbe Person"
    (answer.requestId == r.scope.id && answer.personId == r.scope.personId),
  .check "Antwort stammt vom ersuchten Staat und führt zum anfragenden Registergericht"
    (answer.sendingAuthority == r.scope.foreignAuthorityId &&
      answer.destinationCourt == r.requestingCourt.collection.keeper),
  .fact "Herkunft der erhaltenen Antwort ist verifiziert" answer.originVerified [forwardSource],
  answer.received.seen r.scope.assessment.asOf "Konkrete Antwort ist eingegangen" [forwardSource],
  r.sent.seen r.scope.assessment.asOf "Genau dieses Ersuchen wurde übermittelt" [forwardSource],
  match r.requested.when?, r.sent.when?, answer.received.when? with
  | some onset, some sent, some received =>
    .check "Gerichtsanfrage, Übermittlung des Ersuchens und Rückmeldung liegen in dieser Reihenfolge vor"
      (onset.noLaterThan sent && sent.noLaterThan received)
  | _, _, _ => .fact "Zeitfolge von Anfrage, Übermittlung und Antwort" .unknown [forwardSource]]

inductive RegisterOrigin where
  | federalCentral | centralTrade | other
  deriving BEq, Repr

def RegisterOrigin.accessSource : RegisterOrigin → String
  | .federalCentral => federalRegisterSource
  | .centralTrade => tradeRegisterSource
  | .other => registerInfoSource

structure RegisterQuery where
  inbound : Incoming
  origin : RegisterOrigin
  neededForAnswer : Evidence := .unknown
  subjectSpecificPrerequisitesMet : Evidence := .unknown
  deriving Repr

def RegisterQuery.access (q : RegisterQuery) : Guard :=
  let source := q.origin.accessSource
  .all [
    q.inbound.responsible,
    .check "Register ist in Absatz 2 genannt" (q.origin != .other),
    .fact "Die Auskunft ist zur Beantwortung dieses konkreten Ersuchens erforderlich" q.neededForAnswer [source],
    .fact "Zugeordnete Voraussetzungen des § 57a Abs. 4 BZRG oder § 150c Abs. 3 GewO liegen vor"
      q.subjectSpecificPrerequisitesMet [source]]

inductive Impediment where
  | officialOccupationalBan (enforceable : Evidence) (businessOverlap : Evidence)
  | qualifyingConviction (intentionalCoveredOffence : Evidence) (sentenceAtLeastOneYear : Evidence)
      (exclusionStillRunning : Evidence)
  | generalLegalIncapacity | specialSectorFitAndProperRule | other
  deriving Repr

def Impediment.disqualifies (grounds : Impediment) (source : String) : Guard :=
  match grounds with
  | .officialOccupationalBan effective overlaps => .all [
    .fact "Vollziehbares Berufs- oder Gewerbeverbot oder entsprechendes EU- oder EWR-Verbot" effective [source],
    .fact "Unternehmensgegenstand stimmt zumindest teilweise mit dem Verbot überein" overlaps [source]]
  | .qualifyingConviction covered sentence running => .all [
    .fact "Rechtskräftige Verurteilung wegen einer erfassten vorsätzlichen oder vergleichbaren Auslandstat"
      covered [source],
    .fact "Freiheitsstrafe beträgt mindestens ein Jahr" sentence [source],
    .fact "Fünfjahresausschluss ist unter Berücksichtigung der behördlichen Verwahrung noch nicht abgelaufen"
      running [source]]
  | .generalLegalIncapacity | .specialSectorFitAndProperRule | .other => .bottom

structure RegistryReport where
  origin : RegisterOrigin
  requestId : String
  personId : String
  received : Observation
  reportComplete : Evidence := .unknown
  relevantInformation : Evidence := .unknown
  impediments : List Impediment := []
  deriving Repr

def RegistryReport.safeForAssessment
    (r : RegistryReport) (expected : RegisterOrigin) (request : Incoming) (source : String) : Guard := .all [
  .check "Auskunft ist dem vorgesehenen Register zugeordnet" (r.origin == expected),
  .check "Auskunft betrifft dieselbe Person und dasselbe Ersuchen"
    (r.requestId == request.scope.id && r.personId == request.scope.personId),
  r.received.seen request.scope.assessment.asOf "Konkrete Registerauskunft ist eingegangen" [source],
  .fact "Erforderliche Beurteilungsgrundlagen aus der Auskunft sind vollständig" r.reportComplete [source]]

structure ResponseAssessment where
  incoming : Incoming
  federal : RegistryReport
  trade : RegistryReport
  federalNotNeeded : Evidence := .no
  tradeNotNeeded : Evidence := .no
  deriving Repr

private def ResponseAssessment.reports (a : ResponseAssessment) : List (RegistryReport × RegisterOrigin × Evidence) :=
  [(a.federal,.federalCentral,a.federalNotNeeded),(a.trade,.centralTrade,a.tradeNotNeeded)]

def ResponseAssessment.assessable (a : ResponseAssessment) (source : String) : Guard :=
  let check (report : RegistryReport) (expected : RegisterOrigin) (notNeeded : Evidence) :=
    let unnecessary := Guard.fact "Eine zusätzliche Auskunft aus diesem Register ist im konkreten Fall entbehrlich"
      notNeeded [source]
    let verified := report.safeForAssessment expected a.incoming source
    (Guard.any [unnecessary,Guard.all [.deny unnecessary,verified]], Guard.all [.deny unnecessary,verified])
  let registers := a.reports.map (fun (report, expected, notNeeded) => check report expected notNeeded)
  .all [a.incoming.responsible, .all (registers.map Prod.fst), .any (registers.map Prod.snd)]

private def ResponseAssessment.consideredReports (a : ResponseAssessment) : List RegistryReport :=
  a.reports.filterMap (fun (report, _, notNeeded) => if notNeeded == .no then some report else none)

def ResponseAssessment.disqualificationStatus (a : ResponseAssessment) : Guard :=
  let source := a.incoming.scope.role.responseSource
  .any (a.consideredReports.flatMap (fun report => report.impediments.map (fun finding => finding.disqualifies source)))

def ResponseAssessment.registerInformationStatus (a : ResponseAssessment) : Guard :=
  .any (a.consideredReports.map (fun report =>
    .fact (if report.origin == .federalCentral then
      "Einschlägige Informationen sind im Bundeszentralregister enthalten"
    else "Einschlägige Informationen sind im Gewerbezentralregister enthalten")
      report.relevantInformation [registerInfoSource]))

private def definite (status : Guard) : Option Bool :=
  if status.established then some true else if status.established false then some false else none

structure LimitedResponse where
  disqualifiedForRole : Bool
  relevantRegisterInformation : Bool
  deriving DecidableEq, Repr

def ResponseAssessment.response (a : ResponseAssessment) : Option LimitedResponse := do
  if !((Guard.all [a.assessable restrictedResponseSource,a.incoming.procedure]).established) then none
  else
    let disqualified ← definite a.disqualificationStatus
    let recorded ← definite a.registerInformationStatus
    if disqualified && !recorded then none else some ⟨disqualified,recorded⟩

def ResponseAssessment.canStateDisqualification (a : ResponseAssessment) : Guard :=
  .all [a.assessable disqualificationSource,
    .any [a.disqualificationStatus,.deny a.disqualificationStatus]]

def ResponseAssessment.canStateRegisterInformation (a : ResponseAssessment) : Guard :=
  let information := a.registerInformationStatus
  .all [a.assessable registerInfoSource, .any [information,.deny information]]

inductive ReplyContent where
  | limited (answer : LimitedResponse) | substantiveDetails | unresolved
  deriving Repr

def ResponseAssessment.releaseAllowed (a : ResponseAssessment) (planned : ReplyContent) : Guard :=
  match planned with
  | .substantiveDetails => .bottom
  | .unresolved => .fact "Geplante Antwort verwendet nur die gesetzlich zulässigen Angaben" .unknown [noDetailsSource]
  | .limited proposal => .all [
    a.incoming.procedure, a.assessable restrictedResponseSource,
    a.canStateDisqualification, a.canStateRegisterInformation,
    match a.response with
    | some correct => .check "Antwort gibt ausschließlich die beiden ermittelten Befunde wieder" (proposal == correct)
    | none => .fact "Beide Angaben sind für dieselbe Person abschließend bestimmt" .unknown [restrictedResponseSource]]

inductive PersonalDataOrigin where
  | requestingState | requestingCourt | federalCentral | centralTrade | other
  deriving BEq, Repr

inductive HandlingPurpose where
  | answering | conducting | other | unresolved
  deriving Repr

inductive ExchangeFile where
  | inbound (request : Incoming) | outbound (request : Outgoing)
  deriving Repr

def ExchangeFile.scope : ExchangeFile → RequestScope
  | .inbound r => r.scope
  | .outbound r => r.scope

structure PersonalRecord where
  exchange : ExchangeFile
  personId : String
  requestId : String
  origin : PersonalDataOrigin
  acquired : Observation
  receivedUnderSection : Evidence := .unknown
  neededForAnswering : Evidence := .unknown
  neededForConducting : Evidence := .unknown
  deriving Repr

def PersonalRecord.withinSection (d : PersonalRecord) (source : String) : Guard :=
  let request := d.exchange.scope
  .all [
    (match d.exchange with
     | .inbound r => r.responsible
     | .outbound r => r.conduct),
    .check "Datensatz betrifft dieselbe Person und dasselbe Ersuchen"
      (d.personId == request.personId && d.requestId == request.id),
    .check "Daten stammen aus einer Quelle nach Absatz 5 Satz 1" (d.origin != .other),
    .fact "Daten wurden vom ersuchenden Staat, Registergericht oder nach Absatz 2 für den Vorgang übermittelt"
      d.receivedUnderSection [source],
    d.acquired.seen request.assessment.asOf "Konkrete personenbezogene Daten sind eingegangen" [source]]

def PersonalRecord.processing (d : PersonalRecord) (purpose : HandlingPurpose) : Guard := .all [
  d.withinSection processingSource,
  match purpose with
  | .answering => .fact "Daten sind für die Beantwortung des Ersuchens bestimmt und erforderlich"
      d.neededForAnswering [processingSource]
  | .conducting => .fact "Daten sind für die Durchführung des Ersuchens bestimmt und erforderlich"
      d.neededForConducting [processingSource]
  | .other => .bottom
  | .unresolved => .fact "Verarbeitungszweck der konkreten personenbezogenen Daten" .unknown [processingSource]]

def PersonalRecord.erasePromptly (d : PersonalRecord) : Guard := .all [
  d.withinSection deletionSource,
  .deny (.fact "Daten werden weiterhin zur Beantwortung benötigt" d.neededForAnswering [deletionSource]),
  .deny (.fact "Daten werden weiterhin zur Durchführung benötigt" d.neededForConducting [deletionSource])]

structure Erasure where
  data : PersonalRecord
  noLongerNeededSince : Observation
  erased : Observation
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def Erasure.fulfilled (e : Erasure) : Guard :=
  let asOf := e.data.exchange.scope.assessment.asOf
  .all [
    e.data.erasePromptly,
    e.noLongerNeededSince.seen asOf "Sämtlicher Zweckbedarf ist für diesen Datensatz entfallen" [deletionSource],
    e.erased.seen asOf "Personenbezogener Datensatz ist gelöscht" [deletionSource],
    match e.noLongerNeededSince.when?, e.erased.when? with
    | some since, some erased =>
      .check "Löschung betrifft denselben Datensatz und folgt dem Ende seiner Erforderlichkeit" (since.noLaterThan erased)
    | _, _ => .fact "Zeitliche Zuordnung zwischen Zweckfortfall und Löschung" .unknown [deletionSource],
    .fact "Die erforderliche Löschung erfolgte unverzüglich" e.withoutCulpableDelay [deletionSource]]

inductive OrdinanceTopic where
  | responseSpecifications | technicalTransmission | handlingPersonalData | disqualificationReview
  | conductingSpecifications | otherNecessaryRequestRule | outside
  deriving Repr

def OrdinanceTopic.item : OrdinanceTopic → Option String
  | .responseSpecifications => some "1"
  | .technicalTransmission => some "2"
  | .handlingPersonalData => some "3"
  | .disqualificationReview => some "4"
  | .conductingSpecifications => some "5"
  | .otherNecessaryRequestRule | .outside => none

def OrdinanceTopic.sources (topic : OrdinanceTopic) : List String :=
  ordinanceSource :: (topic.item.toList.map (fun item => "hgb.9c.6.1." ++ item ++ ".ordinance"))

structure ExchangeOrdinance where
  subject : CompanyRegisterAuthority.OrdinanceSubject
  topic : OrdinanceTopic
  necessaryForRequests : Evidence := .unknown
  respectsResponseRestriction : Evidence := .unknown
  deriving Repr

def ExchangeOrdinance.authorised (o : ExchangeOrdinance) : Guard := .all [
  o.subject.ordinance.federalForm ordinanceSource,
  .check "Verordnung betrifft den Erlasszeitraum der Ermächtigung ab 1. August 2022"
    (Moment.noLaterThan ⟨date("2022-08-01"),0⟩ o.subject.ordinance.assessment.asOf),
  o.subject.financeCondition, o.subject.companyInterest,
  match o.topic with
  | .outside => .bottom
  | _ => .fact "Bestimmung ist für die Beantwortung oder die Durchführung von Ersuchen erforderlich"
      o.necessaryForRequests o.topic.sources,
  .fact "Regelung wahrt die gesetzliche Beschränkung der Antwort und den Ausschluss weitergehender Angaben"
    o.respectsResponseRestriction o.topic.sources]

end GermanLegalLean.HGB.DirectorDisqualificationExchange
