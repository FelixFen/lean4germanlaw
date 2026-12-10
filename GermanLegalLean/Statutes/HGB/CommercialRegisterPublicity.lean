import GermanLegalLean.Statutes.HGB.InsolvencyRegister
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication

namespace GermanLegalLean.HGB.CommercialRegisterPublicity

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open CommercialRegisterPublication (Publication)

abbrev omissionSource := "hgb.15.1.1.omitted-fact-cannot-be-asserted"
abbrev knowledgeSource := "hgb.15.1.1.actual-knowledge-of-unpublished-fact"
abbrev abuseSource := "hgb.15.1.1.abuse-limits-representative-reliance"
abbrev publishedSource := "hgb.15.2.1.correct-entry-and-publication-bind-third-party"
abbrev graceSource := "hgb.15.2.2.proven-ignorance-during-fifteen-day-period"
abbrev errorSource := "hgb.15.3.1.reliance-on-published-incorrect-entry"
abbrev knewErrorSource := "hgb.15.3.1.positive-knowledge-of-inaccuracy"
abbrev foreignOwnerSource := "hgb.15.4.1.court-of-domestic-branch-of-foreign-enterprise"
abbrev foreignBranchInformationSource := "hgb.15.5.1.exclude-information-about-foreign-branches"

inductive ContextKind where
  | legalActInBusiness | otherBusinessMatter | exclusivelyAdministrative | outsideBusiness | unresolved
  deriving Repr

inductive RegisterContext where
  | ordinary (competentCourt : String)
  | domesticBranchOfForeignEnterprise (branchId branchCourt : String) (branchInRegister foreignLocation : Evidence)
  | foreignBranchInformationOnCompanySheet (companyCourt : String) (capitalCompany foreignBranch certifiedSheetRelation : Evidence)
  | unresolved
  deriving Repr

structure PublicityCase where
  assessment : Assessment
  partyInWhoseAffairs : String
  thirdParty : String
  factId : String
  transactionTime : Moment
  context : ContextKind
  registry : RegisterContext
  factIsRegistrableAsDuty : Evidence := .unknown
  relatesToAffectedParty : Evidence := .unknown
  actorIsThirdParty : Evidence := .unknown
  insolvencyFact : Option InsolvencyRegister.Event := none
  deriving Repr

def PublicityCase.timeInScope (c : PublicityCase) (source : String) : Guard := .all [
  c.assessment.scope source,
  .check "Geschäftsvorgang liegt im Geltungszeitraum der geprüften Publizitätsregel"
    (CommercialRegisterPublication.dirugStart.noLaterThan c.transactionTime &&
      c.transactionTime.noLaterThan c.assessment.asOf)]

def PublicityCase.excludedBranchSheet (c : PublicityCase) : Guard := .all [
  c.timeInScope foreignBranchInformationSource,
  match c.registry with
  | .foreignBranchInformationOnCompanySheet companyCourt capitalCompany foreignBranch sameSheet => .all [
    .check "Das Gericht des Registerblatts der Kapitalgesellschaft ist bezeichnet" (!companyCourt.isEmpty),
    .fact "Das Registerblatt gehört einer Kapitalgesellschaft" capitalCompany [foreignBranchInformationSource],
    .fact "Die Angabe betrifft ihre Zweigniederlassung im Ausland" foreignBranch [foreignBranchInformationSource],
    .fact "Die Angabe ist in genau diesem Blatt der Kapitalgesellschaft eingetragen" sameSheet [foreignBranchInformationSource]]
  | .unresolved => .fact "Art der im Registerblatt eingetragenen Angabe" .unknown [foreignBranchInformationSource]
  | _ => .bottom]

def PublicityCase.domesticBranchCourtControls (c : PublicityCase) : Guard := .all [
  c.timeInScope foreignOwnerSource,
  (match c.context with
   | .legalActInBusiness | .otherBusinessMatter => .top
   | .unresolved => .fact "Geschäftsverkehr mit der inländischen Zweigniederlassung" .unknown [foreignOwnerSource]
   | _ => .bottom),
  match c.registry with
  | .domesticBranchOfForeignEnterprise branchId branchCourt registered abroad => .all [
    .check "Die betroffene inländische Zweigniederlassung und ihr Registergericht sind bestimmt"
      (!branchId.isEmpty && !branchCourt.isEmpty),
    .fact "Die Zweigniederlassung war im Handelsregister eingetragen" registered [foreignOwnerSource],
    .fact "Sitz oder Hauptniederlassung des Unternehmens liegen im Ausland" abroad [foreignOwnerSource]]
  | .unresolved => .fact "Die Angaben zur Zweigniederlassung sind ungeklärt" .unknown [foreignOwnerSource]
  | _ => .bottom]

def PublicityCase.venue (c : PublicityCase) (court source : String) : Guard :=
  match c.registry with
  | .ordinary competent | .foreignBranchInformationOnCompanySheet competent _ _ _ =>
    .check "Eintragung stammt vom zuständigen Registergericht" (!competent.isEmpty && court == competent)
  | .domesticBranchOfForeignEnterprise _ branchCourt _ _ =>
    .all [c.domesticBranchCourtControls, .check "Eintragung stammt vom Gericht dieser Zweigniederlassung" (court == branchCourt)]
  | .unresolved => .fact "Zuständiges Registergericht im konkreten Geschäftsverkehr" .unknown [source]

def PublicityCase.inScope (c : PublicityCase) (source : String) : Guard := .all [
  c.timeInScope source,
  .deny c.excludedBranchSheet,
  .deny ((c.insolvencyFact.map InsolvencyRegister.Event.covered).getD .bottom),
  .check "Registertatsache und Beteiligte des Geschäftsverkehrs sind bestimmt"
    (!c.factId.isEmpty && !c.partyInWhoseAffairs.isEmpty && !c.thirdParty.isEmpty &&
      c.partyInWhoseAffairs != c.thirdParty),
  .fact "Das Gesetz verlangt die Eintragung dieser Tatsache" c.factIsRegistrableAsDuty [source],
  .fact "Die Tatsache ist in den Angelegenheiten dieser Person einzutragen" c.relatesToAffectedParty [source],
  .fact "Der Betroffene steht der Registerangelegenheit als Dritter gegenüber" c.actorIsThirdParty [source],
  match c.context with
  | .legalActInBusiness | .otherBusinessMatter => .top
  | .unresolved => .fact "Angelegenheit des Geschäftsverkehrs" .unknown [source]
  | _ => .bottom]

inductive PublicationStatus where
  | established (proof : Publication)
  | absent | unknown | disputed
  deriving Repr

structure RegisterEvidence where
  facts : PublicityCase
  entryId : String
  subjectId : String
  court : String
  entered : Observation
  published : PublicationStatus
  sameEntryPublished : Evidence := .unknown
  entryTrue : Evidence := .unknown
  deriving Repr

def RegisterEvidence.entryExists (e : RegisterEvidence) (source : String) : Guard := .all [
  .check "Der Registereintrag betrifft dieselbe einzutragende Tatsache"
    (!e.entryId.isEmpty && e.subjectId == e.facts.factId),
  e.facts.venue e.court source,
  e.entered.seen e.facts.transactionTime "Eintragung bestand zur maßgeblichen Zeit" [source]]

def RegisterEvidence.publicationMoment (e : RegisterEvidence) : Option Moment :=
  match e.published with
  | .established proof => proof.legallyEstablishedAt
  | _ => none

def RegisterEvidence.publishedInTime (e : RegisterEvidence) (source : String) : Guard := .all [
  e.entryExists source,
  match e.published with
  | .established proof => .all [
    .check "Die Bekanntmachung ist dem zuständigen Gericht und derselben Eintragung zugeordnet"
      (proof.channel.register.collection.keeper == e.court && proof.item.identifier == e.entryId),
    (match proof.item with | .entry _ => .top | _ => .bottom),
    .fact "Die Abrufbarkeit betrifft genau die bezeichnete Eintragung" e.sameEntryPublished [source],
    match e.entered.when?, proof.item.origin, e.publicationMoment with
    | some entered, some origin, some published =>
      .check "Eintragungszeitpunkt stimmt überein und Bekanntmachung liegt bis zum Geschäftszeitpunkt vor"
        (entered.noLaterThan origin && origin.noLaterThan entered &&
          entered.noLaterThan published && published.noLaterThan e.facts.transactionTime)
    | _, _, _ => .fact "Bekanntmachungszeitpunkt des Registereintrags gemäß § 10 HGB" .unknown [source]]
  | .absent => .fact "Eintragung war bekannt gemacht" .no [source]
  | .unknown => .fact "Bekanntmachung der konkreten Eintragung" .unknown [source]
  | .disputed => .fact "Bekanntmachung der konkreten Eintragung ist streitig" .disputed [source]]

def RegisterEvidence.correctlyDisclosed (e : RegisterEvidence) (source : String) : Guard := .all [
  e.publishedInTime source, .fact "Der eingetragene Inhalt entspricht der wahren Tatsache" e.entryTrue [source]]

structure NegativePublicity where
  register : RegisterEvidence
  knowsTrueFact : Evidence := .unknown
  deriving Repr

def NegativePublicity.knowledgeException (s : NegativePublicity) : Guard := .all [
  s.register.facts.inScope knowledgeSource,
  .deny (s.register.correctlyDisclosed knowledgeSource),
  .fact "Der Dritte hatte im maßgeblichen Zeitpunkt positive Kenntnis der wahren Tatsache" s.knowsTrueFact [knowledgeSource]]

def NegativePublicity.notOpposable (s : NegativePublicity) : Guard := .all [
  s.register.facts.inScope omissionSource,
  .deny (s.register.correctlyDisclosed omissionSource),
  .deny (.fact "Der Dritte hatte zur maßgeblichen Zeit positive Kenntnis" s.knowsTrueFact [knowledgeSource])]

structure RepresentativeReliance where
  publicity : NegativePublicity
  factConcernsRepresentativeAuthority : Evidence := .unknown
  collusion : Evidence := .unknown
  knowsAbuse : Evidence := .unknown
  abuseObjectivelyEvident : Evidence := .unknown
  deriving Repr

def RepresentativeReliance.abuseBarsReliance (r : RepresentativeReliance) : Guard := .all [
  r.publicity.notOpposable,
  .fact "Der Rechtsschein betrifft die Vertretungsmacht für dieses Geschäft"
    r.factConcernsRepresentativeAuthority [abuseSource],
  .any [
    .fact "Vertreter und Geschäftsgegner wirken bewusst zum Nachteil des Vertretenen zusammen" r.collusion [abuseSource],
    .fact "Geschäftsgegner kennt den Missbrauch der Vertretungsmacht" r.knowsAbuse [abuseSource],
    .fact "Der Missbrauch ist objektiv evident und legt eine Rückfrage beim Vertretenen nahe"
      r.abuseObjectivelyEvident [abuseSource]]]

def RepresentativeReliance.protected (r : RepresentativeReliance) : Guard := .all [
  r.publicity.notOpposable,
  .fact "Der Rechtsschein betrifft die Vertretungsmacht für dieses Geschäft"
    r.factConcernsRepresentativeAuthority [abuseSource],
  .deny r.abuseBarsReliance]

structure CorrectPublicity where
  register : RegisterEvidence
  provedNoKnowledge : Evidence := .unknown
  provedCouldNotBeExpectedToKnow : Evidence := .unknown
  deriving Repr

def CorrectPublicity.graceApplies (s : CorrectPublicity) : Guard := .all [
  s.register.facts.inScope graceSource,
  s.register.correctlyDisclosed graceSource,
  (match s.register.facts.context with
   | .legalActInBusiness => .top
   | .unresolved => .fact "Rechtshandlung des Dritten ist belegt" .unknown [graceSource]
   | _ => .bottom),
  (match s.register.published, s.register.publicationMoment with
   | .established proof, some published =>
     -- § 10 Abs. 4 knüpft an den Ablauf des Eintragungstags an. Der als
     -- Mitternacht dargestellte Folgetag ist der erste volle Schutztag.
     let basis := if proof.presumedAtEnd.established then BGB.Deadlines.StartBasis.dayStart else .event
     match BGB.Deadlines.periodEnd published.day basis (.days 15) with
     | .ok periodEnd => .check "Die Rechtshandlung liegt innerhalb der fünfzehn Tage nach der Bekanntmachung"
         ((compare s.register.facts.transactionTime.day periodEnd.lastDay).isLE)
     | .error _ => .fact "Ende des Fünfzehntageszeitraums" .unknown [graceSource]
   | _, _ => .fact "Zeitpunkt der Bekanntmachung für die Schutzfrist" .unknown [graceSource]),
  .fact "Der Dritte beweist fehlende Kenntnis" s.provedNoKnowledge [graceSource],
  .fact "Der Dritte beweist zugleich fehlendes Kennenmüssen" s.provedCouldNotBeExpectedToKnow [graceSource]]

def CorrectPublicity.opposable (s : CorrectPublicity) : Guard := .all [
  s.register.facts.inScope publishedSource, s.register.correctlyDisclosed publishedSource, .deny s.graceApplies]

inductive AttributionView where
  | statutory | qualified (registerParticipation : Evidence) | unresolved
  deriving Repr

structure IncorrectPublicity where
  register : RegisterEvidence
  knewError : Evidence := .unknown
  attribution : AttributionView
  deriving Repr

def IncorrectPublicity.inaccuracyDisclosed (s : IncorrectPublicity) : Guard := .all [
  s.register.facts.inScope errorSource,
  s.register.publishedInTime errorSource,
  .deny (.fact "Der eingetragene Inhalt ist materiell zutreffend" s.register.entryTrue [errorSource])]

def IncorrectPublicity.knowledgeException (s : IncorrectPublicity) : Guard := .all [
  s.inaccuracyDisclosed,
  .fact "Der Dritte kannte im maßgeblichen Zeitpunkt die Unrichtigkeit positiv" s.knewError [knewErrorSource]]

def IncorrectPublicity.mayInvoke (s : IncorrectPublicity) : Guard := .all [
  s.inaccuracyDisclosed,
  .deny (.fact "Der Dritte kannte die Unrichtigkeit" s.knewError [knewErrorSource]),
  match s.attribution with
  | .statutory => .top
  | .qualified participated => .fact "Die Fehleintragung ist nach dem modifizierten Veranlasserprinzip zurechenbar"
      participated [errorSource]
  | .unresolved => .fact "Für die Zurechnung der Fehleintragung maßgebliche Rechtsauffassung" .unknown [errorSource]]

end GermanLegalLean.HGB.CommercialRegisterPublicity
