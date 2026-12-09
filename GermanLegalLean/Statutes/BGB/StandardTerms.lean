import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.StandardTerms

abbrev definitionSource := "bgb.305.1.1.standard-term"
abbrev presentationSource := "bgb.305.1.2.presentation-irrelevant"
abbrev negotiationSource := "bgb.305.1.3.individually-negotiated"
abbrev expressSource := "bgb.305.2.1.express-notice"
abbrev postedSource := "bgb.305.2.1.posted-notice"
abbrev accessSource := "bgb.305.2.2.reasonable-access"
abbrev disabilitySource := "bgb.305.2.2.recognizable-disability"
abbrev assentSource := "bgb.305.2.1.assent"
abbrev advanceSource := "bgb.305.3.1.advance-agreement"
abbrev specialAssentSource := "bgb.305a.1.special-assent"
abbrev railSource := "bgb.305a.1.rail-tariffs-and-implementation"
abbrev transitSource := "bgb.305a.1.approved-local-transit"
abbrev publicationSource := "bgb.305a.2.publication-and-availability"
abbrev mailSource := "bgb.305a.2.a.letterbox"
abbrev remoteSource := "bgb.305a.2.b.remote-service"
abbrev fundSource := "bgb.305a.3.approved-fund-terms"
abbrev prioritySource := "bgb.305b.1.individual-priority"
abbrev surpriseSource := "bgb.305c.1.1.surprise"
abbrev ambiguitySource := "bgb.305c.2.1.ambiguity"
abbrev retainSource := "bgb.306.1.1.remainder-valid"
abbrev statuteSource := "bgb.306.2.1.statutory-replacement"
abbrev hardshipSource := "bgb.306.3.1.unreasonable-hardship"
abbrev evasionSource := "bgb.306a.1.circumvention"

structure Record (α : Type) where
  selected : Option α := none
  closed : Evidence := .unknown
  deriving Repr

def Record.guard (record : Record α) (label : String) (sources : List String) (test : α → Guard) : Guard :=
  let other := Guard.fact (label ++ " in weiterer einschlägiger Feststellung")
    (absentEvidence record.closed) sources
  match record.selected with
  | none => other
  | some observed => .any [test observed, other]

inductive Layer where
  | incorporation | priority | surprise | interpretation | contentReview | consequences
  deriving BEq, Repr

def Layer.label : Layer → String
  | .incorporation => "Einbeziehung"
  | .priority => "Vorrang der Individualabrede"
  | .surprise => "Schutz vor überraschenden Bestimmungen"
  | .interpretation => "Auslegung bei verbleibenden Zweifeln"
  | .contentReview => "Inhaltskontrolle"
  | .consequences => "Rechtsfolgen des Klauselausfalls"

def Layer.id : Layer → String
  | .incorporation => "incorporation" | .priority => "priority" | .surprise => "surprise"
  | .interpretation => "interpretation" | .contentReview => "content-review"
  | .consequences => "consequences"

def layers : List Layer := [.incorporation, .priority, .surprise, .interpretation,
  .contentReview, .consequences]

structure Contract where
  id : String
  termsUser : String
  counterpart : String
  conclusionAt : Tick
  establishedApartFromTerms : Evidence := .unknown
  deriving Repr

structure Scope where
  normApplicable : Evidence := .unknown
  sectionApplicable : Evidence := .unknown
  regularInclusionApplicable : Evidence := .unknown
  specialInclusionApplicable : Evidence := .unknown
  singleUseConsumerProtection : Evidence := .unknown
  deriving Repr

inductive Placement where
  | inDocument | separate | unknown
  deriving Repr

def Placement.label : Placement → String
  | .inDocument => "im Vertragsdokument"
  | .separate => "äußerlich gesondert"
  | .unknown => "äußere Platzierung offen"

structure Presentation where
  placement : Placement := .unknown
  length : String := "Umfang offen"
  font : String := "Schriftart offen"
  form : String := "Vertragsform offen"
  deriving Repr

inductive Portion where
  | entireClause | part (id : String) (separable : Evidence)
  deriving Repr

structure Clause where
  id : String
  version : String
  portion : Portion := .entireClause
  presentation : Presentation := {}
  contractualTerm : Evidence := .unknown
  preparedInAdvance : Evidence := .unknown
  intendedForMultipleContracts : Evidence := .unknown
  suppliedByUserAtConclusion : Evidence := .unknown
  negotiatedInDetail : Evidence := .unknown
  deriving Repr

def Clause.subject (term : Clause) : String :=
  match term.portion with
  | .entireClause => term.id
  | .part id _ => s!"Teil {id} der Klausel {term.id}"

def Clause.portionGuard (term : Clause) : Guard :=
  match term.portion with
  | .entireClause => .top
  | .part id separable => .all [
    .check "Ausgefallener Klauselteil eigenständig bezeichnet" (!id.isEmpty && id != term.id),
    .fact "Betroffener Teil ist rechtlich und inhaltlich eigenständig abtrennbar"
      separable [retainSource, statuteSource]]

def Clause.formFeatures (term : Clause) : String :=
  s!"{term.presentation.placement.label}, {term.presentation.length}, {term.presentation.font}, {term.presentation.form}"

structure EntryEvidence where
  assessedAt : Option Tick := none
  exactVersion : Evidence := .unknown
  expressNotice : Evidence := .unknown
  noticeDisproportionatelyDifficultByTransactionKind : Evidence := .unknown
  noticeDisplayedAtConclusionPlace : Evidence := .unknown
  displayClearlyVisible : Evidence := .unknown
  opportunityToRead : Evidence := .unknown
  reasonableAccess : Evidence := .unknown
  disabilityRecognizable : Evidence := .unknown
  disabilityAccommodated : Evidence := .unknown
  counterpartAgreed : Evidence := .unknown
  deriving Repr

def EntryEvidence.forTime (entry : EntryEvidence) (time : Tick) : Guard := .all [
  .fact "Feststellungen beziehen sich auf die bezeichnete AGB-Fassung" entry.exactVersion,
  match entry.assessedAt with
  | none => .fact "Einbeziehungsvoraussetzungen beim konkreten Vertragsschluss zeitlich zugeordnet" .unknown
  | some assessed => .check s!"Einbeziehungsbedingungen für den Vertragsschluss bei t={time} beurteilt"
      (assessed == time)]

def EntryEvidence.posted (entry : EntryEvidence) : Guard := .all [
  .fact "Ausdrücklicher Hinweis wegen der Art des Vertragsschlusses nur unter unverhältnismäßigen Schwierigkeiten möglich"
    entry.noticeDisproportionatelyDifficultByTransactionKind [postedSource],
  .fact "Aushang am Ort des Vertragsschlusses" entry.noticeDisplayedAtConclusionPlace [postedSource],
  .fact "Aushang deutlich sichtbar" entry.displayClearlyVisible [postedSource]]

def EntryEvidence.access (entry : EntryEvidence) : Guard := .all [
  .fact "Möglichkeit bereitgestellt, den Inhalt der konkret bezeichneten Bedingungen zur Kenntnis zu nehmen"
    entry.opportunityToRead [accessSource],
  .fact "Zumutbarkeit der Kenntnisnahmemöglichkeit" entry.reasonableAccess [accessSource],
  .any [.deny (.fact "Körperliche Behinderung war für den Verwender erkennbar"
      entry.disabilityRecognizable [disabilitySource]),
    .fact "Erkennbare körperliche Behinderung in der Kenntnisnahmemöglichkeit angemessen berücksichtigt"
      entry.disabilityAccommodated [disabilitySource]]]

def EntryEvidence.express (entry : EntryEvidence) : Guard :=
  .fact "Ausdrücklicher Hinweis des Verwenders auf die Bedingungen" entry.expressNotice [expressSource]

def EntryEvidence.assent (entry : EntryEvidence) : Guard :=
  .fact "Die andere Vertragspartei ist mit der Geltung der Bedingungen einverstanden"
    entry.counterpartAgreed [assentSource]

def EntryEvidence.required (entry : EntryEvidence) (time : Tick) : Guard := .all [
  entry.forTime time, .any [entry.express, entry.posted], entry.access, entry.assent]

structure AdvanceAgreement where
  atTime : Tick
  entry : EntryEvidence
  transactionKindSpecified : Evidence := .unknown
  termsSpecified : Evidence := .unknown
  subsequentTransactionCovered : Evidence := .unknown
  remainsEffective : Evidence := .unknown
  deriving Repr

def AdvanceAgreement.applies (agreement : AdvanceAgreement) (contractAt : Tick) : Guard := .all [
  .check s!"Vorausvereinbarung bei t={agreement.atTime} vor Vertragsabschluss t={contractAt}"
    (agreement.atTime < contractAt),
  .fact "Bestimmte Art von Rechtsgeschäften im Voraus vereinbart"
    agreement.transactionKindSpecified [advanceSource],
  .fact "Geltung bestimmter AGB im Voraus vereinbart" agreement.termsSpecified [advanceSource],
  agreement.entry.required agreement.atTime,
  .fact "Konkretes Rechtsgeschäft und AGB-Fassung fallen unter die fortgeltende Vorausvereinbarung"
    agreement.subsequentTransactionCovered [advanceSource],
  .fact "Vorausvereinbarung bei Vertragsschluss wirksam und anwendbar" agreement.remainsEffective [advanceSource]]

inductive RailTerm where
  | tariff | implementingProvision | other | unknown | disputed
  deriving Repr

def RailTerm.qualification : RailTerm → Evidence
  | .tariff | .implementingProvision => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

def RailTerm.label : RailTerm → String
  | .tariff => "Eisenbahntarif" | .implementingProvision => "Ausführungsbestimmungen der Eisenbahn"
  | .other => "Andere Eisenbahnbestimmung" | .unknown | .disputed => "Art der Eisenbahnbestimmung offen"

structure Railway where
  termType : RailTerm
  authorizedByTrafficAuthority : Evidence := .unknown
  basedOnInternationalConvention : Evidence := .unknown
  contractOfCarriage : Evidence := .unknown
  deriving Repr

def Railway.guard (rail : Railway) : Guard := .all [
  .fact rail.termType.label rail.termType.qualification [railSource],
  .fact "AGB-Regelung betrifft den Beförderungsvertrag" rail.contractOfCarriage [railSource],
  .any [.fact "Tarif oder Ausführungsbestimmung mit Genehmigung der zuständigen Verkehrsbehörde erlassen"
        rail.authorizedByTrafficAuthority [railSource],
    .fact "Tarif oder Ausführungsbestimmung auf Grund eines internationalen Übereinkommens erlassen"
      rail.basedOnInternationalConvention [railSource]]]

inductive TransitMode where
  | tram | trolleyBus | motorVehicle | other | unknown | disputed
  deriving Repr

def TransitMode.qualification : TransitMode → Evidence
  | .tram | .trolleyBus | .motorVehicle => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

def TransitMode.label : TransitMode → String
  | .tram => "Straßenbahn" | .trolleyBus => "Obus" | .motorVehicle => "Kraftfahrzeug"
  | .other => "Anderes Beförderungsmittel" | .unknown | .disputed => "Beförderungsmittel offen"

structure ScheduledTransit where
  mode : TransitMode
  scheduled : Evidence := .unknown
  authorizedUnderPBefG : Evidence := .unknown
  carriageConditions : Evidence := .unknown
  contractOfCarriage : Evidence := .unknown
  deriving Repr

def ScheduledTransit.guard (transit : ScheduledTransit) : Guard := .all [
  .fact transit.mode.label transit.mode.qualification [transitSource],
  .fact "Beförderung im Linienverkehr" transit.scheduled [transitSource],
  .fact "Beförderungsbedingung im Beförderungsvertrag" transit.carriageConditions [transitSource],
  .fact "Der konkrete Vertrag ist der zugehörige Beförderungsvertrag"
    transit.contractOfCarriage [transitSource],
  .fact "Beförderungsbedingung nach Maßgabe des Personenbeförderungsgesetzes genehmigt"
    transit.authorizedUnderPBefG [transitSource]]

structure PublishedTerms where
  federalNetworkAgencyGazette : Evidence := .unknown
  availableAtBusinessOffices : Evidence := .unknown
  deriving Repr

def PublishedTerms.guard (terms : PublishedTerms) : Guard := .all [
  .fact "Konkret bezeichnete AGB-Fassung im Amtsblatt der Bundesnetzagentur veröffentlicht"
    terms.federalNetworkAgencyGazette [publicationSource],
  .fact "Konkret bezeichnete AGB in den Geschäftsstellen des Verwenders bereitgehalten"
    terms.availableAtBusinessOffices [publicationSource]]

structure LetterboxContract where
  terms : PublishedTerms
  contractOfCarriage : Evidence := .unknown
  outsideBusinessPremises : Evidence := .unknown
  concludedByPostingMail : Evidence := .unknown
  deriving Repr

def LetterboxContract.guard (contract : LetterboxContract) : Guard := .all [
  contract.terms.guard,
  .fact "Beförderungsvertrag" contract.contractOfCarriage [mailSource],
  .fact "Vertragsschluss außerhalb von Geschäftsräumen" contract.outsideBusinessPremises [mailSource],
  .fact "Vertragsschluss durch Einwurf der Postsendung in Briefkasten"
    contract.concludedByPostingMail [mailSource]]

inductive Service where
  | telecommunications | information | otherService | noService | unknown | disputed
  deriving Repr

def Service.qualification : Service → Evidence
  | .telecommunications | .information | .otherService => .yes
  | .noService => .no
  | .unknown => .unknown
  | .disputed => .disputed

def Service.label : Service → String
  | .telecommunications => "Telekommunikationsdienstleistung"
  | .information => "Informationsdienstleistung"
  | .otherService => "Sonstige Dienstleistung"
  | .noService => "Anderer Vertragstyp" | .unknown | .disputed => "Vertragstyp offen"

structure RemoteSingleService where
  terms : PublishedTerms
  service : Service
  directlyUsingDistanceCommunication : Evidence := .unknown
  duringTelecommunicationsService : Evidence := .unknown
  suppliedInOneOperation : Evidence := .unknown
  disproportionateDifficultyBeforeContract : Evidence := .unknown
  deriving Repr

def RemoteSingleService.guard (contract : RemoteSingleService) : Guard := .all [
  contract.terms.guard,
  .fact contract.service.label contract.service.qualification [remoteSource],
  .fact "Dienstleistung unmittelbar durch Fernkommunikationsmittel"
    contract.directlyUsingDistanceCommunication [remoteSource],
  .fact "Dienstleistung während der Erbringung einer Telekommunikationsdienstleistung"
    contract.duringTelecommunicationsService [remoteSource],
  .fact "Dienstleistung in einem Mal erbracht" contract.suppliedInOneOperation [remoteSource],
  .fact "AGB vor dem Vertragsschluss nur unter unverhältnismäßigen Schwierigkeiten zugänglich zu machen"
    contract.disproportionateDifficultyBeforeContract [remoteSource]]

structure FundTerms where
  areInvestmentTermsOfCapitalManagementCompany : Evidence := .unknown
  approved : Evidence := .unknown
  deriving Repr

def FundTerms.guard (terms : FundTerms) : Guard := .all [
  .fact "Anlagebedingungen einer Kapitalverwaltungsgesellschaft"
    terms.areInvestmentTermsOfCapitalManagementCompany [fundSource],
  .fact "Anlagebedingungen der Kapitalverwaltungsgesellschaft genehmigt" terms.approved [fundSource]]

structure SpecialInclusion where
  assessmentAt : Option Tick := none
  exactVersion : Evidence := .unknown
  counterpartAgreed : Evidence := .unknown
  railway : Record Railway := {}
  transit : Record ScheduledTransit := {}
  letterbox : Record LetterboxContract := {}
  remote : Record RemoteSingleService := {}
  fund : Record FundTerms := {}
  deriving Repr

/-- Vertraglicher Einbeziehungsbefund für ein sachlich bestimmtes Regime
    außerhalb des § 305 Abs. 2 und 3 bzw. bei einer einmaligen Verbraucherklausel. -/
structure ExternalInclusion where
  designatedRegime : String
  regimeApplies : Evidence := .unknown
  acceptedInThatRegime : Evidence := .unknown
  deriving Repr

structure IndividualAgreement where
  id : String
  atTime : Tick
  individuallyAgreed : Evidence := .unknown
  otherwiseEffective : Evidence := .unknown
  displacesSameIssue : Evidence := .unknown
  deriving Repr

structure Surprise where
  unusualUnderCircumstances : Evidence := .unknown
  needNotAnticipate : Evidence := .unknown
  deriving Repr

inductive LeastFavorable where
  | first | second | equal | unknown | disputed
  deriving BEq, Repr

def LeastFavorable.matches (otherwise expected : LeastFavorable) : Evidence :=
  match otherwise with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if otherwise == expected then .yes else .no

structure Readings where
  first : String
  second : String
  bothLegallyPlausible : Evidence := .unknown
  unresolvedAfterOrdinaryInterpretation : Evidence := .unknown
  lessFavorableForTermsUser : LeastFavorable := .unknown
  deriving Repr

structure ContentReview where
  assessmentCorrespondsToApplicableReading : Evidence := .unknown
  invalidUnderApplicableRule : Evidence := .unknown
  deriving Repr

structure StatutoryFill where
  citation : String
  appliesToThisGap : Evidence := .unknown
  deriving Repr

structure Consequences where
  otherContractRequirementsMet : Evidence := .unknown
  contractGap : Evidence := .unknown
  statute : Record StatutoryFill := {}
  afterStatutoryChangeAssessed : Evidence := .unknown
  hardshipForAnyParty : Evidence := .unknown
  deriving Repr

structure Evasion where
  arrangement : String
  affectedLayers : List Layer
  establishedAlternativeArrangement : Evidence := .unknown
  legallyCircumventsProtection : Evidence := .unknown
  deriving Repr

def Evasion.guard (evasion : Evasion) (layer : Layer) : Guard := .all [
  .check "Anderweitige Vertragsgestaltung bezeichnet" (!evasion.arrangement.isEmpty),
  .check ("Umgehung betrifft " ++ layer.label) (evasion.affectedLayers.contains layer),
  .fact s!"Anderweitige Gestaltung {evasion.arrangement} festgestellt"
    evasion.establishedAlternativeArrangement [evasionSource],
  .fact s!"Rechtliche Einordnung als Umgehung des für {layer.label} einschlägigen Schutzes"
    evasion.legallyCircumventsProtection [evasionSource]]

structure Facts where
  asOf : Tick
  contract : Contract
  term : Clause
  scope : Scope := {}
  entry : EntryEvidence := {}
  advance : Record AdvanceAgreement := {}
  special : SpecialInclusion := {}
  externalEntry : Record ExternalInclusion := {}
  individual : Record IndividualAgreement := {}
  surprise : Surprise := {}
  readings : Record Readings := {}
  content : ContentReview := {}
  consequences : Consequences := {}
  evasion : Record Evasion := {}
  deriving Repr

inductive EntryRoute where
  | explicit | display | advance | railway | transit | letterbox | remote | fund | externallyAssessed
  deriving BEq, Repr

def EntryRoute.id : EntryRoute → String
  | .explicit => "express" | .display => "display" | .advance => "advance"
  | .railway => "rail" | .transit => "transit" | .letterbox => "letterbox" | .remote => "remote"
  | .fund => "fund" | .externallyAssessed => "external"

def EntryRoute.label : EntryRoute → String
  | .explicit => "ausdrücklicher Hinweis (§ 305 Abs. 2)"
  | .display => "deutlich sichtbarer Aushang bei den gesetzlichen Voraussetzungen (§ 305 Abs. 2)"
  | .advance => "wirksame Vorausvereinbarung (§ 305 Abs. 3)"
  | .railway => "qualifizierte Eisenbahntarife oder Ausführungsbestimmungen (§ 305a Nr. 1)"
  | .transit => "genehmigte Bedingungen im Linienverkehr (§ 305a Nr. 1)"
  | .letterbox => "Beförderungsvertrag durch Posteinwurf (§ 305a Nr. 2 Buchst. a)"
  | .remote => "gesetzlich erfasste fernkommunikative Einmaldienstleistung (§ 305a Nr. 2 Buchst. b)"
  | .fund => "genehmigte Anlagebedingungen einer Kapitalverwaltungsgesellschaft (§ 305a Nr. 3)"
  | .externallyAssessed => "gesondert geprüfter Einbeziehungsweg"

def EntryRoute.sources : EntryRoute → List String
  | .explicit => [expressSource, accessSource, disabilitySource, assentSource]
  | .display => [postedSource, accessSource, disabilitySource, assentSource]
  | .advance => [advanceSource]
  | .railway => [specialAssentSource, railSource]
  | .transit => [specialAssentSource, transitSource]
  | .letterbox => [specialAssentSource, publicationSource, mailSource]
  | .remote => [specialAssentSource, publicationSource, remoteSource]
  | .fund => [specialAssentSource, fundSource]
  | .externallyAssessed => []

def routes : List EntryRoute := [.explicit, .display, .advance, .railway, .transit, .letterbox, .remote,
  .fund, .externallyAssessed]

inductive Effect where
  | isStandardTerm | presentationImmaterial | negotiatedTerm | otherStandardPrerequisiteMissing
  | entryRoute (route : EntryRoute) | incorporated | entryDeclined | surpriseExcluded
  | individualPrevails | interpretedFirst | interpretedSecond | contentInvalid
  | contractSurvives | statutoryBasisApplies | statutoryTerm (citation : String) | wholeInvalid
  | protectedByAntiCircumvention (layer : Layer)
  deriving BEq, Repr

def Effect.render : Effect → String
  | .isStandardTerm => "Allgemeine Geschäftsbedingung nach § 305 Abs. 1"
  | .presentationImmaterial => "Platzierung, Umfang, Schriftart und Vertragsform sind für die AGB-Einordnung unbeachtlich (§ 305 Abs. 1 Satz 2)"
  | .negotiatedTerm => "Der bezeichnete ausgehandelte Teil ist von der AGB-Einordnung ausgenommen (§ 305 Abs. 1 Satz 3)"
  | .otherStandardPrerequisiteMissing => "Ein Merkmal der AGB-Definition fehlt (§ 305 Abs. 1 Satz 1)"
  | .entryRoute route => s!"Einbeziehungsweg für die bezeichnete Fassung gestützt durch {route.label}"
  | .incorporated => "Die bezeichnete Bestimmung ist im geprüften Einbeziehungsumfang Vertragsbestandteil"
  | .entryDeclined => "Fehlende Einbeziehung der bezeichneten Bestimmung auf den geprüften Wegen"
  | .surpriseExcluded => "Die überraschende Bestimmung ist vom Vertragsinhalt ausgeschlossen (§ 305c Abs. 1)"
  | .individualPrevails => "Die wirksame Individualabrede geht für die bezeichnete Rechtsfrage vor (§ 305b)"
  | .interpretedFirst | .interpretedSecond => "Bezeichnete Auslegung zulasten des Verwenders bei verbleibenden Zweifeln (§ 305c Abs. 2)"
  | .contentInvalid => "Unwirksamkeit im bezeichneten Umfang nach dem gesondert belegten Befund der Inhaltskontrolle"
  | .contractSurvives => "Vertrag bleibt im Übrigen wirksam (§ 306 Abs. 1)"
  | .statutoryBasisApplies => "Die gesetzlichen Vorschriften bestimmen den Inhalt im ausgefallenen Umfang bei der Prüfung der Vertragsfortführung (§ 306 Abs. 2)"
  | .statutoryTerm citation => s!"{citation} regelt nach der Fallfeststellung den bezeichneten Vertragsteil (§ 306 Abs. 2)"
  | .wholeInvalid => "Gesamtunwirksamkeit wegen unzumutbarer Härte auch beim Inhalt nach gesetzlicher Ersetzung (§ 306 Abs. 3)"
  | .protectedByAntiCircumvention layer => s!"Schutz bei der bezeichneten Umgehung anwendbar für {layer.label} (§ 306a)"

def Facts.base (facts : Facts) : Guard := .all [
  .fact "Ausgewertete BGB-Fassung zeitlich anwendbar" facts.scope.normApplicable,
  .fact "AGB-Abschnitt im bezeichneten Sachbereich nach seiner gesonderten Anwendungsprüfung einschlägig"
    facts.scope.sectionApplicable,
  .check "Vertrag, Parteien, Klausel und Fassung eindeutig bezeichnet"
    (!facts.contract.id.isEmpty && !facts.contract.termsUser.isEmpty &&
      !facts.contract.counterpart.isEmpty && facts.contract.termsUser != facts.contract.counterpart &&
      !facts.term.id.isEmpty && !facts.term.version.isEmpty),
  observedTime "Vertragsschluss" facts.contract.conclusionAt facts.asOf]

def Facts.ordinaryContractConclusion (facts : Facts) : Guard :=
  .fact "Vertrag im Übrigen zustande gekommen und ohne die hier geprüfte AGB-Frage wirksam"
    facts.contract.establishedApartFromTerms

def Clause.negotiation (term : Clause) : Guard :=
  .fact "Vertragsparteien haben den bezeichneten Teil im Einzelnen ausgehandelt"
    term.negotiatedInDetail [negotiationSource]

def Clause.prerequisites (term : Clause) : Guard := .all [
  .fact "Bestimmung ist eine Vertragsbedingung" term.contractualTerm [definitionSource],
  .fact "Vertragsbedingung vorformuliert" term.preparedInAdvance [definitionSource],
  .fact "Vorformulierung für eine Vielzahl von Verträgen bestimmt"
    term.intendedForMultipleContracts [definitionSource],
  .fact "Der Verwender stellt die Bedingungen gegenüber der anderen Partei bei Vertragsschluss"
    term.suppliedByUserAtConclusion [definitionSource]]

def Clause.isStandard (term : Clause) : Guard :=
  .all [term.prerequisites, .deny term.negotiation]

def Facts.evasionFor (facts : Facts) (layer : Layer) : Guard :=
  facts.evasion.guard ("Anderweitige Gestaltung zur Umgehung für " ++ layer.label) [evasionSource]
    (·.guard layer)

def Facts.oneTimeConsumer (facts : Facts) : Guard := .all [
  .fact "Verbrauchervertrag mit unbeeinflussbarer vorformulierter Einmalbedingung nach § 310 Abs. 3 Nr. 2"
    facts.scope.singleUseConsumerProtection,
  .fact "Einschlägige Bestimmung ist vorformulierte Vertragsbedingung" facts.term.preparedInAdvance,
  .fact "Bestimmung betrifft den konkreten Vertrag" facts.term.contractualTerm,
  .deny facts.term.negotiation]

def Facts.protectedFor (facts : Facts) (layer : Layer) : Guard :=
  let singleUseLayer := match layer with
    | .interpretation | .contentReview | .consequences => facts.oneTimeConsumer
    | _ => .bottom
  .any [facts.term.isStandard, facts.evasionFor layer, singleUseLayer]

def Facts.classification (facts : Facts) : List (Branch Effect) :=
  let term := facts.term
  let now := some facts.contract.conclusionAt
  [⟨"classify-agb", [definitionSource, negotiationSource], term.subject, .isStandardTerm,
    .all [facts.base, term.isStandard], now⟩,
   ⟨"classification-appearance-neutral", [presentationSource], term.subject, .presentationImmaterial,
     .all [facts.base, .fact ("Äußere Gestalt zur Dokumentation: " ++ term.formFeatures) .yes
       [presentationSource]], now⟩,
   ⟨"individually-negotiated-part", [negotiationSource], term.subject, .negotiatedTerm,
     .all [facts.base, .fact "Vertragsbedingung" term.contractualTerm [definitionSource], term.negotiation], now⟩,
   ⟨"defining-prerequisite-absent", [definitionSource], term.subject, .otherStandardPrerequisiteMissing,
     .all [facts.base, .deny term.prerequisites], now⟩]

def Facts.evasionRules (facts : Facts) : List (Branch Effect) :=
  layers.map fun layer =>
    Branch.mk ("anti-circumvention-" ++ layer.id) [evasionSource] facts.term.subject
      (.protectedByAntiCircumvention layer) (.all [facts.base, facts.evasionFor layer]) none

def Facts.regularScope (facts : Facts) : Guard := .all [facts.protectedFor .incorporation,
  .fact "§ 305 Abs. 2 und 3 für diese Einbeziehung nach gesonderter Prüfung des § 310 anwendbar"
    facts.scope.regularInclusionApplicable]

def Facts.specialScope (facts : Facts) : Guard := .all [facts.protectedFor .incorporation,
  .fact "Sondereinbeziehung nach § 305a im konkreten Sachbereich einschlägig"
    facts.scope.specialInclusionApplicable [specialAssentSource],
  .fact "Sondereinbeziehung betrifft genau diese AGB-Fassung"
    facts.special.exactVersion [specialAssentSource],
  .fact "Anderer Vertragsteil ist mit Geltung der AGB einverstanden"
    facts.special.counterpartAgreed [specialAssentSource],
  match facts.special.assessmentAt with
  | none => .fact "Einverständnis im Zeitpunkt des konkret geprüften Vertragsschlusses" .unknown [specialAssentSource]
  | some when => .check s!"Sondereinbeziehung für Vertragsschluss bei t={facts.contract.conclusionAt} beurteilt"
      (when == facts.contract.conclusionAt)]

def Facts.externalScope (facts : Facts) (external : ExternalInclusion) : Guard := .all [
  .any [.deny facts.regularScope, facts.oneTimeConsumer],
  .check "Einschlägiges gesondertes Regime eindeutig bezeichnet" (!external.designatedRegime.isEmpty),
  .fact s!"Gesondertes Einbeziehungsregime {external.designatedRegime} im konkreten Fall anwendbar"
    external.regimeApplies]

def Facts.entryBy (facts : Facts) (route : EntryRoute) : Guard :=
  let time := facts.contract.conclusionAt
  let present := fun kind => Guard.all [facts.regularScope, facts.entry.forTime time,
    kind, facts.entry.access, facts.entry.assent]
  let special := facts.special
  match route with
  | .explicit => present facts.entry.express
  | .display => present facts.entry.posted
  | .advance => .all [facts.regularScope,
      facts.advance.guard route.label [advanceSource] (·.applies time)]
  | .railway => .all [facts.specialScope, special.railway.guard route.label route.sources Railway.guard]
  | .transit => .all [facts.specialScope, special.transit.guard route.label route.sources ScheduledTransit.guard]
  | .letterbox => .all [facts.specialScope, special.letterbox.guard route.label route.sources LetterboxContract.guard]
  | .remote => .all [facts.specialScope, special.remote.guard route.label route.sources RemoteSingleService.guard]
  | .fund => .all [facts.specialScope, special.fund.guard route.label route.sources FundTerms.guard]
  | .externallyAssessed => facts.externalEntry.guard "Gesondert geprüfter Einbeziehungsweg" [] fun external => .all [
      facts.externalScope external,
      .fact s!"Bedingung nach {external.designatedRegime} wirksam vereinbart"
        external.acceptedInThatRegime]

def Facts.priorToSurprise (facts : Facts) : Guard :=
  .any (routes.map facts.entryBy)

def Facts.nonincorporation (facts : Facts) : Guard := .all [
  .any [facts.regularScope,
    .all [facts.protectedFor .incorporation,
      .fact "§ 305a-Regime wird für diese Einbeziehung geprüft" facts.scope.specialInclusionApplicable],
    facts.externalEntry.guard "Anwendbarkeit eines gesonderten Regimes" [] facts.externalScope],
  .deny facts.priorToSurprise]

def Facts.surpriseException (facts : Facts) : Guard := .all [
  facts.protectedFor .surprise,
  .fact ("Bestimmung nach Umständen und Vertragserscheinungsbild ungewöhnlich (" ++
    facts.term.formFeatures ++ ")") facts.surprise.unusualUnderCircumstances [surpriseSource],
  .fact "Vertragspartner braucht nach den Umständen mit dieser Bestimmung nicht zu rechnen"
    facts.surprise.needNotAnticipate [surpriseSource]]

def Facts.membership (facts : Facts) : Guard := .all [
  facts.priorToSurprise, .deny facts.surpriseException]

def Facts.membershipRules (facts : Facts) : List (Branch Effect) :=
  let core := Guard.all [facts.base, facts.ordinaryContractConclusion]
  let when := some facts.contract.conclusionAt
  let byRoute := routes.map fun route =>
    Branch.mk ("inclusion-route-" ++ route.id) route.sources facts.term.subject (.entryRoute route)
      (.all [core, facts.entryBy route]) when
  byRoute ++ [⟨"incorporated-in-contract", [], facts.term.subject, .incorporated,
      .all [core, facts.membership], when⟩,
    ⟨"lack-of-inclusion-on-checked-routes", [assentSource, advanceSource, specialAssentSource],
      facts.term.subject, .entryDeclined,
      .all [core, .any (layers.map facts.protectedFor), facts.nonincorporation], when⟩,
    ⟨"surprising-clause-excluded", [surpriseSource], facts.term.subject, .surpriseExcluded,
      .all [core, facts.priorToSurprise, facts.surpriseException], when⟩]

def Facts.individualPriority (facts : Facts) : Guard := .all [facts.protectedFor .priority,
  facts.individual.guard "Entgegenstehende Individualabrede" [prioritySource] fun individual => .all [
    .check "Individualabrede und AGB-Klausel sind eigenständig bezeichnet"
      (!individual.id.isEmpty && individual.id != facts.term.id),
    observedTime "Individualabrede" individual.atTime facts.asOf,
    .fact "Diese Individualabrede wurde zwischen den Parteien getroffen"
      individual.individuallyAgreed [prioritySource],
    .fact "Individualabrede im maßgeblichen Verhältnis wirksam" individual.otherwiseEffective [prioritySource],
    .fact "Individualabrede und AGB regeln dieselbe Frage abweichend" individual.displacesSameIssue [prioritySource]]]

def Facts.priorityRule (facts : Facts) : Branch Effect :=
  let subject := match facts.individual.selected with
    | none => facts.term.subject
    | some individual => s!"{individual.id} gegenüber {facts.term.subject}"
  ⟨"individual-agreement-priority", [prioritySource], subject, .individualPrevails,
    .all [facts.base, facts.ordinaryContractConclusion, facts.membership, facts.individualPriority],
    facts.individual.selected.map (·.atTime)⟩

def Facts.interpretationRules (facts : Facts) : List (Branch Effect) :=
  let qualifications := Guard.all [facts.base, facts.ordinaryContractConclusion,
    facts.protectedFor .interpretation, facts.membership, .deny facts.individualPriority]
  let possible := fun (pair : Readings) => Guard.all [
    .check "Zwei auslegungsfähige Alternativen eindeutig unterschieden"
      (!pair.first.isEmpty && !pair.second.isEmpty && pair.first != pair.second),
    .fact "Beide Lesarten sind nach gesonderter Auslegung vertretbar"
      pair.bothLegallyPlausible [ambiguitySource],
    .fact "Nach Ausschöpfung der herangezogenen Auslegungsmittel bleiben relevante Zweifel"
      pair.unresolvedAfterOrdinaryInterpretation [ambiguitySource]]
  let choose := fun (side : LeastFavorable) =>
    facts.readings.guard "Verbleibende Auslegungszweifel" [ambiguitySource] fun pair => .all [possible pair,
      .fact "Die bezeichnete Lesart ist für den Verwender in der konkreten Rechtsfrage nachteiliger"
        (pair.lessFavorableForTermsUser.matches side) [ambiguitySource]]
  let desc := fun (first : Bool) => match facts.readings.selected with
    | none => facts.term.subject
    | some pair => s!"{facts.term.subject}: {if first then pair.first else pair.second}"
  [⟨"ambiguity-first-reading", [ambiguitySource], desc true, .interpretedFirst,
      .all [qualifications, choose .first], none⟩,
   ⟨"ambiguity-second-reading", [ambiguitySource], desc false, .interpretedSecond,
      .all [qualifications, choose .second], none⟩]

def Facts.invalidity (facts : Facts) : Guard := .all [
  facts.protectedFor .contentReview,
  facts.membership,
  .deny facts.individualPriority,
  .fact "Inhaltskontrollbefund betrifft die bei dieser Rechtsfrage maßgebliche Lesart"
    facts.content.assessmentCorrespondsToApplicableReading,
  .fact "Unwirksamkeit der Bestimmung im bezeichneten Umfang nach gesonderter Inhaltskontrolle festgestellt"
    facts.content.invalidUnderApplicableRule]

def Facts.contentRule (facts : Facts) : Branch Effect :=
  ⟨"external-content-invalidity", [retainSource, statuteSource], facts.term.subject, .contentInvalid,
    .all [facts.base, facts.ordinaryContractConclusion, facts.term.portionGuard, facts.invalidity], none⟩

def Facts.failedTerm (facts : Facts) : Guard := .all [
  facts.base, facts.ordinaryContractConclusion, facts.protectedFor .consequences,
  facts.term.portionGuard,
  .any [facts.nonincorporation, .all [facts.priorToSurprise, facts.surpriseException], facts.invalidity]]

def Facts.hardship (facts : Facts) : Guard :=
  .fact "Festhalten am Vertrag stellt für wenigstens eine Vertragspartei eine unzumutbare Härte dar"
    facts.consequences.hardshipForAnyParty [hardshipSource]

def Facts.remainderAssessed (facts : Facts) : Guard := .all [
  facts.failedTerm,
  .fact "Übrige Wirksamkeitsvoraussetzungen des Vertrags erfüllt"
    facts.consequences.otherContractRequirementsMet [retainSource],
  .fact "Härtebewertung berücksichtigt die gesetzliche Rechtslage nach Wegfall der Bestimmung"
    facts.consequences.afterStatutoryChangeAssessed [hardshipSource]]

def Facts.remainderRule (facts : Facts) : Branch Effect :=
  ⟨"contract-survives-clause-loss", [retainSource, hardshipSource], facts.contract.id, .contractSurvives,
    .all [facts.remainderAssessed, .deny facts.hardship], none⟩

def Facts.hardshipRule (facts : Facts) : Branch Effect :=
  ⟨"contract-invalid-for-hardship", [hardshipSource], facts.contract.id, .wholeInvalid,
    .all [facts.remainderAssessed, facts.hardship], none⟩

def Facts.repairRules (facts : Facts) : List (Branch Effect) :=
  let citation := match facts.consequences.statute.selected with
    | none => "einzeln zu ermittelnde gesetzliche Regelung"
    | some statute => statute.citation
  [facts.remainderRule,
   ⟨"statutory-content-at-clause-gap", [statuteSource], facts.term.subject, .statutoryBasisApplies,
      .all [facts.failedTerm,
        .fact "Die verbleibende Regelungsfrage bedarf nach Ausfall der Bestimmung einer gesetzlichen Regelung"
          facts.consequences.contractGap [statuteSource]], none⟩,
   ⟨"specified-operative-statutory-replacement", [statuteSource], facts.term.subject,
      .statutoryTerm citation,
      .all [facts.remainderRule.guard,
        .fact "Gerade diese Frage des fortbestehenden Vertrags bedarf gesetzlicher Regelung"
          facts.consequences.contractGap [statuteSource],
        facts.consequences.statute.guard "Konkrete gesetzliche Regel für den ausgefallenen Umfang"
          [statuteSource] fun statute => .all [
            .check "Konkrete gesetzliche Regelung eindeutig bezeichnet" (!statute.citation.isEmpty),
            .fact s!"{statute.citation} passt nach der Fallprüfung zur bezeichneten Regelungsfrage"
              statute.appliesToThisGap [statuteSource]]], none⟩,
   facts.hardshipRule]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.classification ++ facts.evasionRules ++ facts.membershipRules ++ [facts.priorityRule] ++
    facts.interpretationRules ++ [facts.contentRule] ++ facts.repairRules

def Facts.hasEffect (facts : Facts) (effect : Effect) : Bool :=
  facts.rules.any fun rule => rule.outcome == effect && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem presentation_does_not_change_definition (term : Clause) (layout : Presentation) :
    ({ term with presentation := layout } : Clause).isStandard.established = term.isStandard.established := rfl

/-- Die Fortgeltung und die Härteausnahme benötigen entgegengesetzte Belege
    zur selben Rechtsfrage nach Berücksichtigung der gesetzlichen Regelung. -/
theorem hardship_excludes_remainder (facts : Facts) :
    facts.hardshipRule.guard.Holds true → ¬ facts.remainderRule.guard.Holds true := by
  intro total remains
  have severe : facts.consequences.hardshipForAnyParty = .yes := total.2
  have tolerable : facts.consequences.hardshipForAnyParty = .no := remains.2
  rw [severe] at tolerable
  contradiction

namespace Examples

def absentRecord : Record α := ⟨none, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩

def expressAt (time : Tick) : EntryEvidence := {
  assessedAt := some time
  exactVersion := .yes
  expressNotice := .yes
  noticeDisproportionatelyDifficultByTransactionKind := .no
  noticeDisplayedAtConclusionPlace := .no
  displayClearlyVisible := .no
  opportunityToRead := .yes
  reasonableAccess := .yes
  disabilityRecognizable := .no
  counterpartAgreed := .yes }

def specialAt : SpecialInclusion := {
  assessmentAt := some 10
  exactVersion := .yes
  counterpartAgreed := .yes
  railway := absentRecord
  transit := absentRecord
  letterbox := absentRecord
  remote := absentRecord
  fund := absentRecord }

def remaining : Consequences := {
  otherContractRequirementsMet := .yes
  contractGap := .yes
  statute := recorded ⟨"§ 271 Abs. 1 BGB", .yes⟩
  afterStatutoryChangeAssessed := .yes
  hardshipForAnyParty := .no }

def base : Facts := {
  asOf := 10
  contract := ⟨"Vertrag K", "Verwender V", "Vertragspartner A", 10, .yes⟩
  term := {
    id := "Klausel K1"
    version := "Fassung F1"
    contractualTerm := .yes
    preparedInAdvance := .yes
    intendedForMultipleContracts := .yes
    suppliedByUserAtConclusion := .yes
    negotiatedInDetail := .no }
  scope := ⟨.yes, .yes, .yes, .yes, .no⟩
  entry := expressAt 10
  advance := absentRecord
  special := specialAt
  externalEntry := absentRecord
  individual := absentRecord
  surprise := ⟨.no, .no⟩
  readings := absentRecord
  content := ⟨.yes, .no⟩
  consequences := remaining
  evasion := absentRecord }

def differentPresentation : Facts := {
  base with term := { base.term with presentation := ⟨.inDocument, "eine Zeile", "Großschrift",
    "notariell beurkundete Vertragsform"⟩ } }

def singleUse : Facts := { base with term := { base.term with intendedForMultipleContracts := .no } }

def negotiated : Facts := { base with term := {
  base.term with negotiatedInDetail := .yes, portion := .part "Fristteil" .yes } }

def negotiationOpen : Facts := { base with term := { base.term with negotiatedInDetail := .unknown } }

def noAssent : Facts := {
  base with
  entry := { base.entry with counterpartAgreed := .no }
  special := { base.special with counterpartAgreed := .no } }

def assentOpen : Facts := { base with entry := { base.entry with counterpartAgreed := .unknown } }

def displayed : Facts := { base with entry := {
  base.entry with
  expressNotice := .no
  noticeDisproportionatelyDifficultByTransactionKind := .yes
  noticeDisplayedAtConclusionPlace := .yes
  displayClearlyVisible := .yes } }

def easyExpress : Facts := { displayed with entry := {
  displayed.entry with noticeDisproportionatelyDifficultByTransactionKind := .no } }

def wrongPlace : Facts := { displayed with entry := { displayed.entry with noticeDisplayedAtConclusionPlace := .no } }

def inaccessible : Facts := { base with entry := {
  base.entry with disabilityRecognizable := .yes, disabilityAccommodated := .no } }

def accessible : Facts := { inaccessible with entry := { inaccessible.entry with disabilityAccommodated := .yes } }

def accessOpen : Facts := { base with entry := { base.entry with opportunityToRead := .unknown } }

def signedAdvance : AdvanceAgreement := ⟨4, expressAt 4, .yes, .yes, .yes, .yes⟩
def advance : Facts := { noAssent with advance := recorded signedAdvance }
def advanceMismatch : Facts := { advance with advance := recorded { signedAdvance with subsequentTransactionCovered := .no } }
def advanceTooLate : Facts := {
  advance with asOf := 15, advance := recorded { signedAdvance with atTime := 12, entry := expressAt 12 } }
def advanceAccessMissing : Facts := { advance with advance := recorded {
  signedAdvance with entry := { signedAdvance.entry with opportunityToRead := .no } } }

def noRegularPath : Facts := { base with entry := {
  base.entry with expressNotice := .no, opportunityToRead := .no } }

def railApproval : Facts := { noRegularPath with special := { specialAt with
  railway := recorded ⟨.tariff, .yes, .no, .yes⟩ } }
def railConvention : Facts := { noRegularPath with special := { specialAt with
  railway := recorded ⟨.implementingProvision, .no, .yes, .yes⟩ } }
def railNoAuthority : Facts := { noRegularPath with special := { specialAt with
  railway := recorded ⟨.tariff, .no, .no, .yes⟩ } }
def railNoAssent : Facts := { railApproval with special := { railApproval.special with counterpartAgreed := .no } }

def transit (mode : TransitMode) (scheduled approved : Evidence) : Facts := {
  noRegularPath with special := { specialAt with
    transit := recorded ⟨mode, scheduled, approved, .yes, .yes⟩ } }

def allPublished : PublishedTerms := ⟨.yes, .yes⟩
def mailFacts : LetterboxContract := ⟨allPublished, .yes, .yes, .yes⟩
def mail (mailFacts : LetterboxContract) : Facts := { noRegularPath with special := {
  specialAt with letterbox := recorded mailFacts } }

def remoteFacts : RemoteSingleService := ⟨allPublished, .information, .yes, .yes, .yes, .yes⟩
def remote (remoteFacts : RemoteSingleService) : Facts := { noRegularPath with special := {
  specialAt with remote := recorded remoteFacts } }

def fund (approved : Evidence) : Facts := { noRegularPath with special := {
  specialAt with fund := recorded ⟨.yes, approved⟩ } }

def differentAgreement : IndividualAgreement := ⟨"Individualabrede I", 10, .yes, .yes, .yes⟩
def individualPriority : Facts := { base with individual := recorded differentAgreement }
def individualOtherIssue : Facts := { base with individual := recorded {
  differentAgreement with displacesSameIssue := .no } }
def individualFuture : Facts := { base with individual := recorded { differentAgreement with atTime := 15 } }

def surprising : Facts := { base with surprise := ⟨.yes, .yes⟩ }
def unusualButExpected : Facts := { base with surprise := ⟨.yes, .no⟩ }
def surpriseOpen : Facts := { base with surprise := ⟨.yes, .unknown⟩ }

def ambiguousReadings : Readings := ⟨"Kein Ausschluss von X", "Ausschluss von X", .yes, .yes, .first⟩
def ambiguity : Facts := { base with readings := recorded ambiguousReadings }
def ambiguityResolved : Facts := { base with readings := recorded {
  ambiguousReadings with unresolvedAfterOrdinaryInterpretation := .no } }
def ambiguityOpen : Facts := { base with readings := recorded {
  ambiguousReadings with lessFavorableForTermsUser := .unknown } }
def ambiguityWithIndividual : Facts := { ambiguity with individual := recorded differentAgreement }

def invalidContent : Facts := { base with content := ⟨.yes, .yes⟩ }
def invalidPart : Facts := { invalidContent with term := { invalidContent.term with portion := .part "T" .yes } }
def inseparablePart : Facts := { invalidContent with term := { invalidContent.term with portion := .part "T" .no } }
def contentOpen : Facts := { base with content := ⟨.yes, .unknown⟩ }
def wrongReading : Facts := { base with content := ⟨.unknown, .yes⟩ }

def statuteUnknown : Facts := { invalidContent with consequences := {
  remaining with statute := {}, afterStatutoryChangeAssessed := .unknown } }
def hardship : Facts := { invalidContent with consequences := { remaining with hardshipForAnyParty := .yes } }
def hardshipOpen : Facts := { invalidContent with consequences := { remaining with hardshipForAnyParty := .unknown } }
def hardshipOnlyOldText : Facts := { hardship with consequences := {
  hardship.consequences with afterStatutoryChangeAssessed := .no } }

def alternativeDevice : Evasion :=
  ⟨"wirtschaftlich gleichwirkende Nebenabrede", [.incorporation, .consequences], .yes, .yes⟩
def evasion : Facts := {
  noAssent with term := singleUse.term, evasion := recorded alternativeDevice }
def evasionOpen : Facts := { evasion with evasion := recorded {
  alternativeDevice with legallyCircumventsProtection := .unknown } }
def evasionOnlyInertConsequences : Facts := { evasion with evasion := recorded {
  alternativeDevice with affectedLayers := [.consequences] } }

def oneUseConsumer : Facts := {
  singleUse with
  scope := { singleUse.scope with regularInclusionApplicable := .no, singleUseConsumerProtection := .yes }
  externalEntry := recorded ⟨"Vereinbarung der Einmalbedingung im Verbrauchervertrag", .yes, .yes⟩
  surprise := ⟨.yes, .yes⟩
  readings := recorded ambiguousReadings }

def externalOpen : Facts := {
  base with
  scope := { base.scope with regularInclusionApplicable := .no, specialInclusionApplicable := .no }
  externalEntry := {} }

def externalAccepted : Facts := {
  externalOpen with
  externalEntry := recorded ⟨"Einbeziehung im Unternehmerverkehr nach gesonderter Vertragsprüfung", .yes, .yes⟩ }

def sectionExcluded : Facts := { base with scope := { base.scope with sectionApplicable := .no } }

end Examples

open Examples in
theorem classification_cases :
    base.hasEffect .isStandardTerm = true ∧
    differentPresentation.hasEffect .isStandardTerm = true ∧
    differentPresentation.hasEffect .presentationImmaterial = true ∧
    singleUse.hasEffect .otherStandardPrerequisiteMissing = true ∧
    negotiated.hasEffect .negotiatedTerm = true ∧ negotiated.hasEffect .isStandardTerm = false ∧
    negotiationOpen.openFinding "classify-agb" = true := by decide

open Examples in
theorem ordinary_entry_cases :
    base.hasEffect (.entryRoute .explicit) = true ∧ base.hasEffect .incorporated = true ∧
    displayed.hasEffect (.entryRoute .display) = true ∧ easyExpress.hasEffect .incorporated = false ∧
    wrongPlace.hasEffect .incorporated = false ∧ noAssent.hasEffect .entryDeclined = true ∧
    assentOpen.openFinding "incorporated-in-contract" = true := by decide

open Examples in
theorem awareness_and_access_cases :
    inaccessible.hasEffect .incorporated = false ∧ inaccessible.hasEffect .entryDeclined = true ∧
    accessible.hasEffect .incorporated = true ∧ accessOpen.openFinding "incorporated-in-contract" = true := by decide

open Examples in
theorem advance_agreement_cases :
    advance.hasEffect (.entryRoute .advance) = true ∧ advance.hasEffect .incorporated = true ∧
    advanceMismatch.hasEffect .incorporated = false ∧ advanceTooLate.hasEffect .incorporated = false ∧
    advanceAccessMissing.hasEffect .incorporated = false := by decide

open Examples in
theorem transport_special_cases :
    railApproval.hasEffect (.entryRoute .railway) = true ∧
    railConvention.hasEffect .incorporated = true ∧ railNoAuthority.hasEffect .incorporated = false ∧
    railNoAssent.hasEffect .incorporated = false ∧
    (transit .tram .yes .yes).hasEffect (.entryRoute .transit) = true ∧
    (transit .trolleyBus .yes .yes).hasEffect .incorporated = true ∧
    (transit .motorVehicle .yes .yes).hasEffect .incorporated = true ∧
    (transit .motorVehicle .no .yes).hasEffect .incorporated = false ∧
    (transit .tram .yes .unknown).openFinding "inclusion-route-transit" = true := by decide

open Examples in
theorem published_special_cases :
    (mail mailFacts).hasEffect .incorporated = true ∧
    (mail { mailFacts with outsideBusinessPremises := .no }).hasEffect .incorporated = false ∧
    (mail { mailFacts with terms := ⟨.yes, .no⟩ }).hasEffect .incorporated = false ∧
    (remote remoteFacts).hasEffect .incorporated = true ∧
    (remote { remoteFacts with suppliedInOneOperation := .no }).hasEffect .incorporated = false ∧
    (remote { remoteFacts with duringTelecommunicationsService := .no }).hasEffect .incorporated = false ∧
    (remote { remoteFacts with disproportionateDifficultyBeforeContract := .no }).hasEffect .incorporated = false ∧
    (remote { remoteFacts with terms := ⟨.no, .yes⟩ }).hasEffect .incorporated = false := by decide

open Examples in
theorem fund_approval_cases :
    (fund .yes).hasEffect .incorporated = true ∧ (fund .no).hasEffect .incorporated = false ∧
    (fund .unknown).openFinding "inclusion-route-fund" = true := by decide

open Examples in
theorem priority_differs_from_clause_failure :
    individualPriority.hasEffect .individualPrevails = true ∧
    individualPriority.hasEffect .incorporated = true ∧
    individualPriority.hasEffect .statutoryBasisApplies = false ∧
    individualOtherIssue.hasEffect .individualPrevails = false ∧
    individualFuture.hasEffect .individualPrevails = false ∧
    ambiguityWithIndividual.hasEffect .interpretedFirst = false := by decide

open Examples in
theorem surprise_rules_and_separate_interpretation :
    surprising.hasEffect (.entryRoute .explicit) = true ∧
    surprising.hasEffect .surpriseExcluded = true ∧ surprising.hasEffect .incorporated = false ∧
    unusualButExpected.hasEffect .incorporated = true ∧
    surpriseOpen.openFinding "incorporated-in-contract" = true ∧
    ambiguity.hasEffect .incorporated = true ∧ ambiguity.hasEffect .interpretedFirst = true ∧
    ambiguity.hasEffect .interpretedSecond = false ∧ ambiguityResolved.hasEffect .interpretedFirst = false ∧
    ambiguityOpen.openFinding "ambiguity-first-reading" = true ∧
    ambiguityOpen.openFinding "ambiguity-second-reading" = true := by decide

open Examples in
theorem scope_of_statutory_repair :
    invalidContent.hasEffect .contentInvalid = true ∧ invalidPart.hasEffect .statutoryBasisApplies = true ∧
    invalidPart.hasEffect (.statutoryTerm "§ 271 Abs. 1 BGB") = true ∧
    inseparablePart.hasEffect .statutoryBasisApplies = false ∧
    contentOpen.openFinding "contract-survives-clause-loss" = true ∧
    wrongReading.openFinding "external-content-invalidity" = true ∧
    statuteUnknown.hasEffect .statutoryBasisApplies = true ∧
    statuteUnknown.openFinding "specified-operative-statutory-replacement" = true := by decide

open Examples in
theorem hardship_considers_the_statutory_content :
    invalidContent.hasEffect .contractSurvives = true ∧
    hardship.hasEffect .wholeInvalid = true ∧ hardship.hasEffect .contractSurvives = false ∧
    hardship.hasEffect (.statutoryTerm "§ 271 Abs. 1 BGB") = false ∧
    hardshipOpen.openFinding "contract-invalid-for-hardship" = true ∧
    hardshipOnlyOldText.hasEffect .wholeInvalid = false := by decide

open Examples in
theorem anti_circumvention_has_a_defined_scope :
    evasion.hasEffect (.protectedByAntiCircumvention .incorporation) = true ∧
    evasion.hasEffect .isStandardTerm = false ∧ evasion.hasEffect .contractSurvives = true ∧
    evasionOpen.openFinding "anti-circumvention-incorporation" = true ∧
    evasionOnlyInertConsequences.hasEffect (.protectedByAntiCircumvention .consequences) = true ∧
    evasionOnlyInertConsequences.hasEffect .statutoryBasisApplies = false := by decide

open Examples in
theorem special_scope_under_section_310 :
    oneUseConsumer.hasEffect .isStandardTerm = false ∧
    oneUseConsumer.hasEffect .incorporated = true ∧
    oneUseConsumer.hasEffect .interpretedFirst = true ∧
    oneUseConsumer.hasEffect .surpriseExcluded = false ∧
    externalOpen.openFinding "incorporated-in-contract" = true ∧ externalOpen.hasEffect .entryDeclined = false ∧
    externalAccepted.hasEffect .incorporated = true ∧ sectionExcluded.hasEffect .isStandardTerm = false := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  { id, description, findings := facts.rules.map (Branch.map Effect.render), asOf := some facts.asOf, issues }

open Examples in
def package : Package := {
  id := "standard-terms"
  title := "AGB, Einbeziehung und Klauselausfall (§§ 305–306a BGB)"
  cases := [
    exampleCase "G-ordinary" "V stellt bei Abschluss eine für viele Verträge vorformulierte Bedingung, weist ausdrücklich auf sie hin und ermöglicht zumutbare Kenntnisnahme. A ist einverstanden." base,
    exampleCase "G-presentation" "Die Fassung steht in Großschrift unmittelbar in der notariell beurkundeten Vertragsurkunde. Die Tatbestandsmerkmale der AGB bleiben im Fall erfüllt." differentPresentation,
    exampleCase "G-single-use-not-general" "Die Klausel ist nur zum einmaligen Einsatz bestimmt. Die tatbestandlichen Voraussetzungen einer besonderen Verbraucherklausel liegen im Fall ausdrücklich nicht vor." singleUse,
    exampleCase "G-negotiated" "V und A haben den bezeichneten Klauselteil im Einzelnen ausgehandelt." negotiated,
    exampleCase "G-negotiation-open" "Ob der bezeichnete Teil im Einzelnen ausgehandelt wurde, ist offen." negotiationOpen,
    exampleCase "G-assent-absent" "A weist die Einbeziehung der Bedingungen zurück. Im Übrigen schließen die Parteien den Vertrag." noAssent,
    exampleCase "G-assent-open" "Hinweis und Zugangsmöglichkeit sind festgestellt. Das Einverständnis von A ist ungeklärt." assentOpen,
    exampleCase "G-visible-post" "Die Art des Vertragsschlusses lässt ausdrückliche Hinweise nur unter unverhältnismäßigen Schwierigkeiten zu. Ein deutlich sichtbarer Aushang steht am Abschlussort." displayed,
    exampleCase "G-post-no-impracticability" "V hängt die Bedingungen aus. Ein ausdrücklicher Hinweis ist nach Art des Vertragsschlusses ohne unverhältnismäßige Schwierigkeiten möglich." easyExpress,
    exampleCase "G-post-wrong-place" "Aushang ist sichtbar, steht aber an einem anderen Ort als dem des Vertragsschlusses." wrongPlace,
    exampleCase "G-disability-inaccessible" "V kann die körperliche Behinderung von A erkennen. Die angebotene Kenntnisnahmemöglichkeit berücksichtigt sie nicht angemessen." inaccessible,
    exampleCase "G-disability-adjusted" "Der Verwender stellt bei erkennbarer körperlicher Behinderung eine zumutbare, angemessen angepasste Kenntnisnahmemöglichkeit bereit." accessible,
    exampleCase "G-opportunity-open" "Ob A der Inhalt der bezeichneten Fassung zumutbar zugänglich war, bleibt offen." accessOpen,
    exampleCase "G-advance" "V und A vereinbaren bei t=4 unter den Voraussetzungen des § 305 Abs. 2 die Fassung für eine bestimmte Vertragsart. Das Geschäft bei t=10 ist erfasst." advance,
    exampleCase "G-advance-mismatch" "Die Vorausvereinbarung gilt für eine andere Art von Rechtsgeschäften als das konkrete Geschäft bei t=10." advanceMismatch,
    exampleCase "G-advance-future" "Die angebliche Vorausvereinbarung datiert von t=12, der geprüfte Vertragsschluss von t=10." advanceTooLate,
    exampleCase "G-advance-access-missing" "Bei der Vorausvereinbarung wurde die Möglichkeit zur Kenntnisnahme nicht eröffnet." advanceAccessMissing,
    exampleCase "G-rail-approved" "Der Eisenbahntarif wurde mit Genehmigung der zuständigen Verkehrsbehörde erlassen. A stimmt seiner Geltung im Beförderungsvertrag zu." railApproval,
    exampleCase "G-rail-convention" "Die Eisenbahn-Ausführungsbestimmung beruht auf internationalem Übereinkommen. A ist mit ihrer Geltung im Beförderungsvertrag einverstanden." railConvention,
    exampleCase "G-rail-no-authority" "Der Eisenbahntarif wurde ohne Verkehrsbehördengenehmigung und ohne internationales Übereinkommen erlassen." railNoAuthority,
    exampleCase "G-rail-assent-missing" "Die Tarife sind qualifiziert genehmigt. A stimmt ihrer Geltung nicht zu." railNoAssent,
    exampleCase "G-tram" "Nach PBefG genehmigte Beförderungsbedingungen einer Straßenbahn im Linienverkehr mit Einverständnis." (transit .tram .yes .yes),
    exampleCase "G-trolley" "Nach PBefG genehmigte Beförderungsbedingungen eines Obusses im Linienverkehr mit Einverständnis." (transit .trolleyBus .yes .yes),
    exampleCase "G-motor" "Nach PBefG genehmigte Beförderungsbedingungen eines Kraftfahrzeugs im Linienverkehr mit Einverständnis." (transit .motorVehicle .yes .yes),
    exampleCase "G-motor-not-liner" "Beförderung mit Kraftfahrzeug außerhalb des Linienverkehrs." (transit .motorVehicle .no .yes),
    exampleCase "G-transit-approval-open" "Im Linienverkehr ist eine einschlägige Genehmigung nach PBefG ungeklärt." (transit .tram .yes .unknown),
    exampleCase "G-mail-drop" "Der Beförderungsvertrag kommt durch Posteinwurf in einen Briefkasten außerhalb von Geschäftsräumen zustande. Veröffentlichte AGB werden in Geschäftsstellen bereitgehalten; A stimmt zu." (mail mailFacts),
    exampleCase "G-mail-inside" "Der Vertragsschluss durch Einwurf erfolgt innerhalb von Geschäftsräumen." (mail { mailFacts with outsideBusinessPremises := .no }),
    exampleCase "G-mail-offices-missing" "Die im Amtsblatt der Bundesnetzagentur veröffentlichten AGB werden in den Geschäftsstellen nicht bereitgehalten." (mail { mailFacts with terms := ⟨.yes, .no⟩ }),
    exampleCase "G-remote-qualified" "Die veröffentlichte und bereitgehaltene Fassung regelt eine unmittelbar und in einem Mal per Fernkommunikation während einer Telekommunikationsdienstleistung erbrachte Informationsdienstleistung. Vorabzugang wäre unverhältnismäßig schwierig." (remote remoteFacts),
    exampleCase "G-remote-several-operations" "Die Dienstleistung wird zeitlich verteilt in mehreren Vorgängen erbracht." (remote { remoteFacts with suppliedInOneOperation := .no }),
    exampleCase "G-remote-after-connection" "Die Dienstleistung wird erst nach Ende der Telekommunikationsdienstleistung erbracht." (remote { remoteFacts with duringTelecommunicationsService := .no }),
    exampleCase "G-remote-easy-prior-access" "Die AGB lassen sich ohne unverhältnismäßige Schwierigkeiten vor Vertragsschluss zugänglich machen." (remote { remoteFacts with disproportionateDifficultyBeforeContract := .no }),
    exampleCase "G-remote-unpublished" "AGB werden in den Geschäftsstellen bereitgehalten, sind aber im Amtsblatt der Bundesnetzagentur nicht veröffentlicht." (remote { remoteFacts with terms := ⟨.no, .yes⟩ }),
    exampleCase "G-fund-approved" "A nimmt die genehmigten Anlagebedingungen der Kapitalverwaltungsgesellschaft an." (fund .yes),
    exampleCase "G-fund-no-approval" "Anlagebedingungen der Kapitalverwaltungsgesellschaft sind ausdrücklich ungenehmigt." (fund .no),
    exampleCase "G-fund-approval-open" "Ob die Anlagebedingungen genehmigt wurden, ist offen." (fund .unknown),
    exampleCase "G-individual-priority" "Eine wirksame Individualabrede regelt dieselbe Rechtsfrage anders als die einbezogene AGB-Klausel." individualPriority,
    exampleCase "G-individual-other-issue" "Die Individualabrede regelt eine andere Frage als die AGB-Klausel." individualOtherIssue,
    exampleCase "G-individual-future" "Bei Bezugspunkt t=10 enthält die Chronik eine erst bei t=15 geschlossene Individualabrede." individualFuture,
    exampleCase "G-surprise" "Die Bestimmung im grundsätzlich einbezogenen Klauselwerk ist auf Grund der Umstände ungewöhnlich. A brauchte damit nicht zu rechnen." surprising,
    exampleCase "G-unusual-expected" "Die Bestimmung ist ungewöhnlich. A musste nach dem konkreten Hinweis aber mit ihr rechnen." unusualButExpected,
    exampleCase "G-surprise-open" "Die Bestimmung ist ungewöhnlich. Ob A damit rechnen musste, bleibt offen." surpriseOpen,
    exampleCase "G-ambiguous" "Nach gewöhnlicher Auslegung bleiben zwei ernsthafte Lesarten. Die erste ist für V in der konkreten Rechtsfrage nachteiliger." ambiguity,
    exampleCase "G-ambiguity-resolved" "Die herangezogenen Auslegungsmittel lassen keine rechtlich relevanten Zweifel zurück." ambiguityResolved,
    exampleCase "G-ambiguity-comparison-open" "Zwei Lesarten bleiben möglich. Der Vergleich ihrer Folgen für V ist ungeklärt." ambiguityOpen,
    exampleCase "G-ambiguity-with-individual" "Eine wirksame Individualabrede regelt die Frage, zu der zwei Lesarten der AGB-Bestimmung möglich sind." ambiguityWithIndividual,
    exampleCase "G-content-invalid" "Die bezeichnete einbezogene Klausel ist nach gesonderter Inhaltskontrolle unwirksam. Für den ausgefallenen Inhalt greift § 271 Abs. 1 ein. Der übrige Vertrag bleibt nach Würdigung zumutbar." invalidContent,
    exampleCase "G-invalid-part" "Der externe Befund betrifft allein den selbständig abtrennbaren Teil T der Klausel. Die gesetzliche Ersatzregel ist für diesen Umfang belegt." invalidPart,
    exampleCase "G-inseparable-part" "Ein ausgewählter Bestandteil lässt sich rechtlich und inhaltlich nicht eigenständig abtrennen." inseparablePart
      ["Die Unwirksamkeit und ihre Folgen für die gesamte Klausel erfordern eine Prüfung dieses größeren Umfangs."],
    exampleCase "G-content-open" "Ob die einbezogene Klausel nach der einschlägigen Inhaltskontrolle unwirksam ist, bleibt offen." contentOpen,
    exampleCase "G-control-reading-open" "Ein externer Unwirksamkeitsbefund liegt vor; seine Zuordnung zur maßgeblichen Lesart ist ungeklärt." wrongReading,
    exampleCase "G-statute-identity-open" "Ein Klauselausfall und eine gesetzlich zu schließende Lücke sind festgestellt. Die konkrete Füllungsnorm und die anschließende Härtebewertung sind offen." statuteUnknown,
    exampleCase "G-hardship" "Auch nach Berücksichtigung des gesetzlichen Inhalts ist das Festhalten am Vertrag für eine Partei unzumutbar." hardship,
    exampleCase "G-hardship-open" "Die gesetzliche Änderung wurde berücksichtigt. Ob eine unzumutbare Härte verbleibt, ist offen." hardshipOpen,
    exampleCase "G-hardship-old-text-only" "Eine Unzumutbarkeit ist nur für den vorherigen Inhalt bewertet. Der gesetzlich geänderte Inhalt bleibt noch zu würdigen." hardshipOnlyOldText,
    exampleCase "G-circumvention" "Eine anders gestaltete, wirtschaftlich gleichwirkende Einmalabrede umgeht laut Fallprüfung den Einbeziehungsschutz und die Rechtsfolgen des Klauselausfalls. A hat nicht eingewilligt." evasion,
    exampleCase "G-circumvention-open" "Die andere Gestaltung ist beschrieben. Ob sie den AGB-Schutz rechtlich umgeht, bleibt offen." evasionOpen,
    exampleCase "G-circumvention-limited" "Die Umgehungsprüfung weist nur den Bereich der Rechtsfolgen aus. Für diese anders gestaltete Klausel ist zuvor kein einschlägiger Einbeziehungsweg festgestellt." evasionOnlyInertConsequences,
    exampleCase "G-consumer-single-use" "Bei der vorformulierten Verbrauchereinmalbedingung sind § 310 Abs. 3 Nr. 2 und die Einbeziehung gesondert festgestellt. Eine mögliche Überraschung und Auslegungszweifel werden getrennt geprüft." oneUseConsumer,
    exampleCase "G-external-incorporation-open" "Für dieses Geschäft im Unternehmerverkehr gelten die Einbeziehungsanforderungen nach § 305 Abs. 2 und 3 nicht. Die Einbeziehung im einschlägigen Regime ist offen." externalOpen,
    exampleCase "G-external-incorporation" "Die Bedingungen sind im Unternehmerverkehr nach dem dafür einschlägigen Regime wirksam einbezogen." externalAccepted,
    exampleCase "G-section-exclusion" "Der konkrete Vertrag gehört zu einem ausgenommenen gesellschaftsrechtlichen Sachbereich nach gesonderter Prüfung von § 310 Abs. 4." sectionExcluded ] }

end GermanLegalLean.BGB.StandardTerms
