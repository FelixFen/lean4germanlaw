import GermanLegalLean.Statutes.BGB.DigitalProductScope

namespace GermanLegalLean.BGB.DigitalProductConformity

open DigitalProductScope (Duty UnitRef Delivery)

abbrev SupplyContext := DigitalProductScope.Context
open PerformanceBreach (Occurrence Record LastAllowed)

abbrev dutyId := "bgb.327d.1.conforming-digital-provision"
abbrev cumulativeId := "bgb.327e.1.1.cumulative-conformity"
abbrev referenceTimeId := "bgb.327e.1.2.time-of-provision"
abbrev continuousId := "bgb.327e.1.3.full-agreed-period"
abbrev subjectiveId := "bgb.327e.2.1.1.a.agreed-quality"
abbrev contractedUseId := "bgb.327e.2.1.1.b.contracted-purpose"
abbrev agreedSupportId := "bgb.327e.2.1.2.agreed-accessories-instructions-support"
abbrev agreedUpdateId := "bgb.327e.2.1.3.contracted-updates"
abbrev functionalityId := "bgb.327e.2.2.functionality-definition"
abbrev compatibilityId := "bgb.327e.2.3.compatibility-definition"
abbrev interoperabilityId := "bgb.327e.2.4.interoperability-definition"
abbrev ordinaryUseId := "bgb.327e.3.1.1.ordinary-purpose"
abbrev expectedQualityId := "bgb.327e.3.1.2.customary-and-expected-quality"
abbrev previewId := "bgb.327e.3.1.3.previous-preview-or-trial"
abbrev expectedSupportId := "bgb.327e.3.1.4.expected-accessories-and-instructions"
abbrev updatesId := "bgb.327e.3.1.5.update-and-information-conformity"
abbrev latestId := "bgb.327e.3.1.6.latest-version-at-conclusion"
abbrev statementId := "bgb.327e.3.2.public-statement"
abbrev statementUnknownId := "bgb.327e.3.3.unaware-and-unable-to-know"
abbrev statementCorrectedId := "bgb.327e.3.3.equivalent-correction-at-conclusion"
abbrev statementUninfluentialId := "bgb.327e.3.3.could-not-influence-purchase"
abbrev properIntegrationId := "bgb.327e.4.1.1.proper-integration"
abbrev independentIntegrationId := "bgb.327e.4.1.2.improper-integration-not-caused-by-trader"
abbrev integrationId := "bgb.327e.4.2.integration-definition"
abbrev environmentId := "bgb.327e.4.3.digital-environment-definition"
abbrev wrongProductId := "bgb.327e.5.1.different-product-is-defect"
abbrev updateDutyId := "bgb.327f.1.1.required-update-and-information"
abbrev securityId := "bgb.327f.1.2.security-updates"
abbrev continuousUpdatesId := "bgb.327f.1.3.1.continuous-update-period"
abbrev expectedUpdatesId := "bgb.327f.1.3.2.reasonable-update-period"
abbrev liabilityId := "bgb.327f.2.1.installation-exception"
abbrev warnedId := "bgb.327f.2.1.1.warning-of-update-and-consequences"
abbrev noInstructionCauseId := "bgb.327f.2.1.2.not-caused-by-faulty-instructions"
abbrev thirdPartyId := "bgb.327g.1.third-party-rights"
abbrev allowedDeviationId := "bgb.327h.1.selected-requirements"
abbrev priorInformationId := "bgb.327h.1.specific-prior-information"
abbrev particularAgreementId := "bgb.327h.1.express-and-separate-agreement"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def unresolved (source label : String) : Guard := fact source label .unknown

private def verifiedComplete (source label : String) (evidence : Evidence) : Guard :=
  fact source label (if evidence == .no then .unknown else evidence)

structure Interval where
  starts : Tick
  endsBefore : Tick
  deriving BEq, Repr

def Interval.wellFormed (p : Interval) : Bool := p.starts < p.endsBefore

def Interval.contains (p : Interval) (t : Tick) : Bool := p.starts ≤ t && t < p.endsBefore

def Interval.intersects (p q : Interval) : Bool := p.starts < q.endsBefore && q.starts < p.endsBefore

def Interval.observedPart (p : Interval) (asOf : Tick) : Interval := ⟨p.starts, min p.endsBefore (asOf + 1)⟩

inductive SubjectiveAspect where
  | quantity | functionality | compatibility | interoperability | other
  deriving BEq, Repr

def SubjectiveAspect.label : SubjectiveAspect → String
  | .quantity => "vereinbarte Menge"
  | .functionality => "vereinbarte Funktionalität"
  | .compatibility => "vereinbarte Kompatibilität"
  | .interoperability => "vereinbarte Interoperabilität"
  | .other => "übrige vereinbarte Beschaffenheit"

inductive ObjectiveAspect where
  | quantity | functionality | compatibility | accessibility | continuity | safety | other
  deriving BEq, Repr

def ObjectiveAspect.label : ObjectiveAspect → String
  | .quantity => "übliche und erwartbare Menge"
  | .functionality => "übliche und erwartbare Funktionalität"
  | .compatibility => "übliche und erwartbare Kompatibilität"
  | .accessibility => "übliche und erwartbare Zugänglichkeit"
  | .continuity => "übliche und erwartbare Kontinuität"
  | .safety => "übliche und erwartbare Sicherheit"
  | .other => "übrige übliche und erwartbare Beschaffenheit"

inductive Requirement where
  | agreedQuality (aspect : SubjectiveAspect) | contractualPurpose | agreedEquipment | agreedInstructions | agreedSupport
  | contractedUpdates | ordinaryUse | expectedQuality (aspect : ObjectiveAspect) | preview (id : String)
  | expectedEquipment | expectedInstructions | latestVersion | publicStatement (id : String)
  | updateProvision (id : String) | updateInformation (id : String) | integration | thirdPartyUse (id : String)
  deriving BEq, Repr

def Requirement.source : Requirement → String
  | .agreedQuality _ => subjectiveId | .contractualPurpose => contractedUseId
  | .agreedEquipment | .agreedInstructions | .agreedSupport => agreedSupportId
  | .contractedUpdates => agreedUpdateId | .ordinaryUse => ordinaryUseId | .expectedQuality _ => expectedQualityId
  | .preview _ => previewId | .expectedEquipment | .expectedInstructions => expectedSupportId
  | .latestVersion => latestId | .publicStatement _ => statementId | .integration => integrationId
  | .updateProvision _ | .updateInformation _ => updateDutyId | .thirdPartyUse _ => thirdPartyId

def Requirement.canDeviate : Requirement → Bool
  | .ordinaryUse | .expectedQuality _ | .preview _ | .expectedEquipment | .expectedInstructions
  | .publicStatement _ | .updateProvision _ | .updateInformation _ | .thirdPartyUse _ => true
  | _ => false

def Requirement.label : Requirement → String
  | .agreedQuality aspect => aspect.label
  | .contractualPurpose => "nach Vertrag vorausgesetzte Verwendung"
  | .agreedEquipment => "vertraglich vereinbartes Zubehör"
  | .agreedInstructions => "vertraglich vereinbarte Anleitungen"
  | .agreedSupport => "vertraglich vereinbarter Kundendienst"
  | .contractedUpdates => "vereinbarte Aktualisierungen im vertraglichen Zeitraum"
  | .ordinaryUse => "gewöhnliche Verwendung"
  | .expectedQuality aspect => aspect.label
  | .preview id => "Beschaffenheit der Testversion oder Voranzeige " ++ id
  | .expectedEquipment => "erwartbares Zubehör"
  | .expectedInstructions => "erwartbare Anleitung"
  | .latestVersion => "bei Vertragsschluss neueste verfügbare Version"
  | .publicStatement id => "qualifizierte öffentliche Äußerung " ++ id
  | .updateProvision id => "geschuldete Bereitstellung der Aktualisierung " ++ id
  | .updateInformation id => "Information über die Aktualisierung " ++ id
  | .integration => "Integration in die digitale Umgebung des Verbrauchers"
  | .thirdPartyUse id => "Nutzung ohne Verletzung von Rechten Dritter " ++ id

structure Measure where
  feature : Option String := none
  applicable : Evidence := .unknown
  met : Evidence := .unknown
  deriving Repr

def Measure.satisfied (assessment : Measure) (requirement : Requirement) : Guard :=
  let relevant := fact requirement.source ("Konkrete Anforderung für " ++ requirement.label) assessment.applicable
  .any [.deny relevant, .all [relevant, fact requirement.source ("Bewertete Leistung entspricht " ++ requirement.label) assessment.met]]

structure RequirementCheck where
  requirement : Requirement
  feature : Option String
  satisfied : Guard
  deriving Repr

def Measure.check (assessment : Measure) (requirement : Requirement) : RequirementCheck :=
  ⟨requirement, assessment.feature, assessment.satisfied requirement⟩

structure SubjectiveAssessment where
  quantity : Measure := {}
  functionality : Measure := {}
  compatibility : Measure := {}
  interoperability : Measure := {}
  otherAgreedQuality : Measure := {}
  contractualPurpose : Measure := {}
  equipment : Measure := {}
  instructions : Measure := {}
  support : Measure := {}
  contractedUpdates : Measure := {}
  deriving Repr

def SubjectiveAssessment.requirements (f : SubjectiveAssessment) : List RequirementCheck :=
  [f.quantity.check (.agreedQuality .quantity), f.functionality.check (.agreedQuality .functionality),
   f.compatibility.check (.agreedQuality .compatibility), f.interoperability.check (.agreedQuality .interoperability),
   f.otherAgreedQuality.check (.agreedQuality .other), f.contractualPurpose.check .contractualPurpose,
   f.equipment.check .agreedEquipment, f.instructions.check .agreedInstructions,
   f.support.check .agreedSupport, f.contractedUpdates.check .contractedUpdates]

structure ObjectiveAssessment where
  ordinaryUse : Evidence := .unknown
  particularOrdinaryUse : Option String := none
  quantity : Measure := {}
  functionality : Measure := {}
  compatibility : Measure := {}
  accessibility : Measure := {}
  continuity : Measure := {}
  safety : Measure := {}
  otherExpectedQuality : Measure := {}
  equipment : Measure := {}
  instructions : Measure := {}
  deriving Repr

def ObjectiveAssessment.requirements (f : ObjectiveAssessment) : List RequirementCheck :=
  [⟨.ordinaryUse, f.particularOrdinaryUse, fact ordinaryUseId "Eignung für gewöhnliche Verwendung ist rechtlich-technisch festgestellt" f.ordinaryUse⟩,
   f.quantity.check (.expectedQuality .quantity), f.functionality.check (.expectedQuality .functionality),
   f.compatibility.check (.expectedQuality .compatibility), f.accessibility.check (.expectedQuality .accessibility),
   f.continuity.check (.expectedQuality .continuity), f.safety.check (.expectedQuality .safety),
   f.otherExpectedQuality.check (.expectedQuality .other),
   f.equipment.check .expectedEquipment, f.instructions.check .expectedInstructions]

inductive EnvironmentKind where
  | hardware | software | connection
  deriving BEq, Repr

structure EnvironmentComponent where
  id : String
  kind : EnvironmentKind
  consumerUsesForAccessOrUse : Evidence := .unknown
  deriving Repr

def EnvironmentComponent.belongs (f : EnvironmentComponent) : Guard :=
  .all [.check "Hardware, Software oder Netzverbindung ist bestimmt" !f.id.isEmpty,
    fact environmentId s!"Verbraucher verwendet diese Komponente {f.id} für Zugang oder Nutzung" f.consumerUsesForAccessOrUse]

structure Capability where
  fulfillsPurposeWithFunctions : Evidence := .unknown
  environment : EnvironmentComponent
  ordinarilyUsedForProductsOfThisKind : Evidence := .unknown
  worksWithEnvironment : Evidence := .unknown
  worksWithoutConversion : Evidence := .unknown
  deriving Repr

def Capability.functionality (f : Capability) : Guard :=
  fact functionalityId "Funktionen erfüllen den Zweck des Digitalprodukts" f.fulfillsPurposeWithFunctions

def Capability.compatibility (f : Capability) : Guard :=
  .all [.check "Kompatibilitätsprüfung betrifft bezeichnete Hardware oder Software" (!f.environment.id.isEmpty && f.environment.kind != .connection),
    fact compatibilityId "Hardware oder Software ist für Digitalprodukte derselben Art üblich" f.ordinarilyUsedForProductsOfThisKind,
    fact compatibilityId "Produkt funktioniert mit dieser Hardware oder Software" f.worksWithEnvironment,
    fact compatibilityId "Funktion ist ohne erforderliche Konvertierung gegeben" f.worksWithoutConversion]

def Capability.interoperability (f : Capability) : Guard :=
  .all [.check "Interoperabilitätsprüfung betrifft bezeichnete Hardware oder Software" (!f.environment.id.isEmpty && f.environment.kind != .connection),
    absent interoperabilityId "Gerade diese Hardware oder Software wird gewöhnlich für Produkte derselben Art genutzt" f.ordinarilyUsedForProductsOfThisKind,
    fact interoperabilityId "Produkt funktioniert mit dieser anderen Hardware oder Software" f.worksWithEnvironment]

structure FeatureNotice where
  notice : Occurrence
  consumerDeclaration : Occurrence
  agreement : Occurrence
  unit : UnitRef
  requirement : Requirement
  feature : String
  specificallyInformedOfNamedDeviation : Evidence := .unknown
  agreedAsPartOfThisContract : Evidence := .unknown
  agreedExpressly : Evidence := .unknown
  separatelyAgreed : Evidence := .unknown
  deliveredWithinAgreedDeviation : Evidence := .unknown
  deriving Repr

def FeatureNotice.permitted (f : FeatureNotice) (c : SupplyContext) (unit : UnitRef) (requirement : Requirement) : Guard :=
  .all [.check "§ 327h nennt die betroffene Anforderung" requirement.canDeviate,
    .check "Information und Abrede sind genau dieser Einzelpflicht und dem vorgesehenen Merkmal zugeordnet"
      (unit == f.unit && requirement == f.requirement && !f.feature.isEmpty),
    f.notice.observed c.asOf "Besondere Information an den Verbraucher" [priorInformationId],
    f.consumerDeclaration.observed c.asOf "Vertragserklärung des Verbrauchers" [priorInformationId],
    .check "Besondere Information ging der Abgabe der Verbraucher-Vertragserklärung voraus"
      (f.notice.atTime < f.consumerDeclaration.atTime && f.consumerDeclaration.atTime ≤ c.contract.atTime),
    fact priorInformationId "Die konkrete Abweichung vom bezeichneten Merkmal wurde eigens mitgeteilt"
      f.specificallyInformedOfNamedDeviation,
    f.agreement.observed c.asOf "Vertragliche Abrede" [particularAgreementId],
    .check "Gesonderte Vereinbarung ist nach dem besonderen Hinweis bis zum Vertragsschluss festgestellt"
      (f.notice.atTime < f.agreement.atTime && f.agreement.atTime ≤ c.contract.atTime),
    fact particularAgreementId "Bezeichnete Abweichung ist gerade in diesem Vertrag vereinbart" f.agreedAsPartOfThisContract,
    fact particularAgreementId "Abweichung ist ausdrücklich vereinbart" f.agreedExpressly,
    fact particularAgreementId "Abweichung ist gesondert vereinbart" f.separatelyAgreed]

def FeatureNotice.compliesWithinDeviation (f : FeatureNotice) (c : SupplyContext) (unit : UnitRef) (entry : RequirementCheck) : Guard :=
  .all [f.permitted c unit entry.requirement,
    match entry.feature with
    | some expected => .check "Bewertetes Merkmal und das Merkmal der Abrede sind exakt identisch" (expected == f.feature)
    | none => unresolved allowedDeviationId "Bewertetes Merkmal ist identifiziert und in der Abweichung genannt",
    fact particularAgreementId "Konkrete Bereitstellung hält die gegenständlichen Grenzen der vereinbarten Abweichung ein" f.deliveredWithinAgreedDeviation]

inductive PreviewKind where
  | testVersion | preview
  deriving Repr

def PreviewKind.label : PreviewKind → String
  | .testVersion => "Testversion"
  | .preview => "Voranzeige"

structure PreviewAssessment where
  id : String
  feature : Option String := none
  kind : PreviewKind
  availableToConsumer : Occurrence
  providedByTraderForThisProduct : Evidence := .unknown
  actualMatchesDisplayedFeature : Evidence := .unknown
  deriving Repr

def PreviewAssessment.relevant (f : PreviewAssessment) (c : SupplyContext) : Guard :=
  .all [.check "Testversion oder Voranzeige identifiziert" !f.id.isEmpty,
    f.availableToConsumer.observed c.asOf f.kind.label [previewId],
    .check "Die Testversion oder Voranzeige wurde vor Vertragsschluss zur Verfügung gestellt"
      (f.availableToConsumer.atTime < c.contract.atTime),
    fact previewId "Unternehmer stellte gerade diesem Verbraucher die Version oder Voranzeige für das geprüfte Produkt zur Verfügung"
      f.providedByTraderForThisProduct]

def PreviewAssessment.check (f : PreviewAssessment) (c : SupplyContext) : RequirementCheck :=
  ⟨.preview f.id, f.feature,
    .any [.deny (f.relevant c), .all [f.relevant c,
      fact previewId "Das bereitgestellte Produkt entspricht dem in der Testversion oder Voranzeige enthaltenen Merkmal"
        f.actualMatchesDisplayedFeature]]⟩

structure VersionAlternative where
  anotherVersionId : String
  validDifferentVersionAgreed : Evidence := .unknown
  deriving Repr

def VersionAlternative.agreed (alt : VersionAlternative) : Guard :=
  .all [.check "Rechtlich vereinbarte andere Version ist bestimmt" !alt.anotherVersionId.isEmpty,
    fact latestId "Die Parteiabrede bestimmt rechtlich die andere Version für diesen Vertrag" alt.validDifferentVersionAgreed]

structure VersionAssessment where
  catalogueAsOf : Option Tick := none
  latestAvailableInCatalogue : Option String := none
  catalogueReliablyDeterminesLatest : Evidence := .unknown
  actuallySuppliedVersion : Option String := none
  alternative : Record VersionAlternative := {}
  deriving Repr

def VersionAssessment.latest (f : VersionAssessment) (c : SupplyContext) : Guard :=
  .all [fact latestId "Das Quellenverzeichnis bestimmt die letzte verfügbare Version rechtlich-technisch zuverlässig"
      f.catalogueReliablyDeterminesLatest,
    match f.catalogueAsOf, f.latestAvailableInCatalogue, f.actuallySuppliedVersion with
    | some dated, some newest, some actual =>
        if dated == c.contract.atTime && !actual.isEmpty && !newest.isEmpty then
          .check s!"Bereitgestellte Version {actual} entspricht der neuesten verfügbaren Version {newest}" (actual == newest)
        else unresolved latestId "Vergleichbare und auf Vertragsschluss bezogene Versionsfeststellungen"
    | _, _, _ => unresolved latestId "Neueste verfügbare Version am Vertragsschluss und tatsächlich bereitgestellte Version sind bezeichnet"]

def VersionAssessment.differentlyAgreed (f : VersionAssessment) : Guard :=
  f.alternative.guard "Einschlägige Abrede einer anderen Version" [latestId] VersionAlternative.agreed

def VersionAssessment.check (f : VersionAssessment) (c : SupplyContext) : RequirementCheck :=
  ⟨.latestVersion, none,
    .any [f.differentlyAgreed, f.latest c]⟩

def VersionAssessment.agreedVersionCheck (f : VersionAssessment) : RequirementCheck :=
  ⟨.agreedQuality .other, none,
    .any [.deny f.differentlyAgreed,
      match f.alternative.selected, f.actuallySuppliedVersion with
      | some alt, some supplied => .all [alt.agreed,
          .check s!"Bereitgestellte Version {supplied} entspricht stattdessen der vereinbarten Version {alt.anotherVersionId}"
            (alt.anotherVersionId == supplied)]
      | _, _ => unresolved subjectiveId "Vertraglich anderweitig bestimmte und tatsächlich bereitgestellte Version"]⟩

inductive StatementOrigin where
  | trader | earlierSupplyChain (party : String)
  | onBehalfOfTrader (party : String) (authorized : Evidence)
  | onBehalfOfEarlierParty (party : String) (earlierParty : String) (authorized : Evidence)
  | other | unknown | disputed
  deriving Repr

def StatementOrigin.qualified : StatementOrigin → Guard
  | .trader => fact statementId "Öffentliche Äußerung stammt vom Unternehmer" .yes
  | .earlierSupplyChain party => .check "Öffentlich äußernder Beteiligter eines vorhergehenden Glieds ist identifiziert" !party.isEmpty
  | .onBehalfOfTrader party authorized => .all [.check "Für den Unternehmer äußernde Person ist identifiziert" !party.isEmpty,
      fact statementId "Öffentliche Äußerung erfolgte im Auftrag des Unternehmers" authorized]
  | .onBehalfOfEarlierParty party earlier authorized => .all [
      .check "Handelnde Person und Auftraggeber aus der früheren Vertriebskette sind identifiziert" (!party.isEmpty && !earlier.isEmpty),
      fact statementId "Öffentliche Äußerung erfolgte im Auftrag eines früheren Kettenglieds" authorized]
  | .other => .bottom
  | .unknown => unresolved statementId "Öffentlich äußernde Person ist Unternehmer, Teil der früheren Vertriebskette oder in deren Auftrag tätig"
  | .disputed => fact statementId "Zurechnung der öffentlichen Äußerung ist widersprüchlich" .disputed

structure Correction where
  publicCorrection : Occurrence
  correctsThisStatement : Evidence := .unknown
  sameOrEquivalentManner : Evidence := .unknown
  deriving Repr

def Correction.qualifies (f : Correction) (origin : Occurrence) (c : SupplyContext) : Guard :=
  .all [f.publicCorrection.observed c.asOf "Berichtigung" [statementCorrectedId],
    .check "Berichtigung ist zeitlich der Äußerung und dem Vertragsschluss zugeordnet"
      (origin.atTime ≤ f.publicCorrection.atTime && f.publicCorrection.atTime ≤ c.contract.atTime),
    fact statementCorrectedId "Öffentliche Berichtigung betrifft genau die bewertete Äußerung" f.correctsThisStatement,
    fact statementCorrectedId "Berichtigung geschah in derselben oder gleichwertiger Weise" f.sameOrEquivalentManner]

structure PublicExpectation where
  id : String
  feature : Option String := none
  publication : Occurrence
  origin : StatementOrigin := .unknown
  publicAndConcernsProduct : Evidence := .unknown
  consumerMayExpectStatedFeature : Evidence := .unknown
  traderActuallyKnew : Evidence := .unknown
  traderCouldKnow : Evidence := .unknown
  correction : Record Correction := {}
  couldInfluencePurchase : Evidence := .unknown
  actualSatisfiesThisExpectation : Evidence := .unknown
  deriving Repr

def PublicExpectation.baseline (f : PublicExpectation) (c : SupplyContext) : Guard :=
  .all [.check "Äußerung und maßgebliche Produktenserwartung sind bestimmt" !f.id.isEmpty,
    f.publication.observed c.asOf "Öffentliche Äußerung" [statementId],
    .check "Vertragsschlussbezogene Äußerung war bis zum Vertragsschluss verfügbar" (f.publication.atTime ≤ c.contract.atTime),
    f.origin.qualified,
    fact statementId "Äußerung ist öffentlich und bezieht sich auf das bezeichnete Produkt" f.publicAndConcernsProduct,
    fact statementId "Verbraucher durfte dieses Merkmal aufgrund der Äußerung erwarten" f.consumerMayExpectStatedFeature]

def PublicExpectation.unawareException (f : PublicExpectation) : Guard :=
  .all [absent statementUnknownId "Unternehmer kannte diese Äußerung" f.traderActuallyKnew,
    absent statementUnknownId "Unternehmer konnte diese Äußerung kennen" f.traderCouldKnow]

def PublicExpectation.correctedException (f : PublicExpectation) (c : SupplyContext) : Guard :=
  f.correction.guard "Gleichwertige Berichtigung gerade dieser öffentlichen Äußerung" [statementCorrectedId]
    (fun correction => correction.qualifies f.publication c)

def PublicExpectation.noInfluenceException (f : PublicExpectation) : Guard :=
  absent statementUninfluentialId "Äußerung konnte die Erwerbsentscheidung beeinflussen" f.couldInfluencePurchase

def PublicExpectation.applies (f : PublicExpectation) (c : SupplyContext) : Guard :=
  .all [f.baseline c, .deny (.any [f.unawareException, f.correctedException c, f.noInfluenceException])]

def PublicExpectation.check (f : PublicExpectation) (c : SupplyContext) : RequirementCheck :=
  ⟨.publicStatement f.id, f.feature,
    .any [.deny (f.applies c), .all [f.applies c,
      fact statementId "Beschaffenheit entspricht der begründeten Erwartung aus dieser Äußerung" f.actualSatisfiesThisExpectation]]⟩

structure IntegrationAssessment where
  integrationRequired : Evidence := .unknown
  component : Option EnvironmentComponent := none
  connectionOrEmbeddingForConformingUse : Evidence := .unknown
  actuallyIntegrated : Evidence := .unknown
  properlyPerformed : Evidence := .unknown
  causalImproperIntegrationByTrader : Evidence := .unknown
  causalDefectInTraderInstructions : Evidence := .unknown
  deriving Repr

def IntegrationAssessment.definition (f : IntegrationAssessment) : Guard :=
  .all [match f.component with
    | some component => component.belongs
    | none => unresolved environmentId "Einbezogene Komponente der tatsächlichen digitalen Umgebung",
    fact integrationId "Digitalprodukt wird zum untertitelgemäßen Gebrauch mit dieser Komponente verbunden oder eingebunden"
      f.connectionOrEmbeddingForConformingUse]

def IntegrationAssessment.performed (f : IntegrationAssessment) : Guard :=
  .all [fact integrationId "Integration ist für den bezeichneten Gebrauch durchzuführen" f.integrationRequired,
    f.definition, fact integrationId "Integration ist durchgeführt" f.actuallyIntegrated]

def IntegrationAssessment.proper (f : IntegrationAssessment) : Guard :=
  .all [f.performed, fact properIntegrationId "Integration wurde sachgemäß durchgeführt" f.properlyPerformed]

def IntegrationAssessment.independentImproper (f : IntegrationAssessment) : Guard :=
  .all [f.performed, absent independentIntegrationId "Integration wurde sachgemäß durchgeführt" f.properlyPerformed,
    absent independentIntegrationId "Unsachgemäße Integration beruht auf einer unsachgemäßen Integration durch den Unternehmer"
      f.causalImproperIntegrationByTrader,
    absent independentIntegrationId "Unsachgemäße Integration beruht auf einem Mangel der durch den Unternehmer bereitgestellten Anleitung"
      f.causalDefectInTraderInstructions]

def IntegrationAssessment.check (f : IntegrationAssessment) : RequirementCheck :=
  ⟨.integration, none, .any [absent integrationId "Integration ist erforderlich" f.integrationRequired,
    if f.actuallyIntegrated == .yes then .any [f.proper, f.independentImproper]
    else unresolved integrationId "Erforderliche, ausgeführte Integration ist für die Bewertung dieser Vorschrift festgestellt"]⟩

structure ThirdPartyUse where
  id : String
  feature : Option String := none
  fallsUnderSubjectiveUse : Evidence := .unknown
  fallsUnderObjectiveUse : Evidence := .unknown
  wouldInfringeThirdPartyRight : Evidence := .unknown
  deriving Repr

def ThirdPartyUse.check (f : ThirdPartyUse) : RequirementCheck :=
  let qualifying := Guard.all [.check "Nutzungsart ist bestimmt" !f.id.isEmpty,
    .any [fact thirdPartyId "Nutzung fällt unter die subjektiven Anforderungen des Vertrags" f.fallsUnderSubjectiveUse,
      fact thirdPartyId "Nutzung fällt unter die objektiven Anforderungen" f.fallsUnderObjectiveUse]]
  ⟨.thirdPartyUse f.id, f.feature,
    .any [.deny qualifying, .all [qualifying,
      absent thirdPartyId "Diese subjektiv oder objektiv geschuldete Nutzung würde Rechte Dritter verletzen" f.wouldInfringeThirdPartyRight]]⟩

inductive ProvisionPoint where
  | digital (event : Delivery) (legallyRelevantProvision : Evidence)
  | physical (handover : Occurrence) (deliveredThisCarrier : Evidence)
  | absent | unknown | disputed
  deriving Repr

def ProvisionPoint.time : ProvisionPoint → Option Tick
  | .digital event _ => some event.event.atTime
  | .physical handover _ => some handover.atTime
  | _ => none

def ProvisionPoint.legal (f : ProvisionPoint) (c : SupplyContext) (duty : Duty) : Guard :=
  match f with
  | .digital event supplied => .all [c.deliveryScope, event.provision c duty c.asOf, event.quantity.precludesTotalOmission,
      fact referenceTimeId "Rechtlich maßgebliche Bereitstellung im Sinne des § 327b ist zeitlich bestimmt" supplied]
  | .physical handover delivered => .all [c.carrier,
      handover.observed c.asOf "Rechtlich maßgebliche Übergabe des körperlichen Datenträgers" [referenceTimeId],
      .check "Übergabe liegt bei oder nach Vertragsschluss" (c.contract.atTime ≤ handover.atTime),
      fact referenceTimeId "Körperlicher Träger wurde für die bezeichnete Pflicht rechtlich bereitgestellt" delivered]
  | .absent => .bottom
  | .unknown => unresolved referenceTimeId "Rechtlich maßgeblicher Zeitpunkt der Bereitstellung"
  | .disputed => fact referenceTimeId "Rechtlich maßgebliche Bereitstellung ist widersprüchlich" .disputed

inductive ProvisionMode where
  | atPoint (provision : ProvisionPoint)
  | continuous (period : Interval) (settledInThisContract : Evidence)
  | unknown | disputed
  deriving Repr

def ProvisionMode.continuousAgreed (mode : ProvisionMode) (c : SupplyContext) : Guard :=
  match mode with
  | .continuous period agreed => .all [.check "Vereinbarter Bereitstellungszeitraum ist zeitlich bestimmt"
      (period.wellFormed && c.contract.atTime ≤ period.starts),
      fact continuousId "Unternehmer ist im untersuchten Vertrag zur fortlaufenden Bereitstellung für exakt diesen Zeitraum verpflichtet" agreed]
  | .atPoint _ => .bottom
  | .unknown => unresolved continuousId "Rechtlich bindender Zeitraum dauerhafter Bereitstellung"
  | .disputed => fact continuousId "Bereitstellungszeitraum ist widersprüchlich" .disputed

structure WrongDelivery where
  productId : String
  event : Occurrence
  undertaking : UnitRef
  providedForThisDutyAndAttributableToTrader : Evidence := .unknown
  otherDigitalProduct : Evidence := .unknown
  deliveredAsTheContractualProduct : Evidence := .unknown
  deriving Repr

def WrongDelivery.defect (f : WrongDelivery) (c : SupplyContext) (duty : Duty) : Guard :=
  .all [.check "Tatsächlich bereitgestelltes Digitalprodukt ist identifiziert und weicht in seiner Identität vom geschuldeten Produkt ab"
      (!f.productId.isEmpty && f.productId != duty.ref.product && f.undertaking == duty.ref),
    f.event.observed c.asOf "Anderes Digitalprodukt wurde bereitgestellt" [wrongProductId],
    .check "Bereitstellung erfolgte bei oder nach Vertragsschluss" (c.contract.atTime ≤ f.event.atTime),
    fact wrongProductId "Die Bereitstellung ist gerade dieser Pflicht und dem Unternehmer zuzurechnen" f.providedForThisDutyAndAttributableToTrader,
    fact wrongProductId "Rechtlich liegt ein anderes Digitalprodukt vor" f.otherDigitalProduct,
    fact wrongProductId "Dieses andere Produkt wurde anstelle des geschuldeten Produkts bereitgestellt"
      f.deliveredAsTheContractualProduct]

structure UpdateRef where
  unit : UnitRef
  id : String
  deriving BEq, Repr

inductive UpdateKind where
  | security | other
  deriving BEq, Repr

structure ExpectedUpdatePeriod where
  period : Interval
  groundedInNaturePurposeCircumstancesAndContract : Evidence := .unknown
  deriving Repr

def ExpectedUpdatePeriod.applies (f : ExpectedUpdatePeriod) (provision : ProvisionPoint) (c : SupplyContext)
    (duty : Duty) (point : Tick) : Guard :=
  .all [provision.legal c duty, .check s!"Bewertete Aktualisierung fällt bei t={point} in den bezeichneten Zeitraum" (f.period.contains point),
    .check "Erwartbarer Aktualisierungszeitraum ist zeitlich bestimmt" f.period.wellFormed,
    fact expectedUpdatesId "Der Zeitraum folgt aus Art und Zweck des Produkts, Umständen des Einzelfalls und Art des Vertrags"
      f.groundedInNaturePurposeCircumstancesAndContract,
    match provision.time with
    | some delivered => .check "Der erwartbare Zeitraum beginnt bei oder nach der maßgeblichen Bereitstellung" (delivered ≤ f.period.starts)
    | none => unresolved expectedUpdatesId "Anknüpfungszeitpunkt des erwartbaren Zeitraums"]

structure Release where
  update : UpdateRef
  event : Occurrence
  legalAvailabilityForThisConsumer : Evidence := .unknown
  deriving Repr

def Release.by (f : Release) (ref : UpdateRef) (earliest cutoff : Tick) (source : String) : Guard :=
  .all [.check "Bereitstellung ist der betreffenden Aktualisierung und Einzelpflicht zugeordnet" (f.update == ref),
    .check "Maßgebliches Update-Angebot liegt bei oder nach dem zugehörigen Verpflichtungsbeginn" (earliest ≤ f.event.atTime),
    f.event.observed cutoff "Aktualisierung dem Verbraucher bereitgestellt" [source],
    fact source "Konkretes Update rechtlich und praktisch für den Verbraucher verfügbar" f.legalAvailabilityForThisConsumer]

structure UpdateNotice where
  update : UpdateRef
  event : Occurrence
  informedThisConsumerAboutUpdate : Evidence := .unknown
  informedAboutConsequencesOfNotInstalling : Evidence := .unknown
  deriving Repr

def UpdateNotice.by (f : UpdateNotice) (ref : UpdateRef) (earliest cutoff : Tick) (source : String) : Guard :=
  .all [.check "Information ist der betreffenden Aktualisierung und Einzelpflicht zugeordnet" (f.update == ref),
    .check "Maßgebliche Information liegt bei oder nach dem zugehörigen Verpflichtungsbeginn" (earliest ≤ f.event.atTime),
    f.event.observed cutoff "Aktualisierungsinformation an Verbraucher" [source],
    fact source "Verbraucher wurde über diese konkrete Aktualisierung und deren Verfügbarkeit informiert"
      f.informedThisConsumerAboutUpdate]

private def legalDeadline (due : LastAllowed) (earliest : Tick) (source label : String) : Guard :=
  .all [fact source (label ++ " ist rechtlich bestimmt") due.legallyDetermined,
    match due.last with
    | some finish => .check s!"{label} t={finish} liegt nach oder beim zugehörigen Beginn t={earliest}" (earliest ≤ finish)
    | none => unresolved source (label ++ " als Rechtstatsache")]

private def dueRequirement (due : LastAllowed) (earliest cutoff : Tick) (source label : String)
    (fulfilledBy : Tick → Guard) : Guard :=
  match due.last with
  | some finish =>
      if due.legallyDetermined == .yes && earliest ≤ finish then
        .all [legalDeadline due earliest source label,
          .any [.check s!"{label} t={finish} ist zum Bewertungszeitpunkt t={cutoff} noch nicht abgelaufen" (cutoff ≤ finish),
            fulfilledBy finish]]
      else unresolved source (label ++ " benötigt eine zeitlich passende rechtliche Feststellung")
  | none => unresolved source (label ++ " als Rechtstatsache")

structure PromisedUpdate where
  update : UpdateRef
  obligatedByThisContract : Evidence := .unknown
  contractWindow : Interval
  lastAllowed : LastAllowed := {}
  releases : Record Release := {}
  deriving Repr

def PromisedUpdate.check (f : PromisedUpdate) (c : SupplyContext) (duty : Duty) : RequirementCheck :=
  let obligation := Guard.all [.check "Vereinbartes Update mit Einzelpflicht ist eindeutig zugeordnet"
        (f.update.unit == duty.ref && !f.update.id.isEmpty),
      fact agreedUpdateId "Diese Aktualisierung ist im bezeichneten Vertrag vereinbart" f.obligatedByThisContract]
  ⟨.contractedUpdates, none, .any [.deny obligation, .all [obligation,
    .check "Vertraglicher Aktualisierungszeitraum ist zeitlich bestimmt"
      (f.contractWindow.wellFormed && c.contract.atTime ≤ f.contractWindow.starts),
    (match f.lastAllowed.last with
     | some endAt => .check "Vertragliches Fristende liegt im vertraglichen Aktualisierungszeitraum" (f.contractWindow.contains endAt)
     | none => unresolved agreedUpdateId "Vertragliches Fristende dieses vereinbarten Updates"),
    dueRequirement f.lastAllowed f.contractWindow.starts c.asOf agreedUpdateId "Vertragliche Aktualisierungszeit"
      (fun cutoff => f.releases.guard "Bereitstellung des vertraglich vereinbarten Updates" [agreedUpdateId]
        (fun delivered => delivered.by f.update f.contractWindow.starts cutoff agreedUpdateId))]]⟩

structure StatutoryUpdate where
  update : UpdateRef
  kind : UpdateKind
  feature : Option String := none
  need : Occurrence
  necessaryToMaintainConformity : Evidence := .unknown
  lastProvision : LastAllowed := {}
  lastInformation : LastAllowed := {}
  releases : Record Release := {}
  notices : Record UpdateNotice := {}
  deriving Repr

def StatutoryUpdate.necessary (f : StatutoryUpdate) (c : SupplyContext) (duty : Duty) (mode : ProvisionMode)
    (expected : Option ExpectedUpdatePeriod) : Guard :=
  .all [.check "Aktualisierung ist der beurteilten Einzelpflicht zugeordnet und identifiziert"
      (f.update.unit == duty.ref && !f.update.id.isEmpty),
    f.need.observed c.asOf "Aktualisierungsbedarf" [updateDutyId],
    fact updateDutyId "Die Aktualisierung ist für den Erhalt der Vertragsmäßigkeit erforderlich" f.necessaryToMaintainConformity,
    match mode with
    | .continuous period _ => .all [mode.continuousAgreed c,
        .check "Aktualisierungsbedarf liegt im gesamten vertraglichen Bereitstellungszeitraum" (period.contains f.need.atTime)]
    | .atPoint provision =>
      match expected with
      | some period => period.applies provision c duty f.need.atTime
      | none => unresolved expectedUpdatesId "Erwartbarer Zeitraum bei einmaliger oder einzelner Bereitstellung"
    | .unknown => unresolved updateDutyId "Bereitstellungsmodalität und Aktualisierungszeitraum"
    | .disputed => fact updateDutyId "Für die Aktualisierung maßgebliche Bereitstellungsmodalität ist widersprüchlich" .disputed]

def StatutoryUpdate.providedOnTime (f : StatutoryUpdate) (c : SupplyContext) : Guard :=
  dueRequirement f.lastProvision f.need.atTime c.asOf updateDutyId "Rechtlich bestimmte Zeit zur Bereitstellung"
    (fun cutoff => f.releases.guard "Rechtzeitige Bereitstellung dieser Aktualisierung" [updateDutyId]
      (fun release => release.by f.update f.need.atTime cutoff updateDutyId))

def StatutoryUpdate.informedOnTime (f : StatutoryUpdate) (c : SupplyContext) : Guard :=
  dueRequirement f.lastInformation f.need.atTime c.asOf updateDutyId "Rechtlich bestimmte Zeit zur Information"
    (fun cutoff => f.notices.guard "Rechtzeitige Information über diese Aktualisierung" [updateDutyId]
      (fun notice => notice.by f.update f.need.atTime cutoff updateDutyId))

def StatutoryUpdate.checks (f : StatutoryUpdate) (c : SupplyContext) (duty : Duty) (mode : ProvisionMode)
    (expected : Option ExpectedUpdatePeriod) : List RequirementCheck :=
  let need := f.necessary c duty mode expected
  [⟨.updateProvision f.update.id, f.feature, .any [.deny need, .all [need, f.providedOnTime c]]⟩,
   ⟨.updateInformation f.update.id, f.feature, .any [.deny need, .all [need, f.informedOnTime c]]⟩]

structure Installation where
  update : UpdateRef
  event : Occurrence
  performedProperly : Evidence := .unknown
  deriving Repr

def Installation.inTime (f : Installation) (ref : UpdateRef) (start cutoff : Tick) : Guard :=
  .all [.check "Installation betrifft exakt dieses Update und die digitale Einzelpflicht" (f.update == ref),
    .check "Erfolgreiche Installation ist für den geprüften Fristzeitraum maßgeblich" (start ≤ f.event.atTime),
    f.event.observed cutoff "Installation" [liabilityId],
    fact liabilityId "Verbraucher nahm die für die Aktualisierung notwendigen Schritte sachgemäß vor" f.performedProperly]

structure InstallationAssessment where
  update : UpdateRef
  targetedRequirement : Requirement
  targetedFeature : Option String
  relativeToDefectAt : Tick
  legallyRelevantStart : Tick
  reasonableEnd : LastAllowed := {}
  installation : Record Installation := {}
  defectDueOnlyToMissingUpdate : Evidence := .unknown
  omittedOrIncorrectInstallationCausedByTraderInstructions : Evidence := .unknown
  deriving Repr

def InstallationAssessment.warning (assessment : InstallationAssessment) (update : StatutoryUpdate) : Guard :=
  .all [.check "Unterrichtung und Nichtinstallation betreffen dasselbe Update" (assessment.update == update.update),
    legalDeadline update.lastInformation update.need.atTime warnedId "Gesetzliche Informationszeit dieser Aktualisierung",
    match update.lastInformation.last with
    | some latest => update.notices.guard "Rechtzeitiger Hinweis über diese Aktualisierung und Folgen ihrer Nichtinstallation" [warnedId]
        (fun notice => .all [notice.by update.update update.need.atTime (min latest assessment.legallyRelevantStart) warnedId,
          fact warnedId "Unternehmer hat über die Folgen einer unterlassenen Installation informiert"
            notice.informedAboutConsequencesOfNotInstalling])
    | none => unresolved warnedId "Rechtlich bestimmte Zeit dieser Mitteilung"]

def InstallationAssessment.provision (assessment : InstallationAssessment) (update : StatutoryUpdate) : Guard :=
  .all [.check "Beurteilte Nichtinstallation betrifft die bereitgestellte Aktualisierung" (assessment.update == update.update),
    legalDeadline update.lastProvision update.need.atTime liabilityId "Gesetzliche Bereitstellungszeit dieser Aktualisierung",
    match update.lastProvision.last with
    | some latest => update.releases.guard "Bei Beginn der Installationsfrist bereits bereitgestellte Aktualisierung" [liabilityId]
        (fun release => release.by update.update update.need.atTime (min latest assessment.legallyRelevantStart) liabilityId)
    | none => unresolved liabilityId "Rechtliche Zeit für die Bereitstellung des Updates"]

def InstallationAssessment.deadlinePassed (f : InstallationAssessment) : Guard :=
  f.reasonableEnd.passed f.legallyRelevantStart f.relativeToDefectAt "Angemessene Installationsfrist für diesen Verbraucher" [liabilityId]

def InstallationAssessment.withoutProperInstallation (f : InstallationAssessment) (update : StatutoryUpdate) : Guard :=
  .all [f.deadlinePassed,
    match f.reasonableEnd.last with
    | some last => .deny (f.installation.guard "Fristgemäße sachgemäße Installation" [liabilityId]
        (fun installed => installed.inTime f.update update.need.atTime last))
    | none => unresolved liabilityId "Fristende für sachgemäße Installation"]

structure Snapshot where
  unit : UnitRef
  span : Interval
  representativeForEntireSpan : Evidence := .unknown
  subjective : SubjectiveAssessment := {}
  objective : ObjectiveAssessment := {}
  previews : List PreviewAssessment := []
  previewsComplete : Evidence := .unknown
  version : VersionAssessment := {}
  publicity : List PublicExpectation := []
  publicityComplete : Evidence := .unknown
  integration : IntegrationAssessment := {}
  rights : List ThirdPartyUse := []
  rightsComplete : Evidence := .unknown
  deriving Repr

def Snapshot.identified (s : Snapshot) (unit : UnitRef) : Bool :=
  s.unit == unit && s.span.wellFormed && s.representativeForEntireSpan == .yes

def Snapshot.subjectiveChecks (s : Snapshot) : List RequirementCheck :=
  s.subjective.requirements ++ [s.version.agreedVersionCheck]

def Snapshot.objectiveChecks (s : Snapshot) (c : SupplyContext) : List RequirementCheck :=
  s.objective.requirements ++ [s.version.check c] ++
    s.previews.map (·.check c) ++ s.publicity.map (·.check c)

def Snapshot.inventoryComplete (s : Snapshot) : Guard :=
  .all [verifiedComplete previewId "Alle für diesen Zeitabschnitt einschlägigen Testversionen oder Voranzeigen sind bestimmt" s.previewsComplete,
    verifiedComplete statementId "Alle für diesen Zeitabschnitt einschlägigen öffentlichen Aussagen und ihre Voraussetzungen sind bestimmt"
      s.publicityComplete]

def Snapshot.rightsChecks (s : Snapshot) : List RequirementCheck := s.rights.map ThirdPartyUse.check

private def extendCoverage (frontier : Tick) (segment : Interval) : Tick :=
  if segment.starts ≤ frontier then max frontier segment.endsBefore else frontier

def coversInterval (interval : Interval) (known : List Interval) : Bool :=
  interval.wellFormed && interval.endsBefore ≤ known.foldl extendCoverage interval.starts

def disjointIntervals : List Interval → Bool
  | left :: right :: rest => left.endsBefore ≤ right.starts && disjointIntervals (right :: rest)
  | _ => true

structure Facts where
  context : SupplyContext
  duty : Duty
  mode : ProvisionMode := .unknown
  snapshots : List Snapshot := []
  snapshotsComplete : Evidence := .unknown
  expectedUpdatePeriod : Option ExpectedUpdatePeriod := none
  promisedUpdates : List PromisedUpdate := []
  promisedUpdatesComplete : Evidence := .unknown
  statutoryUpdates : List StatutoryUpdate := []
  statutoryUpdatesComplete : Evidence := .unknown
  deviations : List FeatureNotice := []
  deviationsComplete : Evidence := .unknown
  wrongProduct : Record WrongDelivery := {}
  installation : Option InstallationAssessment := none
  capability : Option Capability := none
  deriving Repr

def Facts.scope (f : Facts) : Guard :=
  .all [f.context.generalScope, f.duty.ref.identified,
    .check "Rechtsfrage betrifft genau den Verbrauchervertrag und den bezeichneten digitalen Leistungsgegenstand"
      (f.duty.ref.contract == f.context.contract.id && f.duty.ref.product == f.context.product.id),
    fact dutyId "Unternehmer schuldet diese Bereitstellung aus dem bezeichneten Verbrauchervertrag"
      f.duty.specificallyOwed]

def Facts.observedInterval (f : Facts) : Option Interval :=
  match f.mode with
  | .atPoint provision => provision.time.map (fun point => ⟨point, point + 1⟩)
  | .continuous period _ => some (period.observedPart f.context.asOf)
  | _ => none

def Facts.timeBasis (f : Facts) : Guard :=
  match f.mode with
  | .atPoint provision => provision.legal f.context f.duty
  | .continuous period _ => .all [f.mode.continuousAgreed f.context,
      .check "Der vereinbarte Bereitstellungszeitraum hat am Bewertungszeitpunkt begonnen" (period.starts ≤ f.context.asOf)]
  | .unknown => unresolved referenceTimeId "Maßgeblicher Zeitpunkt oder Zeitraum der digitalen Bereitstellung"
  | .disputed => fact referenceTimeId "Bezugszeit für die Vertragsmäßigkeit ist widersprüchlich" .disputed

private def insertSnapshot (candidate : Snapshot) : List Snapshot → List Snapshot
  | [] => [candidate]
  | first :: rest =>
    if candidate.span.starts ≤ first.span.starts then candidate :: first :: rest
    else first :: insertSnapshot candidate rest

def Facts.relevantSnapshots (f : Facts) : List Snapshot :=
  match f.observedInterval with
  | some interval => (f.snapshots.filter fun s => s.identified f.duty.ref && s.span.intersects interval).foldr insertSnapshot []
  | none => []

def Facts.timelineCoherent (f : Facts) : Guard :=
  if disjointIntervals (f.relevantSnapshots.map Snapshot.span) then .top
  else fact cumulativeId "Zu derselben Einzelpflicht überlappen mehrere als verbindlich festgestellte Bewertungszeiträume" .disputed

def Facts.readTimeline (f : Facts) (condition : Guard) : Guard :=
  if f.timelineCoherent.established then condition else f.timelineCoherent

def Facts.coverage (f : Facts) : Guard :=
  .all [f.timelineCoherent,
    verifiedComplete cumulativeId "Die maßgeblichen zeitlichen Bewertungsabschnitte sind festgestellt" f.snapshotsComplete,
    match f.observedInterval with
    | some interval =>
      if coversInterval interval (f.relevantSnapshots.map Snapshot.span) then
        .check s!"Vollständig erfasster Bewertungszeitraum t={interval.starts} bis vor t={interval.endsBefore}" true
      else unresolved cumulativeId s!"Bewertungsabschnitte decken t={interval.starts} bis vor t={interval.endsBefore} lückenlos ab"
    | none => unresolved cumulativeId "Zeitlicher Prüfbereich für die abgeschlossene Bewertung"]

def Facts.deviationFor (f : Facts) (entry : RequirementCheck) : Guard :=
  if entry.requirement.canDeviate then
    .any (f.deviations.map (fun deviation => deviation.compliesWithinDeviation f.context f.duty.ref entry) ++
      [.all [absent allowedDeviationId "Vorliegende Abreden zur bezeichneten Qualität sind vollständig geklärt" f.deviationsComplete,
        unresolved allowedDeviationId s!"Eine weitere rechtlich wirksame Abweichung für {entry.requirement.label}"]])
  else .bottom

def Facts.requirementMet (f : Facts) (entry : RequirementCheck) : Guard :=
  .any [entry.satisfied, f.deviationFor entry]

def Facts.objectiveUpdateChecks (f : Facts) : List RequirementCheck :=
  f.statutoryUpdates.flatMap (fun update => update.checks f.context f.duty f.mode f.expectedUpdatePeriod)

def Facts.subjectiveProductChecks (f : Facts) : List RequirementCheck :=
  (f.relevantSnapshots.flatMap Snapshot.subjectiveChecks) ++ (f.promisedUpdates.map (·.check f.context f.duty))

def Facts.objectiveProductChecks (f : Facts) : List RequirementCheck :=
  (f.relevantSnapshots.flatMap (·.objectiveChecks f.context)) ++ f.objectiveUpdateChecks

def Facts.integrationChecks (f : Facts) : List RequirementCheck :=
  f.relevantSnapshots.map (·.integration.check)

def Facts.rightsChecks (f : Facts) : List RequirementCheck :=
  f.relevantSnapshots.flatMap Snapshot.rightsChecks

def Facts.wrongDelivery (f : Facts) : Guard :=
  f.wrongProduct.guard "Bereitstellung eines anderen Produkts anstelle des geschuldeten" [wrongProductId]
    (fun wrong => wrong.defect f.context f.duty)

def Facts.wrongInObservedInterval (f : Facts) : Guard :=
  f.wrongProduct.guard "Falschlieferung innerhalb des betrachteten Zeitabschnitts" [wrongProductId] (fun wrong =>
    .all [wrong.defect f.context f.duty,
      match f.observedInterval with
      | some period => .check "Diese Falschlieferung liegt im betrachteten zeitlichen Bezugsbereich" (period.contains wrong.event.atTime)
      | none => unresolved wrongProductId "Falschlieferung ist dem betrachteten zeitlichen Bezugsbereich zugeordnet"])

def Facts.subjectiveConformity (f : Facts) : Guard :=
  .all [f.coverage,
    verifiedComplete agreedUpdateId "Vertragliche Aktualisierungen für die bezeichnete Einzelpflicht sind vollständig erfasst" f.promisedUpdatesComplete,
    .all (f.subjectiveProductChecks.map f.requirementMet)]

def Facts.objectiveConformity (f : Facts) : Guard :=
  .all [f.coverage, .all (f.relevantSnapshots.map Snapshot.inventoryComplete),
    verifiedComplete updatesId "Erforderliche Aktualisierungen für den geprüften Zeitraum sind vollständig erfasst" f.statutoryUpdatesComplete,
    .all (f.objectiveProductChecks.map f.requirementMet)]

def Facts.integrationConformity (f : Facts) : Guard :=
  .all [f.coverage, .all (f.integrationChecks.map f.requirementMet)]

def Facts.productConforms (f : Facts) : Guard :=
  .all [f.scope, f.timeBasis,
    f.readTimeline (.all [f.subjectiveConformity, f.objectiveConformity,
      f.integrationConformity, .deny f.wrongInObservedInterval])]

def Facts.productDefect (f : Facts) : Guard :=
  let wrong := if f.observedInterval.isSome then f.wrongInObservedInterval else f.wrongDelivery
  let incomplete := if f.productConforms.established || f.timeBasis.established false then .bottom
    else unresolved cumulativeId "Für eine belastbare Entscheidung über das Fehlen eines Produktmangels sind weitere Feststellungen nötig"
  let statutoryAndContractualUpdates := f.objectiveUpdateChecks ++ f.promisedUpdates.map (·.check f.context f.duty)
  let productChecks := f.relevantSnapshots.flatMap (fun s => s.subjectiveChecks ++ s.objectiveChecks f.context ++ [s.integration.check])
  let defectIn := fun checks => Guard.any ((checks : List RequirementCheck).map (fun check => .deny (f.requirementMet check)))
  .all [f.scope, .any [wrong,
    .all [f.timeBasis, defectIn statutoryAndContractualUpdates],
    .all [f.timeBasis, f.readTimeline (defectIn productChecks)], incomplete]]

def Facts.legalConforms (f : Facts) : Guard :=
  .all [f.scope, f.timeBasis,
    f.readTimeline (.all [f.coverage,
      .all (f.relevantSnapshots.map (fun s => verifiedComplete thirdPartyId
        "Die subjektiv oder objektiv geschuldeten Nutzungsarten sind vollständig rechtlich geprüft" s.rightsComplete)),
      .all (f.rightsChecks.map f.requirementMet)])]

def Facts.legalDefect (f : Facts) : Guard :=
  let incomplete := if f.legalConforms.established then .bottom
    else unresolved thirdPartyId "Fehlende Feststellungen zu den geschuldeten Nutzungsarten oder Rechten Dritter"
  .all [f.scope, f.timeBasis, f.timelineCoherent,
    .any ((f.rightsChecks.map fun check => .deny (f.requirementMet check)) ++ [incomplete])]

def Facts.conformsFullContinuousPeriod (f : Facts) : Guard :=
  match f.mode with
  | .continuous whole _ => .all [f.productConforms, f.legalConforms,
      if whole.endsBefore ≤ f.context.asOf + 1 then .top
      else unresolved continuousId "Der gesamte vereinbarte Zeitraum ist zum Bewertungszeitpunkt bereits durchlaufen"]
  | .atPoint _ => .bottom
  | .unknown => unresolved continuousId "Dauerhafte Bereitstellung und vollständiger vereinbarter Zeitraum"
  | .disputed => fact continuousId "Vereinbarter Zeitraum ist widersprüchlich" .disputed

def Facts.defectForInstallation (f : Facts) (assessment : InstallationAssessment) : Guard :=
  let checkActs := f.snapshots.filter fun s => s.identified f.duty.ref && s.span.contains assessment.relativeToDefectAt
  let atDefect := checkActs.flatMap (fun s => s.subjectiveChecks ++ s.objectiveChecks f.context ++ [s.integration.check])
  .all [f.timeBasis,
    if checkActs.length ≤ 1 then .top else fact liabilityId "Mangelzeitpunkt ist mehreren Feststellungszeiträumen widersprüchlich zugeordnet" .disputed,
    .check "Mangelzeitpunkt liegt spätestens beim Bewertungszeitpunkt" (assessment.relativeToDefectAt ≤ f.context.asOf),
    (match f.mode with
     | .continuous period _ => .check "Der Mangelzeitpunkt liegt im vereinbarten Bereitstellungszeitraum" (period.contains assessment.relativeToDefectAt)
     | .atPoint delivered =>
       match delivered.time with
       | some first => .check "Der durch die fehlende Aktualisierung behauptete Mangel liegt bei oder nach der einzelnen Bereitstellung" (first ≤ assessment.relativeToDefectAt)
       | none => unresolved liabilityId "Einzelne Bereitstellung im Verhältnis zum Mangelzeitpunkt"
     | _ => unresolved liabilityId "Bezugszeit für die Prüfung des Mangels nach Nichtinstallation"),
    if atDefect.isEmpty then unresolved liabilityId "Betroffenes Merkmal und Zustand zum behaupteten Mangelzeitpunkt"
    else .any (atDefect.map (fun check => .all [
      .check "Fall der Nichtinstallation betrifft genau das mangelhafte Produktmerkmal"
        (check.requirement == assessment.targetedRequirement && check.feature == assessment.targetedFeature),
      .deny (f.requirementMet check)]))]

def Facts.updateLiabilityException (f : Facts) : Guard :=
  match f.installation with
  | some assessment => .all [f.scope, f.defectForInstallation assessment,
      .any (f.statutoryUpdates.map (fun update => .all [
        update.necessary f.context f.duty f.mode f.expectedUpdatePeriod,
        assessment.provision update, assessment.warning update,
        assessment.withoutProperInstallation update,
        absent noInstructionCauseId "Fehlende oder fehlerhafte Installation beruht auf einer mangelhaften Anleitung des Unternehmers"
          assessment.omittedOrIncorrectInstallationCausedByTraderInstructions,
        fact liabilityId "Der konkret festgestellte Produktmangel beruht allein auf dem Fehlen genau dieses Updates"
          assessment.defectDueOnlyToMissingUpdate]))]
  | none => unresolved liabilityId "Einzelfall eines Produktmangels aufgrund nicht ordnungsgemäßer Installation"

private def makeBranch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

private def checkedGroup (f : Facts) (criteria : List RequirementCheck) (source : String) : Guard :=
  f.readTimeline (.all [f.coverage, .check s!"Bezeichnete Anforderung {source} wurde für das Produkt geprüft" !criteria.isEmpty,
    .all (criteria.map f.requirementMet)])

def Facts.productRules (f : Facts) : List (Branch String) :=
  let subject := f.duty.ref.item
  let scopedTime := Guard.all [f.scope, f.timeBasis, f.timelineCoherent]
  let basis := f.scope
  let subjective := f.subjectiveProductChecks
  let objective := f.objectiveProductChecks
  let snapshots := f.relevantSnapshots
  let publicEvidence := snapshots.flatMap Snapshot.publicity
  let bySource := fun entries (id : String) => (entries : List RequirementCheck).filter (·.requirement.source == id)
  let supplierPoint := match f.mode with | .atPoint point => point.time | _ => none
  let integrationEvaluations := snapshots.map Snapshot.integration
  let capabilities := f.capability
  [makeBranch subject "conforming-provision-duty" [dutyId] "Unternehmer muss die geschuldete digitale Leistung frei von Produkt- und Rechtsmängeln bereitstellen" basis,
   makeBranch subject "cumulative-product-conformity" [cumulativeId] "Für den begrenzten geprüften Zeitabschnitt sind subjektive, objektive und Integrationsanforderungen erfüllt" f.productConforms,
   makeBranch subject "product-defect" [cumulativeId] "Für den bezeichneten digitalen Leistungsgegenstand ist ein Produktmangel im geprüften Zeitraum gestützt" f.productDefect,
   { makeBranch subject "individual-provision-reference" [referenceTimeId] "Maßgeblich ist die rechtlich festgestellte einzelne Bereitstellung" (match f.mode with
     | .atPoint point => .all [basis, point.legal f.context f.duty]
     | .continuous _ _ => .bottom
     | _ => unresolved referenceTimeId "Maßgeblicher Zeitpunkt der einzelnen Bereitstellung") with eventAt :=
       if scopedTime.established then supplierPoint else none },
   makeBranch subject "continuous-period-is-reference" [continuousId] "Die Anforderungen reichen bei dauerhafter Bereitstellung über den gesamten vereinbarten Zeitraum" (.all [basis, f.mode.continuousAgreed f.context]),
   makeBranch subject "whole-continuous-period-conforms" [continuousId, cumulativeId, thirdPartyId]
     "Die bestätigten Bewertungsabschnitte decken den gesamten vereinbarten Zeitraum ab. Produkt- und Rechtsmängel sind für diesen Bereich widerlegt"
     f.conformsFullContinuousPeriod,
   makeBranch subject "agreed-quality" [subjectiveId] "Vereinbarte Beschaffenheit einschließlich einschlägiger quantitativer und technischer Merkmale ist erfüllt"
     (.all [scopedTime, checkedGroup f (bySource subjective subjectiveId) subjectiveId]),
   makeBranch subject "contractual-purpose" [contractedUseId] "Eignung für die nach dem Vertrag vorausgesetzte Verwendung ist erfüllt"
     (.all [scopedTime, checkedGroup f (bySource subjective contractedUseId) contractedUseId]),
   makeBranch subject "agreed-equipment-instructions-support" [agreedSupportId] "Vertraglich erforderliche Ausstattung, Anleitungen und Kundendienst sind erfüllt"
     (.all [scopedTime, checkedGroup f (bySource subjective agreedSupportId) agreedSupportId]),
   makeBranch subject "agreed-updates" [agreedUpdateId] "Die vertraglich vereinbarten Aktualisierungen halten den maßgeblichen Leistungszeitraum ein"
     (.all [scopedTime, verifiedComplete agreedUpdateId "Vertraglich vereinbarte Aktualisierungen sind abschließend erfasst" f.promisedUpdatesComplete,
       checkedGroup f (bySource subjective agreedUpdateId) agreedUpdateId]),
   makeBranch subject "functionality" [functionalityId] "Die bezeichneten Funktionen erfüllen den Zweck des Digitalprodukts"
     (.all [basis, capabilities.map Capability.functionality |>.getD (unresolved functionalityId "Funktionalität für den bezeichneten Zweck")]),
   makeBranch subject "compatibility" [compatibilityId] "Bezeichnete Hardware oder Software ist üblich und das Produkt arbeitet mit ihr ohne Konvertierung"
     (.all [basis, capabilities.map Capability.compatibility |>.getD (unresolved compatibilityId "Eignung ohne Konvertierung für übliche Hardware oder Software")]),
   makeBranch subject "interoperability" [interoperabilityId] "Bezeichnete Hardware oder Software ist nicht die übliche und das Produkt arbeitet mit ihr"
     (.all [basis, capabilities.map Capability.interoperability |>.getD (unresolved interoperabilityId "Eignung für andere Hardware oder Software")]),
   makeBranch subject "ordinary-use" [ordinaryUseId] "Produkt erfüllt im Prüfbereich die Eignung für die gewöhnliche Verwendung"
     (.all [scopedTime, checkedGroup f (bySource objective ordinaryUseId) ordinaryUseId]),
   makeBranch subject "customary-and-expected-features" [expectedQualityId] "Rechtlich übliche und erwartbare Produktmerkmale sind im betrachteten Zeitabschnitt erfüllt"
     (.all [scopedTime, checkedGroup f (bySource objective expectedQualityId) expectedQualityId]),
   makeBranch subject "previous-preview-or-trial" [previewId] "Vor Vertragsschluss zur Verfügung gestellte Testversion oder Voranzeige begründet ein Produktmerkmal"
     (.all [scopedTime, .any (snapshots.flatMap (fun snapshot => snapshot.previews.map (·.relevant f.context)))]),
   makeBranch subject "matching-preview-or-trial" [previewId] "Produkt entspricht den durch die vorvertragliche Testversion oder Voranzeige begründeten Anforderungen"
     (.all [scopedTime, checkedGroup f (bySource objective previewId) previewId]),
   makeBranch subject "expected-equipment-and-instructions" [expectedSupportId] "Erwartbares Zubehör und erwartbare Anleitungen sind im Prüfbereich berücksichtigt"
     (.all [scopedTime, checkedGroup f (bySource objective expectedSupportId) expectedSupportId]),
   makeBranch subject "objective-update-conformity" [updatesId] "Gesetzlich erforderliche Aktualisierungen und ihre Informationen erfüllen die objektiven Anforderungen des geprüften Zeitraums"
     (.all [scopedTime, verifiedComplete updatesId "Gesetzlich erforderliche Aktualisierungen sind vollständig festgestellt" f.statutoryUpdatesComplete,
       .all (f.objectiveUpdateChecks.map f.requirementMet)]),
   makeBranch subject "latest-version-or-agreed-version" [latestId] "Die Version am Vertragsschluss entspricht dem gesetzlichen Ausgangspunkt oder einer rechtlich belegten anderen Versionsabrede"
     (.all [scopedTime, checkedGroup f (bySource objective latestId) latestId]),
   makeBranch subject "public-statement-relevant" [statementId] "Qualifizierte öffentliche Äußerung konkretisiert die Erwartung an die Beschaffenheit"
     (.all [scopedTime, .any (publicEvidence.map (·.applies f.context))]),
   makeBranch subject "unaware-public-statement-excepted" [statementUnknownId] "Der Unternehmer kannte die bezeichnete öffentliche Äußerung nicht und konnte sie nicht kennen"
     (.all [scopedTime, .any (publicEvidence.map fun claim => .all [claim.baseline f.context, claim.unawareException])]),
   makeBranch subject "corrected-public-statement-excepted" [statementCorrectedId] "Die bezeichnete öffentliche Äußerung war bei Vertragsschluss in gleicher oder gleichwertiger Weise berichtigt"
     (.all [scopedTime, .any (publicEvidence.map fun claim => .all [claim.baseline f.context, claim.correctedException f.context])]),
   makeBranch subject "uninfluential-public-statement-excepted" [statementUninfluentialId] "Die bezeichnete Äußerung konnte die Erwerbsentscheidung nicht beeinflussen"
     (.all [scopedTime, .any (publicEvidence.map fun claim => .all [claim.baseline f.context, claim.noInfluenceException])]),
   makeBranch subject "proper-integration" [properIntegrationId] "Die erforderliche Integration in die digitale Umgebung wurde sachgemäß durchgeführt"
     (.all [scopedTime, .any (integrationEvaluations.map IntegrationAssessment.proper)]),
   makeBranch subject "independent-improper-integration" [independentIntegrationId] "Die unsachgemäße Integration beruht weder auf einer unsachgemäßen Integration durch den Unternehmer noch auf dessen mangelhafter Anleitung"
     (.all [scopedTime, .any (integrationEvaluations.map IntegrationAssessment.independentImproper)]),
   makeBranch subject "integration-definition-met" [integrationId] "Das Produkt wird zum untertitelgemäßen Gebrauch mit einer Komponente der digitalen Umgebung verbunden oder darin eingebunden"
     (.all [scopedTime, .any (integrationEvaluations.map IntegrationAssessment.definition)]),
   makeBranch subject "digital-environment-component" [environmentId] "Die bezeichnete Hardware, Software oder Netzverbindung gehört zur digitalen Umgebung des Verbrauchers"
     (.all [scopedTime, .any (integrationEvaluations.map (fun assessed => assessed.component.map EnvironmentComponent.belongs |>.getD
       (unresolved environmentId "Bezeichnete Komponente der digitalen Umgebung")))]),
   { makeBranch subject "wrong-digital-product-is-defect" [wrongProductId] "Die nachgewiesene Bereitstellung eines anderen Produkts anstelle des geschuldeten steht einem Produktmangel gleich"
     (.all [basis, f.wrongDelivery]) with eventAt := if f.wrongDelivery.established then f.wrongProduct.selected.map (·.event.atTime) else none },
   makeBranch subject "uses-free-of-third-party-rights" [thirdPartyId] "Die bezeichneten subjektiv oder objektiv vorausgesetzten Nutzungen sind ohne Verletzung von Rechten Dritter möglich"
     f.legalConforms,
   makeBranch subject "third-party-right-defect" [thirdPartyId] "Bei einer subjektiv oder objektiv vorausgesetzten Nutzung ist ein Rechtsmangel im Prüfbereich gestützt"
     f.legalDefect]

def Facts.updateRules (f : Facts) : List (Branch String) :=
  let subject := f.duty.ref.item
  let ownNeed := fun update => StatutoryUpdate.necessary update f.context f.duty f.mode f.expectedUpdatePeriod
  let need := Guard.any (f.statutoryUpdates.map ownNeed)
  let fLiability := f.updateLiabilityException
  let targeted := match f.installation with
    | some assessment => Guard.all [f.scope, f.defectForInstallation assessment]
    | none => unresolved liabilityId "Betroffenes Produktmerkmal zum Zeitpunkt der behaupteten Nichtinstallation"
  let warning := match f.installation with
    | some assessment => Guard.any (f.statutoryUpdates.map (assessment.warning ·))
    | none => unresolved warnedId "Konkrete Aktualisierungswarnung ist der Haftungsprüfung zugeordnet"
  [makeBranch subject "required-update-and-information" [updateDutyId]
    "Die bezeichnete Aktualisierung ist im maßgeblichen Zeitraum für den Erhalt der Vertragsmäßigkeit erforderlich. Bereitstellung und Information sind eigenständig zu prüfen"
    (.all [f.scope, need]),
   makeBranch subject "security-update-is-required" [securityId] "Die erforderliche Aktualisierung ist eine Sicherheitsaktualisierung"
     (.all [f.scope, .any (f.statutoryUpdates.map fun update => .all [ownNeed update,
       .check "Bezeichnete Aktualisierung dient der Sicherheit des Produkts" (update.kind == .security)])]),
   makeBranch subject "continuous-update-period" [continuousUpdatesId] "Bei der fortlaufenden Bereitstellung richtet sich die Aktualisierungspflicht nach deren vereinbartem Zeitraum"
     (.all [f.scope, f.mode.continuousAgreed f.context, need]),
   makeBranch subject "expected-update-period" [expectedUpdatesId] "Gesetzliche Aktualisierung fällt in den rechtlich erwartbaren Zeitraum nach einzelner Bereitstellung"
     (.all [f.scope, (match f.mode with | .atPoint _ => .top | .continuous .. => .bottom | _ => unresolved expectedUpdatesId "Art der Bereitstellung"), need]),
   makeBranch subject "update-warning-and-consequences" [warnedId] "Verbraucher wurde rechtzeitig über die Verfügbarkeit des bestimmten Updates und über Folgen der Nichtinstallation informiert"
     (.all [f.scope, warning]),
   makeBranch subject "no-causative-faulty-instructions" [noInstructionCauseId] "Die Nichtinstallation oder fehlerhafte Installation beruht bei diesem Mangel nicht auf mangelhafter Anleitung des Unternehmers"
     (.all [f.scope, (match f.installation with
        | some assessment => .all [f.defectForInstallation assessment, absent noInstructionCauseId "Mangelhafte Anleitung des Unternehmers war ursächlich"
            assessment.omittedOrIncorrectInstallationCausedByTraderInstructions]
        | none => unresolved noInstructionCauseId "Zuordnung einer fehlenden oder fehlerhaften Installation zu der Anleitung des Unternehmers")]),
   { makeBranch subject "product-defect-at-claimed-installation-time" [cumulativeId, liabilityId]
       "Das bezeichnete Produktmerkmal weicht zum für die Nichtinstallation erhobenen Zeitpunkt vom geschuldeten Zustand ab"
       targeted with eventAt := if targeted.established then f.installation.map (·.relativeToDefectAt) else none },
   makeBranch subject "noninstallation-liability-exception" [liabilityId, warnedId, noInstructionCauseId]
     "Für genau den allein auf Nichtinstallation dieser Aktualisierung beruhenden Produktmangel ist der Haftungsausschluss gestützt"
     fLiability]

def Facts.deviationRules (f : Facts) : List (Branch String) :=
  let subject := f.duty.ref.item
  [makeBranch subject "feature-specific-permitted-deviation" [allowedDeviationId, priorInformationId, particularAgreementId]
      "Besonderer Hinweis und ausdrückliche gesonderte Abrede rechtfertigen nur die konkret zugeordnete abweichende Anforderung"
      (.all [f.scope, .any (f.deviations.map fun deviation => deviation.permitted f.context f.duty.ref deviation.requirement)])]

def Facts.rules (f : Facts) : List (Branch String) := f.productRules ++ f.updateRules ++ f.deviationRules

def Facts.hasEffect (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.supported

def Facts.hasNegativeFinding (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.guard.established false

def Facts.hasOpenFinding (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

namespace Examples

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (value : α) : Record α := ⟨some value, .yes⟩
private def occurred (name : String) (t : Tick) : Occurrence := ⟨name, t, .yes⟩
private def endAt (t : Tick) : LastAllowed := ⟨some t, .yes⟩
private def met : Measure := { applicable := .yes, met := .yes }
private def outOfScope : Measure := { applicable := .no, met := .unknown }
private def failed (feature : String) : Measure := ⟨some feature, .yes, .no⟩
private def unit : UnitRef := ⟨"Vertrag-D", "Lernsoftware", "Leistung-1", none⟩

private def content : DigitalProductScope.Product := {
  id := unit.product, kind := .content ⟨.yes, .yes⟩, objectOfPromisedSupplyByTrader := .yes,
  developedToConsumersSpecifications := .no, carrier := .noPhysicalCarrier }

private def context : SupplyContext := {
  contract := {
    id := unit.contract, customer := "Ayla", business := "Lernstudio", atTime := 4, concluded := .yes,
    otherwiseEffective := .yes, customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes },
  asOf := 30, product := content, price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no },
    financialService := .no, software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }

private def actual : Delivery := {
  event := occurred "Bereitstellung der Lernsoftware" 5,
  ref := unit, attributedToTrader := .yes,
  recipient := .directlyTo "Ayla", provided := .downloadTool .yes ⟨.yes, .yes⟩, quantity := .complete }

private def positiveSubjective : SubjectiveAssessment := {
  quantity := met, functionality := met, compatibility := met, interoperability := outOfScope,
  otherAgreedQuality := met, contractualPurpose := met, equipment := met, instructions := met,
  support := met, contractedUpdates := met }
private def positiveObjective : ObjectiveAssessment := {
  ordinaryUse := .yes, quantity := met, functionality := met, compatibility := met, accessibility := met,
  continuity := met, safety := met, otherExpectedQuality := met, equipment := met, instructions := met }
private def normalVersion : VersionAssessment := {
  catalogueAsOf := some 4, latestAvailableInCatalogue := some "v2",
  catalogueReliablyDeterminesLatest := .yes, actuallySuppliedVersion := some "v2", alternative := noEvent }
private def ordinaryLicense : ThirdPartyUse := ⟨"Lerngebrauch", some "Nutzung auf eigenem Gerät", .yes, .yes, .no⟩
private def wholePhase : Snapshot := {
  unit, span := ⟨5, 6⟩, representativeForEntireSpan := .yes, subjective := positiveSubjective, objective := positiveObjective,
  previewsComplete := .yes, version := normalVersion, publicityComplete := .yes,
  integration := { integrationRequired := .no }, rights := [ordinaryLicense], rightsComplete := .yes }
private def standard : Facts := {
  context, duty := { ref := unit, specificallyOwed := .yes }, mode := .atPoint (.digital actual .yes),
  snapshots := [wholePhase], snapshotsComplete := .yes,
  expectedUpdatePeriod := some ⟨⟨5, 31⟩, .yes⟩, promisedUpdatesComplete := .yes, statutoryUpdatesComplete := .yes,
  deviationsComplete := .yes, wrongProduct := noEvent }
private def initialPhase (p : Snapshot) (f : Facts := standard) : Facts := { f with snapshots := [p] }
private def ordinaryFeatureMissing : Facts := initialPhase { wholePhase with objective := {
  positiveObjective with ordinaryUse := .no, particularOrdinaryUse := some "Offline-Lesen" } }
private def defectiveSubjective : Facts := initialPhase { wholePhase with subjective := {
  positiveSubjective with quantity := failed "zwölf Übungen", contractualPurpose := failed "barrierefreie Prüfungsunterlage" } }
private def ignoredAccompaniments : Facts := initialPhase { wholePhase with objective := {
  positiveObjective with instructions := failed "übliche Bedienungsanleitung" } }
private def accessoryPromised : Facts := initialPhase { wholePhase with subjective := {
  positiveSubjective with support := failed "technischer Kundendienst" } }
private def physical : Facts := { standard with
  context := { context with product := { content with carrier := .carriesOnlyThisContent } },
  mode := .atPoint (.physical (occurred "Übergabe des ausschließlichen Datenträgers" 5) .yes) }
private def wrong : Facts := { standard with
  mode := .atPoint .absent, snapshots := [],
  wrongProduct := recorded ⟨"anderes Produkt", occurred "Anderes Digitalprodukt anstelle der Lernsoftware" 5, unit, .yes, .yes, .yes⟩ }

private def continuous : Facts := { standard with mode := .continuous ⟨5, 31⟩ .yes, snapshots := [
  { wholePhase with span := ⟨5, 15⟩ }, { wholePhase with span := ⟨15, 31⟩ }] }
private def continuousGap : Facts := { continuous with snapshots := [{ wholePhase with span := ⟨5, 15⟩ }] }
private def ongoing : Facts := { continuous with context := { context with asOf := 20 } }
private def continuousBadTail : Facts := { continuous with snapshots := [
  { wholePhase with span := ⟨5, 15⟩ },
  { wholePhase with span := ⟨15, 31⟩, objective := { positiveObjective with continuity := failed "ständige Verfügbarkeit" } }] }
private def overlapping : Facts := { continuous with snapshots := [
  { wholePhase with span := ⟨5, 20⟩ },
  { wholePhase with span := ⟨15, 31⟩, objective := { positiveObjective with continuity := failed "ständige Verfügbarkeit" } }] }

private def knownPreview : PreviewAssessment := ⟨"Vorschau-X", some "animierte Erklärung", .preview,
  occurred "Vorschau für Ayla" 3, .yes, .no⟩
private def contractLesson : Facts := initialPhase { wholePhase with previews := [knownPreview] }
private def latePreview : Facts := initialPhase { wholePhase with previews := [{ knownPreview with availableToConsumer := occurred "Verspätete Vorschau" 4 }] }

private def detailedPublicity : PublicExpectation := {
  id := "Werbung-A", feature := some "Lernen ohne Netz",
  publication := occurred "Öffentliche Anzeige zum konkreten Produkt" 1, origin := .onBehalfOfEarlierParty "Agentur" "Hersteller" .yes,
  publicAndConcernsProduct := .yes, consumerMayExpectStatedFeature := .yes, traderActuallyKnew := .no, traderCouldKnow := .yes,
  correction := noEvent, couldInfluencePurchase := .yes, actualSatisfiesThisExpectation := .no }
private def publicClaim : Facts := initialPhase { wholePhase with publicity := [detailedPublicity] }
private def unknownToTrader : Facts := initialPhase { wholePhase with publicity := [{ detailedPublicity with traderCouldKnow := .no }] }
private def correctedAt (t : Tick) (equalManner : Evidence) : Facts := initialPhase { wholePhase with publicity := [{ detailedPublicity with
  correction := recorded ⟨occurred "Berichtigung" t, .yes, equalManner⟩ }] }
private def immaterialStatement : Facts := initialPhase { wholePhase with publicity := [{ detailedPublicity with couldInfluencePurchase := .no }] }
private def nonOrdinaryVersion (supplied : String) : Facts := initialPhase { wholePhase with version := { normalVersion with
  actuallySuppliedVersion := some supplied, alternative := recorded ⟨"v1", .yes⟩ } }
private def unidentifiedVersionDate : Facts := initialPhase { wholePhase with version := { normalVersion with
  catalogueAsOf := some 3, actuallySuppliedVersion := some "v1" } }
private def unsupportedOldVersion : Facts := initialPhase { wholePhase with version := { normalVersion with actuallySuppliedVersion := some "v1" } }

private def component : EnvironmentComponent := ⟨"Notebook", .hardware, .yes⟩
private def normalCapability : Capability := ⟨.yes, component, .yes, .yes, .yes⟩
private def regularIntegration : IntegrationAssessment := {
  integrationRequired := .yes, component := some component, connectionOrEmbeddingForConformingUse := .yes,
  actuallyIntegrated := .yes, properlyPerformed := .yes,
  causalImproperIntegrationByTrader := .no, causalDefectInTraderInstructions := .no }
private def properlyIntegrated : Facts := { initialPhase { wholePhase with integration := regularIntegration } with capability := some normalCapability }
private def nonstandardInterop : Facts := { standard with capability := some { normalCapability with
  ordinarilyUsedForProductsOfThisKind := .no, worksWithoutConversion := .no } }
private def wronglyIntegrated (trader instructions : Evidence) : Facts := initialPhase { wholePhase with integration := {
  regularIntegration with properlyPerformed := .no, causalImproperIntegrationByTrader := trader, causalDefectInTraderInstructions := instructions } }
private def noIntegrationYet : Facts := initialPhase { wholePhase with integration := {
  regularIntegration with actuallyIntegrated := .no } }

private def unavailableLicense : ThirdPartyUse := ⟨"Vorführen", some "Öffentliche Vorführung", .yes, .no, .yes⟩
private def rightsProblem : Facts := initialPhase { wholePhase with rights := [ordinaryLicense, unavailableLicense] }
private def otherUseOnly : Facts := initialPhase { wholePhase with rights := [ordinaryLicense,
  { unavailableLicense with fallsUnderSubjectiveUse := .no, fallsUnderObjectiveUse := .no }] }
private def openRights : Facts := initialPhase { wholePhase with rights := [ordinaryLicense], rightsComplete := .no }

private def featureAgreement : FeatureNotice := {
  notice := occurred "Eigener Mindermerkmals-Hinweis" 1, consumerDeclaration := occurred "Vertragserklärung der Verbraucherin" 3,
  agreement := occurred "Eigene Zustimmung" 2, unit, requirement := .ordinaryUse, feature := "Offline-Lesen",
  specificallyInformedOfNamedDeviation := .yes, agreedAsPartOfThisContract := .yes, agreedExpressly := .yes,
  separatelyAgreed := .yes, deliveredWithinAgreedDeviation := .yes }
private def deviating (agreement : FeatureNotice) : Facts := { ordinaryFeatureMissing with deviations := [agreement] }
private def validDeviation : Facts := deviating featureAgreement
private def hCannotWaiveSubjective : Facts := { defectiveSubjective with deviations := [{ featureAgreement with
  requirement := .agreedQuality .quantity, feature := "zwölf Übungen" }] }
private def rightsDeviation : Facts := { rightsProblem with deviations := [{ featureAgreement with
  requirement := .thirdPartyUse "Vorführen", feature := "Öffentliche Vorführung" }] }

private def patch : UpdateRef := ⟨unit, "Patch-S"⟩
private def expectedPatch : StatutoryUpdate := {
  update := patch, kind := .security, feature := some "lokale Datenspeicherung", need := occurred "Sicherheitsaktualisierung für die konkrete Lernsoftware erforderlich" 12,
  necessaryToMaintainConformity := .yes, lastProvision := endAt 18,
  lastInformation := endAt 18, releases := noEvent, notices := noEvent }
private def released : Release := ⟨patch, occurred "Update zugänglich" 13, .yes⟩
private def notified : UpdateNotice := ⟨patch, occurred "Updatewarnung rechtlich bekannt" 14, .yes, .yes⟩
private def metPatch : StatutoryUpdate := { expectedPatch with releases := recorded released, notices := recorded notified }
private def patchMissing : Facts := { standard with statutoryUpdates := [expectedPatch] }
private def onlyNoticeMissing : Facts := { standard with statutoryUpdates := [{ metPatch with notices := noEvent }] }
private def forthcomingPatch : Facts := { patchMissing with context := { context with asOf := 16 } }
private def notNecessary : Facts := { standard with statutoryUpdates := [{ expectedPatch with kind := .other, necessaryToMaintainConformity := .no }] }
private def periodEndedForPatch : Facts := { patchMissing with expectedUpdatePeriod := some ⟨⟨5, 11⟩, .yes⟩ }
private def ongoingPatch : Facts := { continuous with statutoryUpdates := [expectedPatch] }
private def patchWaiverOnlyForRelease : Facts := { patchMissing with deviations := [{ featureAgreement with
  requirement := .updateProvision "Patch-S", feature := "lokale Datenspeicherung" }] }
private def extraPromised : Facts := { standard with promisedUpdates := [
  { update := ⟨unit, "Vertragliches Zusatzupdate"⟩, obligatedByThisContract := .yes, contractWindow := ⟨5, 31⟩,
    lastAllowed := endAt 20, releases := noEvent }] }
private def maintained : Facts := { standard with statutoryUpdates := [metPatch] }
private def installation : InstallationAssessment := {
  update := patch, targetedRequirement := .expectedQuality .safety, targetedFeature := some "lokale Datenspeicherung",
  relativeToDefectAt := 23, legallyRelevantStart := 14, reasonableEnd := endAt 19,
  installation := noEvent, defectDueOnlyToMissingUpdate := .yes,
  omittedOrIncorrectInstallationCausedByTraderInstructions := .no }
private def suffered (update : StatutoryUpdate) (finding : InstallationAssessment) : Facts := { standard with
  snapshots := [wholePhase, { wholePhase with span := ⟨23, 24⟩, objective := { positiveObjective with safety := failed "lokale Datenspeicherung" } }],
  statutoryUpdates := [update], installation := some finding }
private def releaseLimited : Facts := suffered metPatch installation
private def noWarning : Facts := suffered { metPatch with notices := recorded { notified with informedAboutConsequencesOfNotInstalling := .no } } installation
private def manualCaused : Facts := suffered metPatch { installation with omittedOrIncorrectInstallationCausedByTraderInstructions := .yes }
private def earlierInstallation : Facts := suffered metPatch { installation with
  installation := recorded ⟨patch, occurred "Sachgemäße Installation vor Warnhinweis" 13, .yes⟩ }
private def disputedCause : Facts := suffered metPatch { installation with defectDueOnlyToMissingUpdate := .unknown }
private def installationTimeOpen : Facts := suffered metPatch { installation with reasonableEnd := { last := some 19, legallyDetermined := .unknown } }

private def showCase (id description : String) (f : Facts) (issues : List String := []) : PackageCase :=
  ⟨"DIGI-Q-" ++ id, description, f.rules, some f.context.asOf, [], issues⟩

def cases : List PackageCase := [
  showCase "COMPLETE-INDIVIDUAL" "Aktuelle Version und vertragsgerechte Lernsoftware sind bei der rechtlich bestimmten einmaligen Bereitstellung vollständig geprüft." standard,
  showCase "PHYSICAL-CARRIER" "Ausschließlicher körperlicher Softwareträger wird zu einem rechtlich festgestellten Zeitpunkt übergeben." physical,
  showCase "WRONG-PRODUCT" "Unternehmer liefert nachweislich eine andere digitale Anwendung anstelle der vertraglich erforderlichen Lernsoftware." wrong,
  showCase "CONTRACTUAL-USE-AND-QUANTITY" "Übliche Verwendung ist möglich. Inhalt unterschreitet vereinbarte Menge und eignet sich nicht für den besonderen Vertragszweck." defectiveSubjective,
  showCase "ORDINARY-USE" "Vertragliche Anforderungen sind erfüllt. Die Anwendung eignet sich nicht für die gewöhnliche Offline-Verwendung." ordinaryFeatureMissing,
  showCase "EXPECTED-INSTRUCTIONS" "Die berechtigterweise erwartbare Anleitung fehlt trotz belegt vollständiger Vertragsausstattung." ignoredAccompaniments,
  showCase "AGREED-CUSTOMER-SUPPORT" "Ein ausdrücklich vertraglich vorgesehener Kundendienst fehlt." accessoryPromised,
  showCase "FULL-CONTINUOUS" "Der vereinbarte Zeitraum von t=5 bis vor t=31 ist mit zwei belegten lückenlosen Abschnitten abgedeckt." continuous,
  showCase "GAP-IN-CONTINUOUS" "Nur der frühe Teil einer dauerhaften Bereitstellung ist hinsichtlich seiner Eigenschaften festgestellt." continuousGap,
  showCase "ONGOING-INTERVAL" "Die Bereitstellung dauert vereinbarungsgemäß bis vor t=31. Der Bewertungszeitpunkt t=20 liegt im Bereitstellungszeitraum." ongoing,
  showCase "LATE-CONTINUITY-DEFECT" "Die laufende Anwendung ist zu Beginn fehlerfrei. Für einen späteren Abschnitt ist ein Kontinuitätsmangel belegt." continuousBadTail,
  showCase "OVERLAPPING-INTERVALS" "Die Fallakte enthält zwei überlappende Feststellungen für dieselbe digitale Einzelpflicht und unterschiedliche Kontinuitätsbefunde." overlapping,
  showCase "PRE-CONTRACT-PREVIEW" "Die Verbraucherin erhält vor Vertragsschluss eine Voranzeige. Das darin bestimmte Merkmal fehlt im bereitgestellten Produkt." contractLesson,
  showCase "PREVIEW-AT-CONCLUSION" "Die Voranzeige für das gleiche Merkmal wird erst bei Vertragsschluss zur Verfügung gestellt." latePreview,
  showCase "PUBLIC-STATEMENT" "Die beauftragte Agentur des Herstellers bewirbt eine Eigenschaft, die fehlt. Der Unternehmer kannte die Werbung nicht, konnte sie aber kennen." publicClaim,
  showCase "PUBLIC-UNKNOWABLE" "Unternehmer kannte die bezeichnete öffentliche Werbung nicht und konnte sie nach belegter rechtlicher Bewertung nicht kennen." unknownToTrader,
  showCase "PUBLIC-CORRECTED" "Bei Vertragsschluss liegt eine gleichwertige Berichtigung gerade der wirksamen öffentlichen Werbung vor." (correctedAt 4 .yes),
  showCase "PUBLIC-CORRECTED-TOO-LATE" "Gleichwertige Berichtigung erscheint erst nach Vertragsschluss." (correctedAt 6 .yes),
  showCase "PUBLIC-CORRECTED-WRONG-MANNER" "Rechtzeitige Korrektur nutzt ein nach rechtlicher Einordnung nicht gleichwertiges Medium." (correctedAt 4 .no),
  showCase "PUBLIC-NO-INFLUENCE" "Die Äußerung konnte nach den festgestellten Umständen die Erwerbsentscheidung nicht beeinflussen." immaterialStatement,
  showCase "DISTINCT-VERSION-AGREED" "Die Parteien vereinbaren wirksam v1 statt der bei Vertragsschluss neuesten v2. Genau v1 wird bereitgestellt." (nonOrdinaryVersion "v1"),
  showCase "AGREED-VERSION-NOT-DELIVERED" "Für v1 liegt eine wirksame abweichende Abrede vor. Der Unternehmer stellt stattdessen v2 bereit." (nonOrdinaryVersion "v2"),
  showCase "NO-AGREED-OLDER-VERSION" "Version v1 ist älter als die bei Vertragsschluss verfügbare v2. Eine andere Version wurde nicht vereinbart." unsupportedOldVersion,
  showCase "VERSION-DATE-OPEN" "Der einzige Versionsvergleich bezieht sich auf den Tag vor dem tatsächlich festgestellten Vertragsschluss." unidentifiedVersionDate,
  showCase "PROPER-INTEGRATION" "Die Anwendungen funktionieren ihrer Bestimmung gemäß und sind ohne Konvertierung mit üblicher Hardware verbunden." properlyIntegrated,
  showCase "INTEROPERABILITY" "Die Anwendung funktioniert mit für diese Produktart nicht üblicher Hardware. Übliche Hardware ohne Konvertierung bleibt separat." nonstandardInterop,
  showCase "INTEGRATION-TRADER-FAULT" "Unsachgemäße Integration beruht auf einer dem Unternehmer zurechenbaren unsachgemäßen Integration." (wronglyIntegrated .yes .no),
  showCase "INTEGRATION-MANUAL-FAULT" "Unsachgemäße Integration durch die Verbraucherin ist auf die mangelhafte Anleitung des Unternehmers zurückzuführen." (wronglyIntegrated .no .yes),
  showCase "INTEGRATION-INDEPENDENT" "Unsachgemäße Integration ist weder auf unsachgemäße Integration durch den Unternehmer noch auf seine Anleitung zurückzuführen." (wronglyIntegrated .no .no),
  showCase "INTEGRATION-NOT-YET-PERFORMED" "Die notwendige Integration ist noch nicht durchgeführt. Ein nach § 327e Absatz 4 bewertbarer Integrationsvorgang fehlt." noIntegrationYet,
  showCase "THIRD-PARTY-RIGHT" "Die gewöhnliche Verwendung ist erlaubt, aber eine vertraglich geschuldete Vorführung würde ein Recht eines Dritten verletzen." rightsProblem,
  showCase "OUTSIDE-REQUIRED-USES" "Die möglicherweise rechtsverletzende Vorführung ist weder vertraglich geschuldet noch objektiv zu erwarten." otherUseOnly,
  showCase "THIRD-PARTY-OPEN" "Eine Nutzungsart wurde rechtlich geklärt. Die Rechtslage für alle übrigen geschuldeten Nutzungsarten ist noch offen." openRights,
  showCase "DEVIATION-VALID" "Die eigenständige Zustimmung zum konkret benannten Offline-Merkmal folgt dem besonderen Hinweis und gehört zum konkreten Vertrag." validDeviation,
  showCase "DEVIATION-LATE" "Der besondere Hinweis auf das benannte Merkmal erfolgt erst bei der Verbraucher-Vertragserklärung." (deviating { featureAgreement with notice := occurred "Verspäteter Hinweis" 3, agreement := occurred "Gesonderte Zustimmung" 4 }),
  showCase "DEVIATION-NOT-SEPARATE" "Der ausdrückliche Zustimmungstext steht zusammen mit anderen Erklärungen. Eine gesonderte Vereinbarung fehlt." (deviating { featureAgreement with separatelyAgreed := .no }),
  showCase "DEVIATION-NOT-EXPRESS" "Die Abrede wurde nicht ausdrücklich getroffen." (deviating { featureAgreement with agreedExpressly := .no }),
  showCase "DEVIATION-DIFFERENT-FEATURE" "Die Abrede ist als solche ordnungsgemäß, betrifft jedoch nur Anmeldung ohne Netz und nicht das fehlende Offline-Lesen." (deviating { featureAgreement with feature := "Offline-Anmeldung" }),
  showCase "DEVIATION-SUBJECTIVE" "Information und Zustimmung beziehen sich allein auf unterschrittene vertraglich vereinbarte Qualität. § 327h dient hier nicht als Abweichungstatbestand." hCannotWaiveSubjective,
  showCase "DEVIATION-LEGAL-USE" "Eine konkret mitgeteilte und wirksam gesondert vereinbarte Einschränkung betrifft nur die bezeichnete Vorführung." rightsDeviation
    ["Das Modell bewertet den vertraglichen Rechtsmangel für die bezeichnete Nutzung. Die Abrede ändert keine Rechte Dritter."],
  showCase "SECURITY-UPDATE-MISSING" "Erforderlicher Sicherheitsupdate und entsprechende Information fehlen nach Ablauf ihrer rechtlich bestimmten Leistungszeiten." patchMissing,
  showCase "STATUTORY-UPDATE-INFORMATION-MISSING" "Erforderliches Sicherheitsupdate wurde rechtzeitig verfügbar gemacht. Die Information der Verbraucherin wurde unterlassen." onlyNoticeMissing,
  showCase "STATUTORY-UPDATE-NOT-OVERDUE" "Die rechtlich bestimmten Zeitgrenzen für Update und Unterrichtung sind am Bewertungszeitpunkt noch nicht erreicht." forthcomingPatch,
  showCase "UPDATE-ENHANCEMENT-ONLY" "Eine Komforterweiterung ist zum Erhalt der Vertragsmäßigkeit nicht notwendig und wurde nicht vereinbart." notNecessary,
  showCase "UPDATE-OUTSIDE-EXPECTED-PERIOD" "Das Sicherheitsproblem entsteht nach Ablauf des anhand der gesetzlichen Maßstäbe festgestellten erwartbaren Zeitraums." periodEndedForPatch,
  showCase "UPDATE-DURING-CONTINUOUS-PROVISION" "Das erforderliche Sicherheitsupdate fällt in den vertraglichen Bereitstellungszeitraum des Dauerdienstes." ongoingPatch,
  showCase "UPDATE-DEVIATION-NARROW" "Nur die für das bezeichnete Merkmal erforderliche Bereitstellung der Aktualisierung wurde wirksam abbedungen. Die gesonderte Information fehlt." patchWaiverOnlyForRelease,
  showCase "PROMISED-EXTRA-UPDATE" "Ein nur vertraglich vereinbarter Zusatzupdate wurde innerhalb der vereinbarten Zeit nicht bereitgestellt." extraPromised,
  showCase "UPDATE-PROVIDED-AND-INFORMED" "Der Unternehmer stellt nach der einzelnen Bereitstellung das erforderliche Sicherheitsupdate bereit und informiert rechtzeitig." maintained,
  showCase "NONINSTALLATION-ONLY-CAUSE" "Ein nach einmaliger Bereitstellung später festgestellter konkreter Mangel beruht allein darauf, dass die Verbraucherin das ordnungsgemäß angebotene und erläuterte Update nicht fristgemäß installierte." releaseLimited,
  showCase "NONINSTALLATION-NO-WARNING" "Über die Verfügbarkeit des Updates wurde rechtzeitig unterrichtet. Auf Folgen unterlassener Installation wurde ausdrücklich nicht hingewiesen." noWarning,
  showCase "NONINSTALLATION-BAD-INSTRUCTIONS" "Die Nichtinstallation beruht auf der mangelhaften Installationsanleitung des Unternehmers." manualCaused,
  showCase "INSTALLATION-BEFORE-WARNING" "Die Verbraucherin installierte das bereits verfügbare Update korrekt, bevor der Unternehmer die Warnung erteilte." earlierInstallation,
  showCase "NONINSTALLATION-CAUSATION-OPEN" "Der konkrete Mangel und die Nichtinstallation sind belegt. Ob der Mangel allein auf dem fehlenden Update beruht, bleibt offen." disputedCause,
  showCase "INSTALLATION-TIME-OPEN" "Die rechtliche Bestimmung des Endes der angemessenen Installationsfrist fehlt." installationTimeOpen
]


theorem initial_provision_and_wrong_product :
    standard.hasEffect "conforming-provision-duty" = true ∧
    standard.hasEffect "individual-provision-reference" = true ∧
    standard.hasEffect "cumulative-product-conformity" = true ∧
    physical.hasEffect "cumulative-product-conformity" = true ∧
    wrong.hasEffect "wrong-digital-product-is-defect" = true ∧
    wrong.hasEffect "product-defect" = true := by decide

theorem continuous_requires_all_relevant_intervals :
    continuous.hasEffect "whole-continuous-period-conforms" = true ∧
    continuousGap.hasOpenFinding "whole-continuous-period-conforms" = true ∧
    continuousGap.hasOpenFinding "product-defect" = true ∧
    ongoing.hasEffect "cumulative-product-conformity" = true ∧
    ongoing.hasOpenFinding "whole-continuous-period-conforms" = true ∧
    continuousBadTail.hasEffect "product-defect" = true ∧
    overlapping.hasOpenFinding "product-defect" = true ∧
    overlapping.hasOpenFinding "whole-continuous-period-conforms" = true := by decide

theorem subjective_and_objective_requirements_are_cumulative :
    standard.hasEffect "agreed-quality" = true ∧ standard.hasEffect "contractual-purpose" = true ∧
    defectiveSubjective.hasEffect "ordinary-use" = true ∧ defectiveSubjective.hasNegativeFinding "contractual-purpose" = true ∧
    defectiveSubjective.hasEffect "product-defect" = true ∧ ordinaryFeatureMissing.hasEffect "agreed-quality" = true ∧
    ordinaryFeatureMissing.hasEffect "product-defect" = true ∧ accessoryPromised.hasNegativeFinding "agreed-equipment-instructions-support" = true ∧
    ignoredAccompaniments.hasNegativeFinding "expected-equipment-and-instructions" = true := by decide

theorem definitions_do_not_equate_technical_capabilities :
    properlyIntegrated.hasEffect "functionality" = true ∧ properlyIntegrated.hasEffect "compatibility" = true ∧
    properlyIntegrated.hasNegativeFinding "interoperability" = true ∧
    nonstandardInterop.hasEffect "interoperability" = true ∧ nonstandardInterop.hasNegativeFinding "compatibility" = true := by decide

theorem preview_is_a_precontractual_requirement :
    contractLesson.hasEffect "previous-preview-or-trial" = true ∧ contractLesson.hasEffect "product-defect" = true ∧
    latePreview.hasNegativeFinding "previous-preview-or-trial" = true ∧ latePreview.hasEffect "cumulative-product-conformity" = true := by decide

theorem public_statement_exceptions_keep_distinct_conditions :
    publicClaim.hasEffect "public-statement-relevant" = true ∧ publicClaim.hasEffect "product-defect" = true ∧
    unknownToTrader.hasEffect "unaware-public-statement-excepted" = true ∧ unknownToTrader.hasEffect "cumulative-product-conformity" = true ∧
    (correctedAt 4 .yes).hasEffect "corrected-public-statement-excepted" = true ∧
    (correctedAt 6 .yes).hasEffect "product-defect" = true ∧ (correctedAt 4 .no).hasEffect "product-defect" = true ∧
    immaterialStatement.hasEffect "uninfluential-public-statement-excepted" = true := by decide

theorem version_agreement_and_reference_date :
    (nonOrdinaryVersion "v1").hasEffect "cumulative-product-conformity" = true ∧
    (nonOrdinaryVersion "v2").hasEffect "latest-version-or-agreed-version" = true ∧
    (nonOrdinaryVersion "v2").hasEffect "product-defect" = true ∧ unsupportedOldVersion.hasEffect "product-defect" = true ∧
    unidentifiedVersionDate.hasOpenFinding "product-defect" = true := by decide

theorem integration_keeps_attribution_and_instructions_separate :
    properlyIntegrated.hasEffect "integration-definition-met" = true ∧ properlyIntegrated.hasEffect "digital-environment-component" = true ∧
    properlyIntegrated.hasEffect "proper-integration" = true ∧
    (wronglyIntegrated .no .no).hasEffect "independent-improper-integration" = true ∧
    (wronglyIntegrated .yes .no).hasEffect "product-defect" = true ∧
    (wronglyIntegrated .no .yes).hasEffect "product-defect" = true ∧ noIntegrationYet.hasOpenFinding "product-defect" = true := by decide

theorem third_party_rights_are_checked_in_each_required_use :
    rightsProblem.hasEffect "cumulative-product-conformity" = true ∧ rightsProblem.hasEffect "third-party-right-defect" = true ∧
    otherUseOnly.hasEffect "uses-free-of-third-party-rights" = true ∧ otherUseOnly.hasNegativeFinding "third-party-right-defect" = true ∧
    openRights.hasOpenFinding "third-party-right-defect" = true ∧ rightsDeviation.hasEffect "uses-free-of-third-party-rights" = true := by decide

theorem deviation_is_early_express_separate_and_specific :
    validDeviation.hasEffect "feature-specific-permitted-deviation" = true ∧ validDeviation.hasEffect "cumulative-product-conformity" = true ∧
    (deviating { featureAgreement with notice := occurred "Verspätet" 3, agreement := occurred "Zustimmung" 4 }).hasEffect "product-defect" = true ∧
    (deviating { featureAgreement with agreedExpressly := .no }).hasEffect "product-defect" = true ∧
    (deviating { featureAgreement with separatelyAgreed := .no }).hasEffect "product-defect" = true ∧
    (deviating { featureAgreement with feature := "Offline-Anmeldung" }).hasEffect "product-defect" = true ∧
    hCannotWaiveSubjective.hasEffect "product-defect" = true := by decide

theorem statutory_and_promised_updates_are_distinct :
    patchMissing.hasEffect "required-update-and-information" = true ∧ patchMissing.hasEffect "security-update-is-required" = true ∧
    patchMissing.hasEffect "expected-update-period" = true ∧ patchMissing.hasEffect "product-defect" = true ∧
    forthcomingPatch.hasEffect "objective-update-conformity" = true ∧ notNecessary.hasNegativeFinding "required-update-and-information" = true ∧
    periodEndedForPatch.hasNegativeFinding "required-update-and-information" = true ∧
    ongoingPatch.hasEffect "continuous-update-period" = true ∧ extraPromised.hasEffect "product-defect" = true ∧
    extraPromised.hasNegativeFinding "required-update-and-information" = true := by decide

theorem lawful_release_alone_does_not_discharge_information :
    maintained.hasEffect "objective-update-conformity" = true ∧
    onlyNoticeMissing.hasEffect "product-defect" = true ∧
    patchWaiverOnlyForRelease.hasEffect "feature-specific-permitted-deviation" = true ∧
    patchWaiverOnlyForRelease.hasEffect "product-defect" = true := by decide

theorem noninstallation_exception_does_not_remove_existing_defect :
    releaseLimited.hasEffect "update-warning-and-consequences" = true ∧
    releaseLimited.hasEffect "no-causative-faulty-instructions" = true ∧
    releaseLimited.hasEffect "product-defect-at-claimed-installation-time" = true ∧
    releaseLimited.hasEffect "noninstallation-liability-exception" = true ∧
    noWarning.hasNegativeFinding "noninstallation-liability-exception" = true ∧
    manualCaused.hasNegativeFinding "noninstallation-liability-exception" = true ∧
    earlierInstallation.hasNegativeFinding "noninstallation-liability-exception" = true ∧
    disputedCause.hasOpenFinding "noninstallation-liability-exception" = true ∧
    installationTimeOpen.hasOpenFinding "noninstallation-liability-exception" = true := by decide

end Examples

theorem different_feature_cannot_be_covered_by_agreement (agreement : FeatureNotice) (c : SupplyContext)
    (unit : UnitRef) (entry : RequirementCheck) (feature : String)
    (identified : entry.feature = some feature) (different : (feature == agreement.feature) = false) :
    (agreement.compliesWithinDeviation c unit entry).established false = true := by
  simp [FeatureNotice.compliesWithinDeviation, identified, different, Guard.established, Guard.all, Guard.check]

theorem empty_timeline_does_not_cover_nonempty_interval (p : Interval) (h : p.starts < p.endsBefore) :
    coversInterval p [] = false := by
  simp [coversInterval, Interval.wellFormed, Nat.not_le.mpr h]

def package : Package :=
  ⟨"digital-product-conformity", "Beschaffenheit, Rechtsmängel und Aktualisierung digitaler Produkte nach §§ 327d–327h BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductConformity
