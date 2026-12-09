import GermanLegalLean.Statutes.BGB.ElectronicConsumerContracts

namespace GermanLegalLean.BGB.ConsumerTerminationAndPlatforms

open PerformanceBreach (Occurrence Record)

abbrev premiseSource := "bgb.312k.1.1.cancellable-online-contract"
abbrev stricterSource := "bgb.312k.1.2.1.statutory-form-exception"
abbrev financeSource := "bgb.312k.1.2.2.financial-exception"
abbrev cancelButtonSource := "bgb.312k.2.1.termination-button"
abbrev cancelCaptionSource := "bgb.312k.2.2.first-caption"
abbrev confirmPageSource := "bgb.312k.2.3.confirmation-page"
abbrev kindSource := "bgb.312k.2.3.1.a.termination-kind-and-reason"
abbrev identifierSource := "bgb.312k.2.3.1.b.consumer-identity"
abbrev contractSource := "bgb.312k.2.3.1.c.contract-identification"
abbrev endingSource := "bgb.312k.2.3.1.d.requested-ending"
abbrev contactSource := "bgb.312k.2.3.1.e.confirmation-address"
abbrev confirmButtonSource := "bgb.312k.2.3.2.confirmation-button"
abbrev availabilitySource := "bgb.312k.2.4.continuous-access"
abbrev saveSource := "bgb.312k.3.1.storage"
abbrev immediateReplySource := "bgb.312k.4.1.confirmation-content"
abbrev presumedReceiptSource := "bgb.312k.4.2.presumed-receipt"
abbrev defaultEndSource := "bgb.312k.5.1.earliest-ending"
abbrev noPeriodSource := "bgb.312k.6.1.no-notice-period"
abbrev extraordinarySource := "bgb.312k.6.2.extraordinary-unaffected"
abbrev marketplaceInfoSource := "bgb.312l.1.1.marketplace-information"
abbrev marketplaceSource := "bgb.312l.2.1.marketplace-definition"
abbrev operatorSource := "bgb.312l.3.1.marketplace-operator"
abbrev deviationSource := "bgb.312m.1.1.no-adverse-deviation"
abbrev bypassSource := "bgb.312m.1.2.circumvention"
abbrev burdenSource := "bgb.312m.2.1.burden-of-information"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def named (source label id : String) : Guard := fact source label (if id.isEmpty then .unknown else .yes)

structure WebsiteOffer where
  electronic : ElectronicConsumerContracts.ElectronicOffer := {}
  sameCategoryCanBeConcludedOnWebsite : Evidence := .unknown
  continuingContract : Evidence := .unknown
  businessSuppliesForConsideration : Evidence := .unknown
  exclusivelyStricterStatutoryCancellationForm : Evidence := .unknown
  deriving Repr

def WebsiteOffer.stricter (offer : WebsiteOffer) : Guard :=
  fact stricterSource "Gesetz sieht für die Kündigung ausschließlich eine strengere Form als Textform vor"
    offer.exclusivelyStricterStatutoryCancellationForm

structure Accessibility where
  continuallyAvailable : Evidence := .unknown
  directlyAccessible : Evidence := .unknown
  easilyAccessible : Evidence := .unknown
  deriving Repr

def Accessibility.meets (access : Accessibility) (which : String) : Guard := .all [
  fact availabilitySource (which ++ " ist ständig verfügbar") access.continuallyAvailable,
  fact availabilitySource (which ++ " ist unmittelbar zugänglich") access.directlyAccessible,
  fact availabilitySource (which ++ " ist leicht zugänglich") access.easilyAccessible]

structure InputControl where
  asksFor : Evidence := .unknown
  permitsEntering : Evidence := .unknown
  deriving Repr

def InputControl.meets (control : InputControl) (field source : String) : Guard := .all [
  fact source ("Bestätigungsseite fordert die Angabe zu " ++ field) control.asksFor,
  fact source ("Bestätigungsseite ermöglicht die Angabe zu " ++ field) control.permitsEntering]

structure WebsiteControls where
  website : String := ""
  observedForEvaluation : Evidence := .unknown
  terminationButton : Option ElectronicConsumerContracts.Button := none
  hasTerminationButton : Evidence := .unknown
  acceptsOrdinary : Evidence := .unknown
  acceptsExtraordinary : Evidence := .unknown
  leadsDirectlyToConfirmationPage : Evidence := .unknown
  hasConfirmationPage : Evidence := .unknown
  kind : InputControl := {}
  reasonForExtraordinary : InputControl := {}
  identity : InputControl := {}
  contract : InputControl := {}
  desiredEnd : InputControl := {}
  contactForConfirmation : InputControl := {}
  hasConfirmationButton : Evidence := .unknown
  confirmationButton : Option ElectronicConsumerContracts.Button := none
  forwardsDeclarationOnClick : Evidence := .unknown
  terminationAccess : Accessibility := {}
  confirmationPageAccess : Accessibility := {}
  confirmationButtonAccess : Accessibility := {}
  deriving Repr

def WebsiteControls.identified (state : WebsiteControls) (offeredSite : String) : Guard := .all [
  named premiseSource "Für die Kündigung geprüfte Webseite bezeichnet" state.website,
  .check "Geprüfte Kündigungsoberfläche gehört zur bezeichneten Webseite" (state.website == offeredSite),
  fact premiseSource "Beobachtung deckt die Gestaltung und Zugänglichkeit im maßgeblichen Prüfzeitpunkt ab"
    state.observedForEvaluation]

private def caption (button : Option ElectronicConsumerContracts.Button) (present : Evidence) (words source : String) : Guard :=
  .all [fact source "Die bezeichnete Schaltfläche ist vorhanden" present,
    match button with
    | none => fact source "Konkrete Beschriftung der Schaltfläche" .unknown
    | some label => label.complies words source]

def WebsiteControls.firstCaption (state : WebsiteControls) : Guard :=
  caption state.terminationButton state.hasTerminationButton "Verträge hier kündigen" cancelCaptionSource

def WebsiteControls.secondCaption (state : WebsiteControls) : Guard :=
  caption state.confirmationButton state.hasConfirmationButton "jetzt kündigen" confirmButtonSource

def WebsiteControls.entry (state : WebsiteControls) : Guard := .all [
  fact cancelButtonSource "Kündigungsschaltfläche ist vorhanden" state.hasTerminationButton,
  fact cancelButtonSource "Abgabe von Erklärungen zur ordentlichen Kündigung möglich" state.acceptsOrdinary,
  fact cancelButtonSource "Abgabe von Erklärungen zur außerordentlichen Kündigung möglich" state.acceptsExtraordinary]

def WebsiteControls.destination (state : WebsiteControls) : Guard := .all [
  fact confirmPageSource "Bestätigungsseite ist vorhanden" state.hasConfirmationPage,
  fact confirmPageSource "Kündigungsschaltfläche führt unmittelbar zu dieser Bestätigungsseite"
    state.leadsDirectlyToConfirmationPage]

def WebsiteControls.kindField (state : WebsiteControls) : Guard := .all [
  state.kind.meets "Art der Kündigung" kindSource,
  state.reasonForExtraordinary.meets "Grund im Fall außerordentlicher Kündigung" kindSource]

def WebsiteControls.identityField (state : WebsiteControls) : Guard :=
  state.identity.meets "eindeutiger Identifizierbarkeit des Verbrauchers" identifierSource

def WebsiteControls.contractField (state : WebsiteControls) : Guard :=
  state.contract.meets "eindeutiger Bezeichnung des Vertrags" contractSource

def WebsiteControls.endingField (state : WebsiteControls) : Guard :=
  state.desiredEnd.meets "angestrebtem Beendigungszeitpunkt" endingSource

def WebsiteControls.contactField (state : WebsiteControls) : Guard :=
  state.contactForConfirmation.meets "schneller elektronischer Übermittlung der Bestätigung an den Verbraucher" contactSource

def WebsiteControls.finalButton (state : WebsiteControls) : Guard := .all [state.secondCaption,
  fact confirmButtonSource "Betätigung der Bestätigungsschaltfläche gibt die Kündigungserklärung ab"
    state.forwardsDeclarationOnClick]

def WebsiteControls.allAccessible (state : WebsiteControls) : Guard := .all [
  state.terminationAccess.meets "Kündigungsschaltfläche",
  state.confirmationPageAccess.meets "Bestätigungsseite",
  state.confirmationButtonAccess.meets "Bestätigungsschaltfläche"]

def WebsiteControls.complies (state : WebsiteControls) : Guard := .all [
  state.entry, state.firstCaption, state.destination, state.kindField, state.identityField, state.contractField,
  state.endingField, state.contactField, state.finalButton, state.allAccessible]

inductive EndChoice where
  | specified (whenEnds : Tick) | noDate | unknown | disputed
  deriving Repr

structure Submission where
  event : Occurrence
  declarationId : String
  customer : String
  contract : String
  sameWebsite : Evidence := .unknown
  throughConfirmationButton : Evidence := .unknown
  expressesTermination : Evidence := .unknown
  requestedEnd : EndChoice := .unknown
  contraryIntentForDefaultEnding : Evidence := .unknown
  deriving Repr

def Submission.bound (submission : Submission) (context : ConsumerContractScope.Facts) : Guard := .all [
  submission.event.observed context.asOf "Kündigungserklärung in diesem Bestätigungsablauf abgegeben" [confirmButtonSource],
  named confirmButtonSource "Kündigungserklärung eindeutig bezeichnet" submission.declarationId,
  .check "Erklärung betrifft genau den bestehenden Vertrag des Verbrauchers"
    (submission.customer == context.contract.customer && submission.contract == context.contract.id &&
      context.contract.atTime ≤ submission.event.atTime),
  fact confirmButtonSource "Erklärung wurde über die einschlägige Webseite abgegeben" submission.sameWebsite,
  fact confirmButtonSource "Bestätigungsschaltfläche wurde für diese Erklärung betätigt" submission.throughConfirmationButton,
  fact confirmButtonSource "Konkrete abgegebene Erklärung ist eine Kündigungserklärung" submission.expressesTermination]

def Submission.dateAbsent (submission : Submission) : Guard :=
  fact defaultEndSource "Der Verbraucher hat keinen Zeitpunkt für das Ende angegeben" (match submission.requestedEnd with
    | .noDate => .yes | .specified _ => .no | .unknown => .unknown | .disputed => .disputed)

structure SavedDeclaration where
  cancellationCanBeSaved : Evidence := .unknown
  containsDateAndTimeOfSubmission : Evidence := .unknown
  identifiesButtonSubmission : Evidence := .unknown
  durableMedium : Evidence := .unknown
  deriving Repr

def SavedDeclaration.meets (saved : SavedDeclaration) : Guard := .all [
  fact saveSource "Konkrete Kündigungserklärung kann vom Verbraucher gespeichert werden" saved.cancellationCanBeSaved,
  fact saveSource "Speicherung enthält Datum und Uhrzeit der Abgabe" saved.containsDateAndTimeOfSubmission,
  fact saveSource "Bei Wiedergabe ist die Betätigung der Bestätigungsschaltfläche als Abgabeweg erkennbar" saved.identifiesButtonSubmission,
  fact saveSource "Speicherung auf einem rechtlich dauerhaften Datenträger" saved.durableMedium]

structure Receipt where
  event : Occurrence
  declarationId : String
  /-- Feststellung des maßgeblichen ersten Zugangs genau dieser Erklärung. -/
  actualAccessLegallyEstablished : Evidence := .unknown
  deriving Repr

structure ElectronicConfirmation where
  event : Occurrence
  declarationId : String
  sender : String
  recipient : String
  electronic : Evidence := .unknown
  confirmedImmediatelyAfterAccess : Evidence := .unknown
  includesContent : Evidence := .unknown
  includesAccessDateAndTime : Evidence := .unknown
  includesRequestedEnd : Evidence := .unknown
  document : Form.DeclarationFacts := {}
  deriving Repr

def ElectronicConfirmation.meets (confirmation : ElectronicConfirmation) (submission : Submission)
    (context : ConsumerContractScope.Facts) : Guard := .all [
  confirmation.event.observed context.asOf "Bestätigung dem Verbraucher elektronisch zur Verfügung gestellt" [immediateReplySource],
      .check "Bestätigung stammt vom Unternehmer und betrifft die Kündigung des konkret bezeichneten Verbrauchers"
    (confirmation.sender == context.contract.business && confirmation.recipient == submission.customer &&
      confirmation.declarationId == submission.declarationId && submission.event.atTime ≤ confirmation.event.atTime),
  fact immediateReplySource "Bestätigung erfolgte auf elektronischem Wege" confirmation.electronic,
  Form.textForm { declarations := .single confirmation.document },
  fact immediateReplySource "Bestätigung erfolgte rechtlich sofort nach dem Zugang" confirmation.confirmedImmediatelyAfterAccess,
  fact immediateReplySource "Bestätigung gibt den Inhalt dieser Kündigungserklärung wieder" confirmation.includesContent,
  fact immediateReplySource "Bestätigung gibt Datum und Uhrzeit des Zugangs wieder" confirmation.includesAccessDateAndTime,
  fact immediateReplySource "Bestätigung enthält den angestrebten Beendigungszeitpunkt" confirmation.includesRequestedEnd]

structure CancellationProcess where
  submission : Record Submission := {}
  receipt : Record Receipt := {}
  accessPresumptionRebutted : Evidence := .unknown
  storage : SavedDeclaration := {}
  confirmation : Record ElectronicConfirmation := {}
  earliestPossibleEnd : Option Tick := none
  earliestEndLegallyDetermined : Evidence := .unknown
  independentExtraordinaryRight : Evidence := .unknown
  deriving Repr

def Receipt.qualifies (access : Receipt) (submission : Submission) (asOf : Tick) : Guard := .all [
  access.event.observed asOf "Tatsächlicher Zugang der Kündigung" [immediateReplySource],
  .check "Zugang gehört zur Kündigung und liegt frühestens bei deren Abgabe"
    (access.declarationId == submission.declarationId && submission.event.atTime ≤ access.event.atTime),
  fact immediateReplySource "Erster rechtlich erheblicher Zugang unabhängig von der Vermutung festgestellt"
    access.actualAccessLegallyEstablished]

def CancellationProcess.actualAccess (process : CancellationProcess) (submission : Submission) (asOf : Tick) : Guard :=
  process.receipt.guard "Gesondert belegter Zugang der konkreten Kündigungserklärung" [immediateReplySource]
    (·.qualifies submission asOf)

def CancellationProcess.rebuttal (process : CancellationProcess) : Guard :=
  fact presumedReceiptSource "Belege widerlegen unmittelbaren Zugang derselben Kündigungserklärung" process.accessPresumptionRebutted

inductive SoftwareKind where
  | website | partOfWebsite | application | otherSoftware | notSoftware | unknown | disputed
  deriving Repr

def SoftwareKind.qualifies : SoftwareKind → Evidence
  | .website | .partOfWebsite | .application | .otherSoftware => .yes
  | .notSoftware => .no | .unknown => .unknown | .disputed => .disputed

inductive SellerDeclaration where
  | entrepreneur | nonentrepreneur | unknown | disputed
  deriving Repr

inductive MarketplaceItem where
  | rankingCriteria | rankingRelativeWeights | providersInComparison | connectedUndertakings
  | sellerDeclaration | nonconsumerProtectionNotice | useOfOperatorAndNoClaims | ticketPrice
  deriving BEq, Repr

def MarketplaceItem.id : MarketplaceItem → String
  | .rankingCriteria => "ranking-criteria" | .rankingRelativeWeights => "ranking-weights"
  | .providersInComparison => "comparison-providers" | .connectedUndertakings => "connected-undertakings"
  | .sellerDeclaration => "seller-declaration" | .nonconsumerProtectionNotice => "seller-nonentrepreneur"
  | .useOfOperatorAndNoClaims => "operator-performance" | .ticketPrice => "resale-ticket-price"

def MarketplaceItem.label : MarketplaceItem → String
  | .rankingCriteria => "Hauptparameter des Rankings (Art. 246d § 1 Nr. 1 Buchstabe a EGBGB)"
  | .rankingRelativeWeights => "relative Gewichtung der Hauptparameter des Rankings (Art. 246d § 1 Nr. 1 Buchstabe b EGBGB)"
  | .providersInComparison => "beim Vergleich berücksichtigte Anbieter (Art. 246d § 1 Nr. 2 EGBGB)"
  | .connectedUndertakings => "Verbindung von Betreiber und Anbieter nach § 15 AktG (Art. 246d § 1 Nr. 3 EGBGB)"
  | .sellerDeclaration => "Unternehmereigenschaft nach der Eigenerklärung des Anbieters (Art. 246d § 1 Nr. 4 EGBGB)"
  | .nonconsumerProtectionNotice => "Hinweis auf fehlendes besonderes Verbraucherrecht nach Eigenerklärung des Nichtunternehmers (Art. 246d § 1 Nr. 5 EGBGB)"
  | .useOfOperatorAndNoClaims => "Mitwirkung des Betreibers bei Erfüllung und Fehlen gerade dadurch begründeter eigener Vertragsansprüche (Art. 246d § 1 Nr. 6 EGBGB)"
  | .ticketPrice => "Veranstalterpreis bei erneut verkaufter Eintrittsberechtigung nach Angaben des Anbieters (Art. 246d § 1 Nr. 7 EGBGB)"

def MarketplaceItem.all : List MarketplaceItem := [.rankingCriteria, .rankingRelativeWeights, .providersInComparison,
  .connectedUndertakings, .sellerDeclaration, .nonconsumerProtectionNotice, .useOfOperatorAndNoClaims, .ticketPrice]

def MarketplaceItem.needsAccessibleSection : MarketplaceItem → Bool
  | .rankingCriteria | .rankingRelativeWeights | .providersInComparison => true | _ => false

structure MarketplaceInformation where
  item : MarketplaceItem
  event : Occurrence
  contentProvidedAsRequired : Evidence := .unknown
  clearAndIntelligible : Evidence := .unknown
  appropriateToDistanceMedium : Evidence := .unknown
  inDedicatedSectionOfInterface : Evidence := .unknown
  directlyAccessibleFromOffers : Evidence := .unknown
  easilyAccessibleFromOffers : Evidence := .unknown
  deriving Repr

structure Marketplace where
  id : String := ""
  operator : String := ""
  software : SoftwareKind := .unknown
  softwareRunByOrForBusiness : Evidence := .unknown
  enablesConsumersDistanceContractsWithOtherBusinesses : Evidence := .unknown
  enablesConsumersDistanceContractsWithOtherConsumers : Evidence := .unknown
  makesMarketplaceAvailableToConsumers : Evidence := .unknown
  addressedPersonUsingMarketplaceIsConsumer : Evidence := .unknown
  whoseDeclaration : Record Occurrence := {}
  searchRankedResultsShown : Evidence := .unknown
  comparisonResultsShown : Evidence := .unknown
  connectedUnder15AktG : Evidence := .unknown
  sellerDeclared : SellerDeclaration := .unknown
  sellerUsesOperatorForContractPerformance : Evidence := .unknown
  resaleOfEventAdmission : Evidence := .unknown
  documentation : List MarketplaceInformation := []
  recordsComplete : Evidence := .unknown
  deriving Repr

def Marketplace.qualifies (market : Marketplace) : Guard := .all [
  named marketplaceSource "Untersuchter Dienst eindeutig bezeichnet" market.id,
  fact marketplaceSource "Dienst ermöglicht Abschlüsse mithilfe von Software" market.software.qualifies,
  fact marketplaceSource "Unternehmer oder ein von ihm eingeschalteter Betreiber betreibt die Software" market.softwareRunByOrForBusiness,
  .any [fact marketplaceSource "Software ermöglicht Verbrauchern Fernabsatzverträge mit anderen Unternehmern"
      market.enablesConsumersDistanceContractsWithOtherBusinesses,
    fact marketplaceSource "Software ermöglicht Verbrauchern Fernabsatzverträge mit Verbrauchern als anderen Vertragsparteien"
      market.enablesConsumersDistanceContractsWithOtherConsumers]]

def Marketplace.isOperator (market : Marketplace) (context : ConsumerContractScope.Facts) : Guard := .all [
  market.qualifies, context.trader,
  named operatorSource "Der konkrete Betreiber ist bezeichnet" market.operator,
  .check "Geprüft wird der diese Plattform bereitstellende Unternehmer" (market.operator == context.contract.business),
  fact operatorSource "Unternehmer stellt diesen Online-Marktplatz für Verbraucher zur Verfügung"
    market.makesMarketplaceAvailableToConsumers]

def Marketplace.required (market : Marketplace) : MarketplaceItem → Guard
  | .rankingCriteria | .rankingRelativeWeights =>
    fact marketplaceInfoSource "Marktplatz präsentiert gerankte Ergebnisse einer Suchanfrage des Verbrauchers" market.searchRankedResultsShown
  | .providersInComparison => fact marketplaceInfoSource "Marktplatz präsentiert das Ergebnis eines Anbieter- oder Produktvergleichs"
      market.comparisonResultsShown
  | .connectedUndertakings => fact marketplaceInfoSource "Betreiber und konkreter Anbieter sind nach § 15 AktG verbunden"
      market.connectedUnder15AktG
  | .sellerDeclaration => .top
  | .nonconsumerProtectionNotice => fact marketplaceInfoSource "Anbieter erklärt gegenüber dem Betreiber, kein Unternehmer zu sein"
      (match market.sellerDeclared with | .nonentrepreneur => .yes | .entrepreneur => .no | .unknown => .unknown | .disputed => .disputed)
  | .useOfOperatorAndNoClaims => fact marketplaceInfoSource "Anbieter bedient sich des Betreibers bei der Vertragserfüllung"
      market.sellerUsesOperatorForContractPerformance
  | .ticketPrice => fact marketplaceInfoSource "Anbieter will eine Eintrittsberechtigung für eine Veranstaltung weiterverkaufen"
      market.resaleOfEventAdmission

def MarketplaceInformation.meets (info : MarketplaceInformation) (market : Marketplace) (asOf : Tick) : Guard := .all [
  info.event.observed asOf "Einschlägige Information auf dem Marktplatz bereitgestellt" [marketplaceInfoSource],
  fact marketplaceInfoSource ("Vollständiger rechtlich erforderlicher Inhalt zu " ++ info.item.label) info.contentProvidedAsRequired,
  fact marketplaceInfoSource "Information klar und verständlich" info.clearAndIntelligible,
  fact marketplaceInfoSource "Darstellung dem Fernkommunikationsmittel angepasst" info.appropriateToDistanceMedium,
  market.whoseDeclaration.guard "Verbraucher-Vertragserklärung für dieses Drittangebot" [marketplaceInfoSource] fun declaration => .all [
    declaration.observed asOf "Verbraucher-Vertragserklärung abgegeben" [marketplaceInfoSource],
    .check "Unterrichtung vor Abgabe der Verbraucher-Vertragserklärung" (info.event.atTime < declaration.atTime)],
  if info.item.needsAccessibleSection then .all [
    fact marketplaceInfoSource "Information steht in dem bezeichneten Bereich der Online-Oberfläche" info.inDedicatedSectionOfInterface,
    fact marketplaceInfoSource "Bereich ist von der Angebots-Webseite unmittelbar zugänglich" info.directlyAccessibleFromOffers,
    fact marketplaceInfoSource "Bereich ist von der Angebots-Webseite leicht zugänglich" info.easilyAccessibleFromOffers]
  else .top]

def Marketplace.provided (market : Marketplace) (it : MarketplaceItem) (asOf : Tick) : Guard := .any [
  .any ((market.documentation.filter (·.item == it)).map (·.meets market asOf)),
  fact marketplaceInfoSource ("Weitere Erfüllungsfeststellung zu " ++ it.label) (absentEvidence market.recordsComplete)]

inductive ProtectionKind where
  | information | otherSubtitleRule | outsideSubtitle | unknown | disputed
  deriving Repr

structure RuleContext where
  citation : String := ""
  kind : ProtectionKind := .unknown
  independentlyApplies : Evidence := .unknown
  isConsumerOrCustomerProtected : Evidence := .unknown
  lawPermitsDifferentTreatment : Evidence := .unknown
  deriving Repr

def RuleContext.protectionAtStake (rule : RuleContext) (source : String) : Guard := .all [
  named source "Betroffene Vorschrift und konkreter Umfang bezeichnet" rule.citation,
  fact source "Vorschrift gehört zum Untertitel über Verbraucherverträge und besondere Vertriebsformen" (match rule.kind with
    | .information | .otherSubtitleRule => .yes | .outsideSubtitle => .no | .unknown => .unknown | .disputed => .disputed),
  fact source "Bezeichneter Verbraucher oder Kunde fällt in den Schutzzweck der Vorschrift" rule.isConsumerOrCustomerProtected]

def RuleContext.covers (rule : RuleContext) (source : String) : Guard := .all [rule.protectionAtStake source,
  fact source "Bezeichnete Vorschrift ist für diesen Gegenstand nach ihren Voraussetzungen rechtlich einschlägig"
    rule.independentlyApplies]

def RuleContext.opening (rule : RuleContext) (source : String) : Guard :=
  fact source "Eine gesetzliche Sonderregel erlaubt gerade diese Abweichung oder Gestaltung" rule.lawPermitsDifferentTreatment

structure Protection where
  rule : RuleContext := {}
  adverseDeviationAgreed : Evidence := .unknown
  usedAnotherArrangement : Evidence := .unknown
  legallyCircumventsThisProtection : Evidence := .unknown
  deriving Repr

structure Facts where
  scope : ConsumerContractScope.Facts
  offer : WebsiteOffer := {}
  website : WebsiteControls := {}
  process : CancellationProcess := {}
  marketplace : Marketplace := {}
  protection : Protection := {}
  deriving Repr

def Facts.electronicOffer (facts : Facts) : Guard := .all [facts.scope.base, facts.scope.trader,
  fact premiseSource "Über die Webseite angebotener Vertragstyp betrifft Warenlieferung oder Dienstleistungen"
    facts.offer.electronic.performance.qualifies,
  fact premiseSource "Angebotener Abschluss nutzt einen digitalen Dienst nach § 1 Abs. 4 Nr. 1 DDG"
    facts.offer.electronic.serviceCoveredByDDG,
  fact premiseSource "Die Webseite bietet Verbrauchern einen elektronischen Bestellweg an"
    facts.offer.electronic.storefront.offersElectronicOrdersToConsumers]

def Facts.financeException (facts : Facts) : Guard :=
  .any [facts.offer.electronic.storefront.forFinance, facts.scope.financeKind.guard]

def Facts.kContractType (facts : Facts) : Guard := .all [facts.electronicOffer,
  facts.offer.electronic.storefront.website premiseSource,
  fact premiseSource "Webseite ermöglicht Verbrauchern den Abschluss des bezeichneten Vertragstyps"
    facts.offer.sameCategoryCanBeConcludedOnWebsite,
  fact premiseSource "Dieser Vertrag begründet ein Dauerschuldverhältnis" facts.offer.continuingContract,
  fact premiseSource "Der Unternehmer wird dadurch zu einer entgeltlichen Leistung verpflichtet"
    facts.offer.businessSuppliesForConsideration,
  .deny facts.scope.travelContract]

def Facts.kScope (facts : Facts) : Guard := .all [facts.kContractType,
  .deny facts.offer.stricter, .deny facts.financeException]

def Facts.kExisting (facts : Facts) : Guard := .all [facts.kScope, facts.scope.consumer, facts.scope.closed]

def Facts.interfaceEvaluated (facts : Facts) : Guard :=
  facts.website.identified facts.offer.electronic.storefront.id

def Facts.kInterfaceCompliant (facts : Facts) : Guard :=
  .all [facts.kScope, facts.interfaceEvaluated, facts.website.complies]

def Facts.cancelWithoutNotice (facts : Facts) : Guard :=
  .all [facts.kExisting, facts.interfaceEvaluated, .deny facts.website.complies]

def Facts.kSubmission (facts : Facts) (label source : String) (test : Submission → Guard) : Guard := .all [
  facts.kExisting, facts.process.submission.guard label [source] fun submission =>
    .all [submission.bound facts.scope, test submission]]

def Facts.accessPresumed (facts : Facts) : Guard := facts.kSubmission
  "Auslösung der gesetzlichen Zugangsvermutung" presumedReceiptSource (fun _ => .top)

def Facts.immediateAccessByPresumption (facts : Facts) : Guard := .all [facts.accessPresumed, .deny facts.process.rebuttal]

def Facts.confirmationDue (facts : Facts) : Guard := facts.kSubmission "Zu bestätigende Kündigung" immediateReplySource fun submission =>
  .any [facts.process.actualAccess submission facts.scope.asOf, .deny facts.process.rebuttal]

def Facts.confirmationMeets (facts : Facts) : Guard := .all [facts.confirmationDue,
  facts.kSubmission "Bestätigung für diese Kündigung" immediateReplySource fun submission =>
    facts.process.confirmation.guard "Bestätigung des Unternehmers" [immediateReplySource]
      (fun confirmation => .all [confirmation.meets submission facts.scope,
        .any [facts.process.actualAccess submission confirmation.event.atTime, .deny facts.process.rebuttal]])]

def Submission.defaultsToEarliest (submission : Submission) : Guard := .all [submission.dateAbsent,
    .deny (fact defaultEndSource "Ein abweichender rechtlich ermittelter Beendigungswille verdrängt die Zweifelsregel"
      submission.contraryIntentForDefaultEnding)]

def Facts.defaultEnding (facts : Facts) : Guard := facts.kSubmission
  "Kündigung ohne angegebenes Vertragsende" defaultEndSource Submission.defaultsToEarliest

def Facts.earliestEnding (facts : Facts) : Guard := facts.kSubmission
  "Kündigung ohne angegebenes Vertragsende" defaultEndSource fun submission => .all [
    submission.defaultsToEarliest,
    fact defaultEndSource "Der frühestmögliche Beendigungszeitpunkt wurde nach den im Fall anwendbaren Regeln bestimmt"
      facts.process.earliestEndLegallyDetermined,
    match facts.process.earliestPossibleEnd with
    | none => fact defaultEndSource "Konkrete Zeitmarke des frühestmöglichen Beendigungszeitpunkts angegeben" .unknown
    | some ending =>
      let accessByEnd := match facts.process.receipt.selected with
        | some access =>
          let found := access.qualifies submission facts.scope.asOf
          if found.established then .all [found,
            .check s!"Beendigungszeitpunkt t={ending} liegt frühestens beim belegten Zugang t={access.event.atTime}"
              (access.event.atTime ≤ ending)]
          else .deny facts.process.rebuttal
        | none => .deny facts.process.rebuttal
      .all [.check s!"Beendigungszeitpunkt t={ending} liegt frühestens bei Abgabe t={submission.event.atTime}"
          (submission.event.atTime ≤ ending), accessByEnd]]

def Facts.marketplaceDuty (facts : Facts) : Guard := .all [facts.scope.base, .deny facts.scope.travelContract,
  facts.marketplace.isOperator facts.scope, facts.scope.consumer,
  fact marketplaceInfoSource "Konkret adressierter Nutzer des Marktplatzes ist Verbraucher"
    facts.marketplace.addressedPersonUsingMarketplaceIsConsumer]

def Facts.adverseDeviationBlocked (facts : Facts) : Guard := .all [facts.protection.rule.covers deviationSource,
  fact deviationSource "Vereinbarung weicht zum Nachteil des betroffenen Verbrauchers oder Kunden ab" facts.protection.adverseDeviationAgreed,
  .deny (facts.protection.rule.opening deviationSource)]

def Facts.remainsApplicableAgainstBypass (facts : Facts) : Guard := .all [facts.protection.rule.protectionAtStake bypassSource,
  fact bypassSource "Eine andere rechtliche oder tatsächliche Gestaltung wird eingesetzt" facts.protection.usedAnotherArrangement,
  fact bypassSource "Diese Gestaltung umgeht gerade den benannten Schutz" facts.protection.legallyCircumventsThisProtection,
  .deny (facts.protection.rule.opening bypassSource)]

def Facts.informationBurden (facts : Facts) : Guard := .all [facts.scope.trader,
  .any [facts.scope.consumer, facts.scope.travelContract],
  .any [facts.protection.rule.covers burdenSource, facts.remainsApplicableAgainstBypass],
  fact burdenSource "Die bezeichnete Vorschrift regelt eine Informationspflicht des Unternehmers" (match facts.protection.rule.kind with
    | .information => .yes | .otherSubtitleRule | .outsideSubtitle => .no | .unknown => .unknown | .disputed => .disputed)]

inductive Effect where
  | duty (description : String)
  | compliance (description : String)
  | scope (description : String)
  | receiptPresumed
  | dateDefault (time : Option Tick)
  | noNoticeRequired
  | coveredMarketplace
  | disclosure (item : MarketplaceItem) (satisfied : Bool)
  | deviationBlocked (citation : String)
  | protectionExtends (citation : String)
  | businessBurden (citation : String)
  deriving Repr

def Effect.render : Effect → String
  | .duty text | .compliance text | .scope text => text
  | .receiptPresumed => "Der Zugang unmittelbar nach Abgabe durch Betätigen der Bestätigungsschaltfläche wird vermutet"
  | .dateDefault (some time) => s!"Für eine wirksame Kündigung ohne Datumsangabe ist im Zweifel der rechtlich frühestmögliche Zeitpunkt t={time} maßgeblich"
  | .dateDefault none => "Für eine wirksame Kündigung ohne Datumsangabe ist im Zweifel der rechtlich frühestmögliche Zeitpunkt maßgeblich. Die konkrete Zeitmarke ist gesondert festzustellen"
  | .noNoticeRequired => "Verbraucher kann den bezeichneten Vertrag nach § 312k Abs. 6 Satz 1 jederzeit ohne Einhaltung einer Kündigungsfrist kündigen"
  | .coveredMarketplace => "Der bezeichnete Dienst ist ein Online-Marktplatz nach § 312l Abs. 2"
  | .disclosure item false => "Betreiber muss informieren über " ++ item.label
  | .disclosure item true => "Erfüllung der geprüften Angaben zu " ++ item.label ++ " ist belegt"
  | .deviationBlocked citation => "Benachteiligende Abweichung von " ++ citation ++ " ist im geprüften Umfang nach § 312m Abs. 1 Satz 1 unzulässig"
  | .protectionExtends citation => "Bei belegter Umgehung findet " ++ citation ++ " im geprüften Schutzumfang nach § 312m Abs. 1 Satz 2 Anwendung"
  | .businessBurden citation => "Unternehmer trägt die Beweislast für die Erfüllung der konkret bezeichneten Informationspflicht nach " ++ citation

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (eventAt : Option Tick := none) (subject : Option String := none) : Branch Effect :=
  ⟨id, sources, subject.getD facts.scope.contract.id, effect, .all [facts.scope.base, path], eventAt⟩

def Facts.websiteRules (facts : Facts) : List (Branch Effect) :=
  let state := facts.website
  let fields : List (String × String × String × Guard) := [
    ("kind-and-reason", kindSource, "Art der Kündigung sowie den Grund im Fall einer außerordentlichen Kündigung", state.kindField),
    ("consumer-identity", identifierSource, "eindeutige Identifizierbarkeit des Verbrauchers", state.identityField),
    ("contract", contractSource, "eindeutige Bezeichnung des Vertrags", state.contractField),
    ("desired-end", endingSource, "Zeitpunkt, zu dem die Kündigung den Vertrag beenden soll", state.endingField),
    ("confirmation-contact", contactSource, "schnelle elektronische Übermittlung der Kündigungsbestätigung", state.contactField)]
  [facts.branch "termination-website-scope" [premiseSource]
    (.scope "Der Webseite-Vertragstyp unterliegt bei den belegten Voraussetzungen der Regel über Verbraucherkündigungen") facts.kScope,
   facts.branch "stricter-statutory-form" [stricterSource]
    (.scope "Ausschließlich strengere gesetzliche Kündigungsform sperrt die Pflichten nach § 312k")
    (.all [facts.kContractType, facts.offer.stricter]),
   facts.branch "finance-excludes-termination-rules" [financeSource]
    (.scope "Die Finanzdienstleistungs-Webseite oder der Finanzdienstleistungsvertrag fällt aus § 312k heraus")
    (.all [facts.kContractType, facts.financeException]),
   facts.branch "provide-first-button" [cancelButtonSource]
    (.duty "Verbraucher muss ordentliche oder außerordentliche Kündigung über die Kündigungsschaltfläche abgeben können") facts.kScope,
   facts.branch "first-button-caption" [cancelCaptionSource]
    (.duty "Kündigungsschaltfläche ist gut lesbar und ausschließlich mit „Verträge hier kündigen“ oder entsprechend eindeutig zu beschriften") facts.kScope,
   facts.branch "provide-confirmation-page" [confirmPageSource]
    (.duty "Kündigungsschaltfläche muss unmittelbar zur Bestätigungsseite führen") facts.kScope,
   facts.branch "provide-confirmation-button" [confirmButtonSource]
    (.duty "Bestätigungsseite muss die Abgabe ermöglichen und eine gut lesbare Schaltfläche „jetzt kündigen“ oder eine ausschließliche entsprechende eindeutige Formulierung haben") facts.kScope,
   facts.branch "provide-continuous-access" [availabilitySource]
    (.duty "Beide Schaltflächen und Bestätigungsseite müssen ständig verfügbar sowie unmittelbar und leicht zugänglich sein") facts.kScope,
   facts.branch "first-caption-compliant" [cancelCaptionSource]
    (.compliance "Beschriftung der Kündigungsschaltfläche erfüllt die geprüften Anforderungen")
    (.all [facts.kScope, facts.interfaceEvaluated, state.firstCaption]),
   facts.branch "confirmation-caption-compliant" [confirmButtonSource]
    (.compliance "Beschriftung und Betätigung der Bestätigungsschaltfläche erfüllen die geprüften Anforderungen")
    (.all [facts.kScope, facts.interfaceEvaluated, state.finalButton]),
   facts.branch "termination-interface-compliant" [cancelButtonSource, confirmPageSource, confirmButtonSource, availabilitySource]
    (.compliance "Die geprüfte Gestaltung der Kündigungsoberfläche erfüllt die Anforderungen des § 312k Abs. 2")
    facts.kInterfaceCompliant] ++
  (fields.flatMap fun (id, source, information, input) =>
    [facts.branch ("provide-field-" ++ id) [source]
       (.duty ("Bestätigungsseite muss zur konkreten Angabe auffordern und die Eingabe ermöglichen für " ++ information)) facts.kScope,
     facts.branch ("field-compliant-" ++ id) [source]
       (.compliance ("Bestätigungsseite erfüllt Aufforderung und Eingabemöglichkeit für " ++ information))
       (.all [facts.kScope, facts.interfaceEvaluated, state.destination, input])])

def Facts.cancellationRules (facts : Facts) : List (Branch Effect) :=
  let process := facts.process
  let submitAt := process.submission.selected.map (·.event.atTime)
  let confirmAt := process.confirmation.selected.map (·.event.atTime)
  let earliest := process.earliestPossibleEnd
  [facts.branch "preserve-button-declaration" [saveSource]
    (.duty "Verbraucher muss die durch Bestätigungsschaltfläche abgegebene Erklärung mit Datum, Uhrzeit und erkennbarem Abgabeweg dauerhaft speichern können")
    (facts.kSubmission "Zu speichernde Kündigungserklärung" saveSource (fun _ => .top)) submitAt,
   facts.branch "saved-declaration-compliant" [saveSource]
    (.compliance "Speichermöglichkeit für Erklärung, Abgabezeit und den erkennbaren Abgabeweg auf dauerhaftem Datenträger ist belegt")
    (facts.kSubmission "Zu speichernde Kündigungserklärung" saveSource (fun _ => process.storage.meets)) submitAt,
   facts.branch "immediate-confirmation-duty" [immediateReplySource]
    (.duty "Unternehmer muss Inhalt, Datum und Uhrzeit des Zugangs sowie den angestrebten Beendigungszeitpunkt sofort elektronisch in Textform bestätigen")
    facts.confirmationDue submitAt,
   facts.branch "immediate-confirmation-compliant" [immediateReplySource]
    (.compliance "Die elektronische Bestätigung enthält die gesetzlichen Angaben und erfüllt sofortige Übermittlung in Textform")
    facts.confirmationMeets confirmAt,
   facts.branch "termination-access-presumed" [presumedReceiptSource]
    .receiptPresumed facts.immediateAccessByPresumption submitAt,
   facts.branch "termination-access-presumption-rebutted" [presumedReceiptSource]
    (.scope "Der konkret belegte Gegenbefund widerlegt die Vermutung unmittelbaren Zugangs")
    (.all [facts.accessPresumed, process.rebuttal]) submitAt,
   facts.branch "default-termination-date" [defaultEndSource] (.dateDefault none) facts.defaultEnding submitAt,
   facts.branch "legally-determined-earliest-end" [defaultEndSource] (.dateDefault earliest) facts.earliestEnding earliest,
   facts.branch "terminate-without-notice-period" [noPeriodSource] .noNoticeRequired facts.cancelWithoutNotice,
   facts.branch "extraordinary-right-remains-available" [extraordinarySource]
    (.scope "Die unabhängig belegte Möglichkeit einer außerordentlichen Kündigung bleibt vom Sonderkündigungsrecht unberührt")
    (.all [facts.kExisting, fact extraordinarySource "Ein eigenständiges außerordentliches Kündigungsrecht ist für diesen Vertrag belegt"
      process.independentExtraordinaryRight])]

def Facts.marketplaceRules (facts : Facts) : List (Branch Effect) :=
  let market := facts.marketplace
  [facts.branch "marketplace-normative-type" [marketplaceSource] .coveredMarketplace market.qualifies (subject := some market.id),
   facts.branch "marketplace-operator" [operatorSource]
    (.scope (market.operator ++ " stellt diesen Online-Marktplatz für Verbraucher zur Verfügung und ist der Pflichtadressat"))
    (market.isOperator facts.scope) (subject := some market.id),
   facts.branch "marketplace-information-duty" [marketplaceInfoSource]
    (.duty "Der festgestellte Betreiber muss den konkret adressierten Verbraucher nach Art. 246d EGBGB informieren")
    facts.marketplaceDuty (subject := some market.id)] ++
  MarketplaceItem.all.flatMap fun item =>
    let applicable : Guard := .all [facts.marketplaceDuty, market.required item]
    [facts.branch ("marketplace-duty-" ++ item.id) [marketplaceInfoSource] (.disclosure item false)
      applicable (subject := some market.id),
     facts.branch ("marketplace-compliance-" ++ item.id) [marketplaceInfoSource] (.disclosure item true)
      (.all [applicable, market.provided item facts.scope.asOf]) (subject := some market.id)]

def Facts.protectionRules (facts : Facts) : List (Branch Effect) :=
  let citation := facts.protection.rule.citation
  [facts.branch "adverse-deviation-forbidden" [deviationSource] (.deviationBlocked citation) facts.adverseDeviationBlocked,
   facts.branch "rule-applies-against-circumvention" [bypassSource] (.protectionExtends citation) facts.remainsApplicableAgainstBypass,
   facts.branch "business-bears-information-proof" [burdenSource] (.businessBurden citation) facts.informationBurden]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.websiteRules ++ facts.cancellationRules ++ facts.marketplaceRules ++ facts.protectionRules

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem special_cancellation_interface_semantics (facts : Facts) :
    facts.cancelWithoutNotice.established = true ↔ facts.kExisting.Holds true ∧
      facts.interfaceEvaluated.Holds true ∧ facts.website.complies.Holds false :=
  Guard.established_iff _ _

namespace Examples

def seen (label : String) (tick : Tick) : Occurrence := ⟨label, tick, .yes⟩
def noted (item : α) : Record α := ⟨some item, .yes⟩
def absent : Record α := { closed := .yes }

def offering : WebsiteOffer := {
  electronic := { ElectronicConsumerContracts.Examples.base.offer with performance := .providesServices }
  sameCategoryCanBeConcludedOnWebsite := .yes, continuingContract := .yes, businessSuppliesForConsideration := .yes,
  exclusivelyStricterStatutoryCancellationForm := .no }

def accessible : Accessibility := ⟨.yes, .yes, .yes⟩
def properField : InputControl := ⟨.yes, .yes⟩

def legalInterface : WebsiteControls := {
  website := "Bestellseite S", observedForEvaluation := .yes,
  terminationButton := some ⟨"Verträge hier kündigen", .yes, .yes, .unknown⟩,
  hasTerminationButton := .yes, acceptsOrdinary := .yes, acceptsExtraordinary := .yes,
  leadsDirectlyToConfirmationPage := .yes, hasConfirmationPage := .yes,
  kind := properField, reasonForExtraordinary := properField, identity := properField,
  contract := properField, desiredEnd := properField, contactForConfirmation := properField,
  hasConfirmationButton := .yes, confirmationButton := some ⟨"jetzt kündigen", .yes, .yes, .unknown⟩,
  forwardsDeclarationOnClick := .yes, terminationAccess := accessible, confirmationPageAccess := accessible,
  confirmationButtonAccess := accessible }

def sampleSubmission : Submission := {
  event := seen "Kündigung über Bestätigungsschaltfläche abgegeben" 20, declarationId := "Kündigung K1",
  customer := "Kunde K", contract := "Vertrag K", sameWebsite := .yes, throughConfirmationButton := .yes,
  expressesTermination := .yes, requestedEnd := .noDate, contraryIntentForDefaultEnding := .no }

def sampleConfirmation : ElectronicConfirmation := {
  event := seen "Bestätigung per E-Mail übermittelt" 20, declarationId := "Kündigung K1", sender := "Unternehmen U", recipient := "Kunde K",
  electronic := .yes, confirmedImmediatelyAfterAccess := .yes, includesContent := .yes, includesAccessDateAndTime := .yes,
  includesRequestedEnd := .yes, document := ElectronicConsumerContracts.Examples.textEvidence }

def process : CancellationProcess := {
  submission := noted sampleSubmission, receipt := absent, accessPresumptionRebutted := .no,
  storage := ⟨.yes, .yes, .yes, .yes⟩, confirmation := noted sampleConfirmation,
  earliestPossibleEnd := some 21, earliestEndLegallyDetermined := .yes, independentExtraordinaryRight := .yes }

def base : Facts := {
  scope := ConsumerContractScope.Examples.base, offer := offering, website := legalInterface, process,
  marketplace := {
    id := "Vertrieb S", operator := "Unternehmen U", software := .notSoftware,
    softwareRunByOrForBusiness := .no, enablesConsumersDistanceContractsWithOtherBusinesses := .no,
    enablesConsumersDistanceContractsWithOtherConsumers := .no, makesMarketplaceAvailableToConsumers := .no,
    addressedPersonUsingMarketplaceIsConsumer := .no, recordsComplete := .yes } }

def wrongCaption : Facts := { base with website := { legalInterface with
  confirmationButton := some ⟨"Anfrage senden", .yes, .yes, .no⟩ } }

def signedInShop : Facts := { base with offer := { offering with electronic :=
  { offering.electronic with usedDigitalServiceToConclude := .no } } }

def openCaption : Facts := { base with website := { legalInterface with
  confirmationButton := some ⟨"Anfrage senden", .yes, .yes, .unknown⟩ } }

def badAccess : Facts := { base with website := { legalInterface with confirmationPageAccess := { accessible with directlyAccessible := .no } } }

def missingField : Facts := { base with website := { legalInterface with contactForConfirmation := { properField with permitsEntering := .no } } }

def stricter : Facts := { base with offer := { offering with exclusivelyStricterStatutoryCancellationForm := .yes } }

def financialContract : Facts := { base with scope := { base.scope with financeKind := .credit } }

def financialWebsite : Facts := { base with offer := { offering with electronic := { offering.electronic with
  storefront := { offering.electronic.storefront with concernsFinancialServices := .yes } } } }

def missingStorage : Facts := { base with process := { process with storage := { process.storage with durableMedium := .no } } }

def missingReply : Facts := { base with process := { process with confirmation := absent } }

def contestedAccess (rebutted : Evidence) : Facts := { base with process := { process with
  accessPresumptionRebutted := rebutted } }

def properlyReplyAfterActualReceipt : Facts := { base with process := { process with
  receipt := noted ⟨seen "Tatsächlicher Zugang" 24, "Kündigung K1", .yes⟩
  accessPresumptionRebutted := .yes
  confirmation := noted { sampleConfirmation with event := seen "Tatsächlicher Zugang bestätigt" 24 } } }

def withEnd (endChoice : EndChoice) (contrary : Evidence := .no) : Facts := { base with process := { process with
  submission := noted { sampleSubmission with requestedEnd := endChoice, contraryIntentForDefaultEnding := contrary } } }

def laterReceiptEnding (ending : Tick) : Facts := { properlyReplyAfterActualReceipt with process :=
  { properlyReplyAfterActualReceipt.process with earliestPossibleEnd := some ending } }

def positiveMarketInfo (item : MarketplaceItem) : MarketplaceInformation :=
  ⟨item, seen "Marktplatzinformation bereitgestellt" 11, .yes, .yes, .yes, .yes, .yes, .yes⟩

def market : Marketplace := {
  id := "Marktplatz M", operator := "Unternehmen U", software := .partOfWebsite, softwareRunByOrForBusiness := .yes,
  enablesConsumersDistanceContractsWithOtherBusinesses := .yes, enablesConsumersDistanceContractsWithOtherConsumers := .yes,
  makesMarketplaceAvailableToConsumers := .yes, addressedPersonUsingMarketplaceIsConsumer := .yes,
  whoseDeclaration := noted (seen "Verbrauchererklärung gegenüber Drittanbieter" 12),
  searchRankedResultsShown := .yes, comparisonResultsShown := .yes, connectedUnder15AktG := .yes,
  sellerDeclared := .nonentrepreneur, sellerUsesOperatorForContractPerformance := .yes, resaleOfEventAdmission := .yes,
  documentation := MarketplaceItem.all.map positiveMarketInfo, recordsComplete := .yes }

def platform (state : Marketplace := market) : Facts := { base with marketplace := state, offer := {} }

def wrongMarketSection : Marketplace := { market with documentation := market.documentation.map fun info =>
  if info.item.needsAccessibleSection then { info with directlyAccessibleFromOffers := .no } else info }

def protectedRule (kind : ProtectionKind) (applicable legallyPermitted : Evidence) : RuleContext :=
  ⟨"konkret geprüfte Informations- oder Schutzvorschrift im Untertitel", kind, applicable, .yes, legallyPermitted⟩

def adverse (allowed : Evidence) : Facts := { base with protection :=
  ⟨protectedRule .information .yes allowed, .yes, .no, .no⟩ }

def circumvention (legallyCircumvents : Evidence) : Facts := { base with protection :=
  ⟨protectedRule .information .no .no, .no, .yes, legallyCircumvents⟩ }

def burden (kind : ProtectionKind) (consumer : Evidence) : Facts := { base with
  scope := { base.scope with contract := { base.scope.contract with customerStatus := .given consumer } },
  protection := ⟨protectedRule kind .yes .no, .no, .no, .no⟩ }

end Examples

open Examples

theorem eligible_contract_and_exceptions :
    signedInShop.kScope.established = true ∧ signedInShop.kInterfaceCompliant.established = true ∧
    stricter.kScope.established false = true ∧
    financialContract.kScope.established false = true ∧ financialWebsite.kScope.established false = true ∧
    ({ base with offer := { offering with continuingContract := .no } } : Facts).kScope.established false = true := by decide

theorem different_buttons_and_all_required_fields :
    base.kInterfaceCompliant.established = true ∧
    wrongCaption.cancelWithoutNotice.established = true ∧ wrongCaption.website.firstCaption.established = true ∧
    wrongCaption.website.finalButton.established false = true ∧
    badAccess.cancelWithoutNotice.established = true ∧ missingField.cancelWithoutNotice.established = true ∧
    openCaption.openFinding "terminate-without-notice-period" = true := by decide

theorem documentation_defects_do_not_create_special_notice :
    missingStorage.hasFinding "saved-declaration-compliant" = false ∧
    missingReply.hasFinding "immediate-confirmation-compliant" = false ∧
    missingStorage.cancelWithoutNotice.established false = true ∧ missingReply.cancelWithoutNotice.established false = true ∧
    missingField.hasFinding "extraordinary-right-remains-available" = true := by decide

theorem receipt_presumption_and_text_form :
    base.hasFinding "termination-access-presumed" = true ∧ base.hasFinding "immediate-confirmation-compliant" = true ∧
    (contestedAccess .yes).hasFinding "termination-access-presumption-rebutted" = true ∧
    (contestedAccess .yes).confirmationDue.established false = true ∧
    (contestedAccess .unknown).openFinding "termination-access-presumed" = true ∧
    properlyReplyAfterActualReceipt.hasFinding "immediate-confirmation-compliant" = true := by decide

theorem no_specified_date_and_legal_default_ending :
    (withEnd .noDate).hasFinding "legally-determined-earliest-end" = true ∧
    (withEnd (.specified 45)).defaultEnding.established false = true ∧
    (withEnd .noDate .yes).defaultEnding.established false = true ∧
    (withEnd .unknown).openFinding "default-termination-date" = true ∧
    (laterReceiptEnding 19).earliestEnding.established false = true ∧
    (laterReceiptEnding 21).earliestEnding.established false = true ∧
    (laterReceiptEnding 24).hasFinding "legally-determined-earliest-end" = true := by decide

theorem marketplace_operator_and_third_party_roles :
    let selfOnly : Marketplace := { market with
      enablesConsumersDistanceContractsWithOtherBusinesses := .no
      enablesConsumersDistanceContractsWithOtherConsumers := .no }
    (platform).marketplaceDuty.established = true ∧
    (platform { market with enablesConsumersDistanceContractsWithOtherBusinesses := .no }).marketplaceDuty.established = true ∧
    (platform { market with operator := "Verkäufer V" }).marketplaceDuty.established false = true ∧
    (platform selfOnly).marketplaceDuty.established false = true := by decide

theorem marketplace_ranking_and_seller_disclosures :
    (platform).hasFinding "marketplace-compliance-ranking-criteria" = true ∧
    (platform wrongMarketSection).hasFinding "marketplace-compliance-ranking-criteria" = false ∧
    (platform wrongMarketSection).hasFinding "marketplace-compliance-comparison-providers" = false ∧
    (platform wrongMarketSection).hasFinding "marketplace-compliance-seller-declaration" = true ∧
    (platform { market with sellerDeclared := .entrepreneur }).hasFinding "marketplace-duty-seller-nonentrepreneur" = false ∧
    (platform { market with sellerDeclared := .unknown }).openFinding "marketplace-duty-seller-nonentrepreneur" = true := by decide

theorem opening_circumvention_and_burden_distinct :
    (adverse .no).hasFinding "adverse-deviation-forbidden" = true ∧ (adverse .yes).hasFinding "adverse-deviation-forbidden" = false ∧
    (adverse .unknown).openFinding "adverse-deviation-forbidden" = true ∧
    (circumvention .yes).hasFinding "rule-applies-against-circumvention" = true ∧
    (circumvention .no).hasFinding "rule-applies-against-circumvention" = false ∧
    (burden .information .yes).hasFinding "business-bears-information-proof" = true ∧
    (burden .otherSubtitleRule .yes).hasFinding "business-bears-information-proof" = false ∧
    (burden .information .no).hasFinding "business-bears-information-proof" = false := by decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  ⟨"K312-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.scope.asOf, [], []⟩

def package : Package := ⟨"consumer-termination-platforms", "§§ 312k–312m BGB – Kündigungsoberfläche, Marktplatz und Schutzregeln",
  [exampleCase "website-contract" "Der Vertragstyp ist auf der Website als entgeltliches Dauerschuldverhältnis abschließbar. Der Abschluss des konkreten Vertrags erfolgte ausdrücklich im Laden." signedInShop,
   exampleCase "website-one-off" "Auf der Webseite steht ein einmaliger entgeltlicher Dienstleistungsvertrag zur Verfügung." { base with offer := { offering with continuingContract := .no } },
   exampleCase "website-free" "Das Dauerschuldverhältnis verpflichtet den Unternehmer nicht zu einer entgeltlichen Leistung." { base with offer := { offering with businessSuppliesForConsideration := .no } },
   exampleCase "stricter-form" "Das Gesetz sieht für die Kündigung ausschließlich eine strengere Form als Textform vor." stricter,
   exampleCase "finance-contract" "Betroffener Vertrag über eine Finanzdienstleistung auf einer ansonsten gewöhnlichen Webseite." financialContract,
   exampleCase "finance-website" "Betroffene Webseite für Finanzdienstleistungen." financialWebsite,
   exampleCase "no-first-button" "Kündigungsschaltfläche fehlt ausdrücklich bei einer gesetzlich erfassten Webseite." { base with website := { legalInterface with hasTerminationButton := .no, terminationButton := none } },
   exampleCase "first-caption-equivalent" "Die alternative Beschriftung der Kündigungsschaltfläche wird im Fall ausdrücklich als eindeutig beurteilt." { base with website := { legalInterface with terminationButton := some ⟨"Kündigung des Vertrags", .yes, .yes, .yes⟩ } },
   exampleCase "first-caption-extra-text" "Neben der ersten geprüften Beschriftung steht weiterer Text auf derselben Schaltfläche." { base with website := { legalInterface with terminationButton := some ⟨"Verträge hier kündigen", .yes, .no, .no⟩ } },
   exampleCase "second-caption-defect" "Kündigungsschaltfläche trägt die gesetzliche Formulierung. Bestätigungsschaltfläche ist irreführend beschriftet." wrongCaption,
   exampleCase "second-caption-open" "Eindeutigkeit der Beschriftung der Bestätigungsschaltfläche nicht belegt." openCaption,
   exampleCase "indirect-confirmation-page" "Ausgehend von der Kündigungsschaltfläche gelangt der Verbraucher nicht unmittelbar zur Bestätigungsseite." { base with website := { legalInterface with leadsDirectlyToConfirmationPage := .no } },
   exampleCase "not-directly-accessible" "Bestätigungsseite ist nur über weitere Navigation erreichbar." badAccess,
   exampleCase "not-continually-available" "Bestätigungsschaltfläche ist ausdrücklich nicht ständig verfügbar." { base with website := { legalInterface with confirmationButtonAccess := { accessible with continuallyAvailable := .no } } },
   exampleCase "no-extraordinary-reason-field" "Außerordentliche Kündigung vorgesehen. Die Seite ermöglicht keine Eingabe des Kündigungsgrundes." { base with website := { legalInterface with reasonForExtraordinary := { properField with permitsEntering := .no } } },
   exampleCase "wrong-contact-field" "Die Seite fordert die Bestätigungsadresse an, erlaubt aber keine Eingabe." missingField,
   exampleCase "no-storage" "Beide Schaltflächen und Seite genügen den Anforderungen. Speichern auf einem dauerhaften Datenträger ist nicht möglich." missingStorage,
   exampleCase "no-confirmation" "Absatz-2-Oberfläche genügt. Die erforderliche elektronische Bestätigung wurde nicht bereitgestellt." missingReply,
   exampleCase "confirmation-form-defect" "Bestätigung wurde elektronisch abgegeben. Festgestellte fehlende Lesbarkeit verhindert Textform." { base with process := { process with confirmation := noted { sampleConfirmation with document := { sampleConfirmation.document with readable := .no } } } },
   exampleCase "receipt-rebutted" "Zugang unmittelbar nach Betätigung der Schaltfläche ist im konkreten Fall widerlegt. Ein anderer Zugang ist nicht belegt." (contestedAccess .yes),
   exampleCase "receipt-open" "Gegenbelege zur Vermutung unmittelbaren Zugangs sind noch nicht bewertet." (contestedAccess .unknown),
   exampleCase "actual-later-receipt" "Über die Schaltfläche abgegebene Erklärung ging erst nachgewiesen später zu. Bestätigung folgte diesem Zugang sofort." properlyReplyAfterActualReceipt,
   exampleCase "no-date" "Verbraucher nennt kein Ende und es liegt kein abweichender Wille vor. Frühester Zeitpunkt wurde gesondert berechnet." (withEnd .noDate),
   exampleCase "date-before-submission" "Die vorgegebene Endzeit t19 liegt vor Abgabe t20." (laterReceiptEnding 19),
   exampleCase "date-before-proven-receipt" "Abgabe t20. Vorgegebenes Ende t21 liegt vor dem später feststehenden Zugang t24." (laterReceiptEnding 21),
   exampleCase "date-at-proven-receipt" "Abgabe t20. Als frühestmöglicher rechtlicher Endzeitpunkt ist t24, der feststehende Zeitpunkt des Zugangs, vorgegeben." (laterReceiptEnding 24),
   exampleCase "specified-date" "Kündigung benennt ausdrücklich den gewünschten Beendigungszeitpunkt." (withEnd (.specified 45)),
   exampleCase "date-open" "Ob der Verbraucher ein Beendigungsdatum angegeben hat, ist unbekannt." (withEnd .unknown),
   exampleCase "contrary-date-will" "Kein Datum auf der Bestätigungsseite. Ein anderer Beendigungswille ist rechtlich ermittelt." (withEnd .noDate .yes),
   exampleCase "marketplace-all" "Marktplatz-Nutzer erhält Ranking, Vergleich und alle für das konkret geprüfte Drittangebot einschlägigen Informationen rechtzeitig an der vorgesehenen Stelle." (platform),
   exampleCase "marketplace-consumer-seller" "Software ermöglicht Verbrauchern den Fernabsatzvertrag mit Drittanbietern, die selbst Verbraucher sind." (platform { market with enablesConsumersDistanceContractsWithOtherBusinesses := .no }),
   exampleCase "marketplace-business-seller" "Software verfolgt ausschließlich den Fernabsatz mit anderen Unternehmern. Der Anbieter erklärt Unternehmereigenschaft." (platform { market with enablesConsumersDistanceContractsWithOtherConsumers := .no, sellerDeclared := .entrepreneur }),
   exampleCase "marketplace-eigenvertrieb" "Die angebotenen Leistungen stammen ausschließlich vom Betreiber selbst." (platform { market with enablesConsumersDistanceContractsWithOtherBusinesses := .no, enablesConsumersDistanceContractsWithOtherConsumers := .no }),
   exampleCase "marketplace-app" "Vom Unternehmer für Verbraucher betriebene Anwendung ermöglicht die genannten Drittverträge im Fernabsatz." (platform { market with software := .application }),
   exampleCase "marketplace-wrong-operator" "Eingabe bezeichnet einen anderen Anbieter als Betreiber als die vertragsbezogen geprüfte Unternehmerseite." (platform { market with operator := "Anbieter V" }),
   exampleCase "marketplace-no-immediate-access" "Ranking und Vergleich stehen auf einer von der Angebotsseite nicht unmittelbar zugänglichen Unterseite. Andere Angaben stehen ordnungsgemäß bereit." (platform wrongMarketSection),
   exampleCase "marketplace-seller-declaration-open" "Unternehmereigenschaft nach Selbsterklärung des Anbieters offen. Die Pflicht zur Information über die Eigenerklärung wird getrennt ausgewiesen." (platform { market with sellerDeclared := .unknown }),
   exampleCase "marketplace-connection-open" "Ob Anbieter und Betreiber nach § 15 AktG verbundene Unternehmen sind, ist offen." (platform { market with connectedUnder15AktG := .unknown }),
   exampleCase "marketplace-seller-no-operator-help" "Anbieter erfüllt seine Verbindlichkeiten ohne Dienstleistungen des Betreibers." (platform { market with sellerUsesOperatorForContractPerformance := .no }),
   exampleCase "marketplace-ticket-open" "Ob eine Eintrittsberechtigung für eine Veranstaltung weiterverkauft wird, bleibt offen." (platform { market with resaleOfEventAdmission := .unknown }),
   exampleCase "adverse-deviation" "Zum Nachteil des betroffenen Kunden weicht eine Regelung von der einschlägigen Schutzvorschrift ab. Gesetzliche Öffnung verneint." (adverse .no),
   exampleCase "permitted-deviation" "Eine einschlägige gesetzliche Sonderregel gestattet die konkret bezeichnete Abweichung." (adverse .yes),
   exampleCase "opening-unknown" "Eine für die benachteiligende Abweichung denkbare gesetzliche Öffnung ist noch nicht geprüft." (adverse .unknown),
   exampleCase "circumvention" "Anderweitige Vertragsgestaltung vermeidet den unmittelbaren Tatbestand und ist als Umgehung gerade des benannten Schutzes belegt." (circumvention .yes),
   exampleCase "different-but-no-circumvention" "Andere Gestaltung ist belegt, Umgehung des bezeichneten Schutzes ausdrücklich verneint." (circumvention .no),
   exampleCase "burden-information" "Streit über Erfüllung einer konkret anwendbaren Informationspflicht gegenüber Verbraucher." (burden .information .yes),
   exampleCase "burden-not-information" "Die einschlägige Vorgabe betrifft keine Informationspflicht." (burden .otherSubtitleRule .yes),
   exampleCase "burden-no-consumer" "Der Kunde ist für dieses Geschäft kein Verbraucher. Eine Sondererstreckung für Pauschalreisen besteht nicht." (burden .information .no)]⟩

end GermanLegalLean.BGB.ConsumerTerminationAndPlatforms
