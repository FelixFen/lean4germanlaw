import GermanLegalLean.Statutes.BGB.CivilIdentity

namespace GermanLegalLean.BGB.ConsumerContractScope

open PerformanceBreach (Occurrence Record)

abbrev priceSource := "bgb.312.1.price"
abbrev dataSupplySource := "bgb.312.1a.1.provided-data"
abbrev dataPromiseSource := "bgb.312.1a.1.promised-data"
abbrev dataUseSource := "bgb.312.1a.2.purpose-exception"
abbrev partialSource := "bgb.312.2.limited-provisions"
abbrev notarySource := "bgb.312.2.1.notarial-contract"
abbrev notaryFinanceSource := "bgb.312.2.1.distance-finance-exception"
abbrev notaryInstructionSource := "bgb.312.2.1.voluntary-notarial-advice"
abbrev landSource := "bgb.312.2.2.land-rights"
abbrev buildSource := "bgb.312.2.3.consumer-construction"
abbrev socialSource := "bgb.312.2.4.social-services"
abbrev housingSource := "bgb.312.2.5.residential-lease"
abbrev timeShareSource := "bgb.312.2.6.holiday-products"
abbrev treatmentSource := "bgb.312.2.7.medical-treatment"
abbrev supplySource := "bgb.312.2.8.regular-household-delivery"
abbrev automatedSource := "bgb.312.2.9.automated-contract"
abbrev payphoneSource := "bgb.312.2.10.public-payphone"
abbrev singleConnectionSource := "bgb.312.2.11.single-connection"
abbrev smallSource := "bgb.312.2.12.immediate-at-most-forty"
abbrev judicialSource := "bgb.312.2.13.judicial-sale"
abbrev transportSource := "bgb.312.2.14.passenger-carriage"
abbrev transportFeesSource := "bgb.312.2.14.passenger-hotline"
abbrev retainedDefinitionSource := "bgb.312.3.1.1.retained-definitions"
abbrev retainedInfoSource := "bgb.312.3.1.2.retained-withdrawal-information"
abbrev retainedWithdrawalSource := "bgb.312.3.1.3.retained-withdrawal"
abbrev viewingSource := "bgb.312.3.2.precontract-viewing"
abbrev insuranceSource := "bgb.312.4.insurance-and-intermediation"
abbrev arrangementSource := "bgb.312.5.1.initial-financial-arrangement"
abbrev arrangementFeesSource := "bgb.312.5.2.financial-hotline"
abbrev financialFirstSource := "bgb.312.5.3.first-information"
abbrev financialGapSource := "bgb.312.5.4.more-than-one-year"
abbrev travelSource := "bgb.312.6.1.package-travel"
abbrev nonConsumerTravelSource := "bgb.312.6.1.nonconsumer-traveller"
abbrev travelWithdrawalSource := "bgb.312.6.2.off-premises-withdrawal"
abbrev travelOrderSource := "bgb.312.6.2.prior-order-exception"

abbrev callerSource := "bgb.312a.1.1.caller-identity"
abbrev principalSource := "bgb.312a.1.1.principal-identity"
abbrev purposeSource := "bgb.312a.1.1.business-purpose"
abbrev callRecordSource := "bgb.312a.1.2.financial-recording"
abbrev infoSource := "bgb.312a.2.1.article-246-information"
abbrev costsSource := "bgb.312a.2.2.additional-costs"
abbrev infoExclusionSource := "bgb.312a.2.3.general-information-exclusion"
abbrev expressSource := "bgb.312a.3.1.express-extra-payment"
abbrev presetSource := "bgb.312a.3.2.electronic-preselection"
abbrev freePaymentSource := "bgb.312a.4.1.free-payment-alternative"
abbrev paymentCostSource := "bgb.312a.4.2.payment-cost-ceiling"
abbrev hotlineSource := "bgb.312a.5.1.hotline-fee"
abbrev hotlineConsumerSource := "bgb.312a.5.2.no-consumer-fee-to-provider"
abbrev hotlineProviderSource := "bgb.312a.5.3.provider-claim-against-business"
abbrev remainderSource := "bgb.312a.6.remainder-of-contract"

abbrev outsideSource := "bgb.312b.1.1.1.outside-conclusion"
abbrev offerSource := "bgb.312b.1.1.2.outside-consumer-offer"
abbrev approachSource := "bgb.312b.1.1.3.immediate-personal-approach"
abbrev tourSource := "bgb.312b.1.1.4.organised-excursion"
abbrev equivalentActorSource := "bgb.312b.1.2.on-behalf"
abbrev fixedSource := "bgb.312b.2.1.fixed-business-premises"
abbrev mobileSource := "bgb.312b.2.1.mobile-business-premises"
abbrev agentSiteSource := "bgb.312b.2.2.agent-premises"
abbrev remoteSource := "bgb.312c.1.exclusive-distance-means"
abbrev systemSource := "bgb.312c.1.organised-distance-system"
abbrev mediumSource := "bgb.312c.2.distance-medium"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def measured (label unit : String) (amount : Option Nat) (test : Nat → Bool) (source : String) : Guard :=
  match amount with
  | none => fact source (label ++ " bei offenem Betrag") .unknown
  | some value => .atom ⟨s!"{label} bei {value} {unit}", if test value then .yes else .no, .comparison, [source]⟩

inductive RoleEvidence where
  | given (status : Evidence) | assessed (transaction : CivilIdentity.TransactionFacts)
  deriving Repr

def RoleEvidence.guard (role : RoleEvidence) (subject contract : String) (atTime asOf : Tick) (consumer : Bool) : Guard :=
  let source := if consumer then CivilIdentity.consumerSource else CivilIdentity.businessSource
  let label := if consumer then "Verbrauchereigenschaft" else "Unternehmereigenschaft"
  match role with
  | .given value => fact source (label ++ " von " ++ subject ++ " im bezeichneten Geschäft") value
  | .assessed item =>
    let target := if consumer then CivilIdentity.Effect.consumer else .businessActor
    let applicable := CivilIdentity.statusRules item |>.find? (·.outcome == target)
    let matched := item.party == subject && item.act.name == contract && item.act.atTime == atTime && item.asOf == asOf
    if matched then applicable.map (·.guard) |>.getD (fact source label .unknown)
    else fact source ("Zuordnung der " ++ label ++ " zu genau diesem Geschäft und Bewertungszeitpunkt") .disputed

inductive Actor where
  | business | agent (id : String) (actingForBusiness : Evidence) | other | unknown | disputed
  deriving Repr

def Actor.guard (actor : Actor) (source : String) : Guard :=
  match actor with
  | .business => fact source "Unternehmer handelt selbst" .yes
  | .agent id behalf => .all [.fact "Handelnde Person identifiziert" (if id.isEmpty then .unknown else .yes),
      .fact (id ++ " handelt im Namen oder Auftrag des Unternehmers") behalf [source, equivalentActorSource]]
  | .other => fact source "Handelnder ist Unternehmer oder handelt für ihn" .no
  | .unknown => fact source "Handelnder ist Unternehmer oder handelt für ihn" .unknown
  | .disputed => fact source "Handelnder ist Unternehmer oder handelt für ihn" .disputed

def Actor.delegated (actor : Actor) (source : String) : Guard :=
  match actor with
  | .business | .other => fact source "Ein bezeichnetes Handeln für den Unternehmer liegt vor" .no
  | _ => actor.guard source

inductive PremisesKind where
  | fixedCommercial | movableCommercial | neither | unknown | disputed
  deriving Repr

structure Venue where
  id : String
  kind : PremisesKind := .unknown
  occupier : Actor := .unknown
  permanentActivity : Evidence := .unknown
  habitualActivity : Evidence := .unknown
  deriving Repr

def Venue.kindGuard (venue : Venue) (movable : Bool) : Guard :=
  let source := if movable then mobileSource else fixedSource
  let label := if movable then "Beweglicher Gewerberaum" else "Unbeweglicher Gewerberaum"
  fact source (label ++ " am Ort " ++ venue.id) (match venue.kind with
    | .unknown => .unknown | .disputed => .disputed | .neither => .no
    | .fixedCommercial => if movable then .no else .yes | .movableCommercial => if movable then .yes else .no)

def Venue.direct (venue : Venue) (movable : Bool) : Guard :=
  let source := if movable then mobileSource else fixedSource
  let activity := if movable then fact source "Unternehmer übt dort gewöhnlich seine Tätigkeit aus" venue.habitualActivity
    else fact source "Unternehmer übt dort dauerhaft seine Tätigkeit aus" venue.permanentActivity
  let occupied := match venue.occupier with
    | .business => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no
  .all [venue.kindGuard movable, fact source "Gewerberaum des Unternehmers selbst" occupied, activity]

def Venue.agentSpace (venue : Venue) : Guard := .all [
  .any [venue.kindGuard false, venue.kindGuard true], venue.occupier.delegated agentSiteSource,
  .any [fact agentSiteSource "Dort dauerhafte Tätigkeit der handelnden Person" venue.permanentActivity,
    fact agentSiteSource "Dort gewöhnliche Tätigkeit der handelnden Person" venue.habitualActivity]]

def Venue.businessPremises (venue : Venue) : Guard := .all [
  .fact "Ort des Vorgangs bestimmt" (if venue.id.isEmpty then .unknown else .yes),
  .any [venue.direct false, venue.direct true, venue.agentSpace]]

inductive Medium where
  | letter | catalogue | phone | fax | email | sms | broadcasting | digitalServiceDDG
  | other (id : String) (enablesCommunicationWithoutPresence : Evidence)
  | inPerson | unknown | disputed
  deriving Repr

def Medium.label : Medium → String
  | .letter => "Brief" | .catalogue => "Katalog" | .phone => "Telefonanruf" | .fax => "Telekopie"
  | .email => "E-Mail" | .sms => "Mobilfunknachricht (SMS)" | .broadcasting => "Rundfunk"
  | .digitalServiceDDG => "digitaler Dienst nach § 1 Abs. 4 Nr. 1 DDG"
  | .other id _ => id | .inPerson => "persönliches Gespräch" | .unknown => "offenes Kommunikationsmittel"
  | .disputed => "widersprüchliches Kommunikationsmittel"

def Medium.remote (medium : Medium) : Guard :=
  let value := match medium with
    | .other _ usable => usable | .unknown => .unknown | .disputed => .disputed | .inPerson => .no
    | _ => .yes
  fact mediumSource (medium.label ++ " lässt Anbahnung oder Abschluss ohne gleichzeitige körperliche Anwesenheit zu") value

structure Contact where
  event : Occurrence
  actor : Actor := .unknown
  venue : Venue
  simultaneousPhysicalPresence : Evidence := .unknown
  deriving Repr

def Contact.meeting (contact : Contact) (asOf : Tick) (source : String) : Guard := .all [
  contact.event.observed asOf "Begegnung" [source], contact.actor.guard source,
  fact source "Ort der Begegnung bestimmt" (if contact.venue.id.isEmpty then .unknown else .yes),
  fact source "Verbraucher und Unternehmerseite sind gleichzeitig körperlich anwesend" contact.simultaneousPhysicalPresence]

def Contact.outside (contact : Contact) (asOf : Tick) (source : String) : Guard :=
  .all [contact.meeting asOf source, .deny contact.venue.businessPremises]

structure Communication where
  event : Occurrence
  actor : Actor := .unknown
  medium : Medium := .unknown
  withoutPhysicalPresence : Evidence := .unknown
  deriving Repr

def Communication.remote (step : Communication) (asOf : Tick) : Guard := .all [
  step.event.observed asOf "Kommunikationsvorgang" [remoteSource], step.actor.guard remoteSource, step.medium.remote,
  fact remoteSource "Bei der konkreten Kommunikation keine gleichzeitige körperliche Anwesenheit"
    step.withoutPhysicalPresence]

def Communication.asNegotiation (step : Communication) (conclusion : Tick) : Guard :=
  if conclusion < step.event.atTime then fact remoteSource "Zeitliche Einordnung der angegebenen Verhandlung" .disputed
  else .any [.deny (fact remoteSource "Die bezeichnete Verhandlung fand statt" step.event.established), step.remote conclusion]

structure OfferOutside where
  contact : Contact
  consumerOfferForThisContract : Evidence := .unknown
  deriving Repr

structure PersonalApproach where
  contact : Contact
  addressedPersonally : Evidence := .unknown
  addressedIndividually : Evidence := .unknown
  immediatelyBeforeConclusion : Evidence := .unknown
  deriving Repr

structure Excursion where
  event : Occurrence
  organisedByOrWithHelpOfBusiness : Evidence := .unknown
  toPromoteSalesOrServices : Evidence := .unknown
  aimingAtSuchContracts : Evidence := .unknown
  conclusionDuringExcursion : Evidence := .unknown
  deriving Repr

structure SalesHistory where
  faceAtConclusion : Record Contact := {}
  distanceAtConclusion : Record Communication := {}
  consumerOffer : Record OfferOutside := {}
  precedingApproach : Record PersonalApproach := {}
  trip : Record Excursion := {}
  negotiations : List Communication := []
  negotiationsExhaustive : Evidence := .unknown
  organisedDistanceSalesOrService : Evidence := .unknown
  intendedOffPremises : Evidence := .unknown
  intendedDistance : Evidence := .unknown
  deriving Repr

def SalesHistory.atPlace (sales : SalesHistory) (conclusion : Tick) (inside : Bool) : Guard :=
  let source := if inside then approachSource else outsideSource
  sales.faceAtConclusion.guard "Für den konkreten Vertragsschluss maßgebliches persönliches Treffen" [source] fun visit =>
    .all [visit.meeting conclusion source, .check "Begegnung beim bezeichneten Vertragsschluss" (visit.event.atTime == conclusion),
      if inside then visit.venue.businessPremises else .deny visit.venue.businessPremises]

def SalesHistory.remoteConclusion (sales : SalesHistory) (conclusion : Tick) : Guard :=
  sales.distanceAtConclusion.guard "Fernkommunikation beim konkreten Vertragsschluss" [remoteSource] fun step =>
    .all [step.remote conclusion, .check "Vertragsschluss durch diesen Kommunikationsvorgang" (step.event.atTime == conclusion)]

def SalesHistory.outsideOffer (sales : SalesHistory) (conclusion : Tick) : Guard :=
  sales.consumerOffer.guard "Außerhalb abgegebenes Verbraucherangebot" [offerSource] fun offer =>
    .all [offer.contact.outside conclusion offerSource,
      fact offerSource "Verbraucher gab dort das Angebot für genau den später geschlossenen Vertrag ab"
        offer.consumerOfferForThisContract]

def SalesHistory.promptApproach (sales : SalesHistory) (conclusion : Tick) : Guard :=
  sales.precedingApproach.guard "Vorausgehende unmittelbare Außenansprache" [approachSource] fun approach =>
    .all [approach.contact.outside conclusion approachSource,
      fact approachSource "Ansprache des Verbrauchers persönlich" approach.addressedPersonally,
      fact approachSource "Ansprache des Verbrauchers individuell" approach.addressedIndividually,
      fact approachSource "Ansprache erfolgte unmittelbar vor dem bezeichneten Vertragsschluss"
        approach.immediatelyBeforeConclusion,
      .any [sales.atPlace conclusion true, sales.remoteConclusion conclusion]]

def SalesHistory.excursion (sales : SalesHistory) (conclusion : Tick) : Guard :=
  sales.trip.guard "Ausflug für den konkreten Vertrag" [tourSource] fun trip => .all [
    trip.event.observed conclusion "Beginn des Ausflugs" [tourSource],
    fact tourSource "Unternehmer organisierte den Ausflug oder half bei der Organisation" trip.organisedByOrWithHelpOfBusiness,
    fact tourSource "Ausflug sollte beim Verbraucher Warenverkauf oder Dienstleistungen bewerben" trip.toPromoteSalesOrServices,
    fact tourSource "Ausflug sollte entsprechende Vertragsabschlüsse mit dem Verbraucher herbeiführen" trip.aimingAtSuchContracts,
    fact tourSource "Der bezeichnete Vertrag wurde auf diesem Ausflug geschlossen" trip.conclusionDuringExcursion]

def SalesHistory.exclusiveDistance (sales : SalesHistory) (conclusion : Tick) : Guard := .all [
  sales.remoteConclusion conclusion,
  fact remoteSource "Liste der für den konkreten Vertrag rechtlich maßgeblichen Verhandlungen vollständig"
    (match sales.negotiationsExhaustive with | .no => .unknown | other => other),
  .all (sales.negotiations.map (·.asNegotiation conclusion))]

def SalesHistory.conclusionCoherent (sales : SalesHistory) (conclusion : Tick) : Guard :=
  let face := sales.faceAtConclusion.guard "Gleichzeitige Anwesenheit beim Vertragsschluss" [outsideSource] fun visit =>
    .all [visit.meeting conclusion outsideSource, .check "Begegnung beim Vertragsschluss" (visit.event.atTime == conclusion)]
  if face.established && (sales.remoteConclusion conclusion).established then
    .fact "Befunde körperlicher Anwesenheit und Fernschluss für dieselbe Abschlusshandlung vereinbar" .disputed
  else .top

def SalesHistory.organised (sales : SalesHistory) : Guard :=
  fact systemSource "Vertragsschluss im für den Fernabsatz organisierten Vertriebs- oder Dienstleistungssystem"
    sales.organisedDistanceSalesOrService

inductive FinanceKind where
  | banking | credit | insuranceRelated | individualRetirement | investment | payment
  | outside | unknown | disputed
  deriving Repr

def FinanceKind.label : FinanceKind → String
  | .banking => "Bankdienstleistung" | .credit => "Dienstleistung im Zusammenhang mit Kreditgewährung"
  | .insuranceRelated => "Dienstleistung im Zusammenhang mit Versicherung"
  | .individualRetirement => "Dienstleistung im Zusammenhang mit Altersversorgung einer Einzelperson"
  | .investment => "Dienstleistung im Zusammenhang mit Geldanlage" | .payment => "Dienstleistung im Zusammenhang mit Zahlung"
  | .outside => "außerhalb der Finanzdienstleistungen" | .unknown => "Finanzzuordnung offen"
  | .disputed => "Finanzzuordnung widersprüchlich"

def FinanceKind.guard (kind : FinanceKind) : Guard :=
  fact notaryFinanceSource ("Finanzdienstleistung im gesetzlichen Sinne bei Einordnung als " ++ kind.label) (match kind with
    | .outside => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

inductive Kind where
  | grantLandRight | acquireLandRight | transferLandRight | consumerBuilding | childCare | socialAssistance
  | longTermCare | socialOther | residentialTenancy | timeShare | longTermHoliday | timeShareIntermediation
  | timeshareExchange | treatment | vendingMachine | automatedRoom | enforcementSale | judicialSale
  | passengerCarriage | insurance | insuranceIntermediation | package651a | package651c
  deriving BEq, Repr

def Kind.label : Kind → String
  | .grantLandRight => "Begründung von Eigentum oder anderen Rechten an Grundstücken"
  | .acquireLandRight => "Erwerb von Eigentum oder anderen Rechten an Grundstücken"
  | .transferLandRight => "Übertragung von Eigentum oder anderen Rechten an Grundstücken"
  | .consumerBuilding => "Verbraucherbauvertrag nach § 650i Abs. 1 BGB" | .childCare => "Kinderbetreuung als soziale Dienstleistung"
  | .socialAssistance => "Unterstützung dauerhaft oder vorübergehend hilfsbedürftiger Familien oder Personen"
  | .longTermCare => "Langzeitpflege als soziale Dienstleistung" | .socialOther => "sonstige soziale Dienstleistung"
  | .residentialTenancy => "Vermietung von Wohnraum" | .timeShare => "Teilzeit-Wohnrecht nach §§ 481–481b BGB"
  | .longTermHoliday => "langfristiges Urlaubsprodukt nach §§ 481–481b BGB"
  | .timeShareIntermediation => "Vermittlung nach §§ 481–481b BGB" | .timeshareExchange => "Tauschsystem nach §§ 481–481b BGB"
  | .treatment => "Behandlungsvertrag nach § 630a BGB" | .vendingMachine => "Vertragsschluss unter Verwendung eines Warenautomaten"
  | .automatedRoom => "Vertragsschluss unter Verwendung automatisierter Geschäftsräume"
  | .enforcementSale => "Verkauf beweglicher Sachen auf Grund einer Zwangsvollstreckungsmaßnahme"
  | .judicialSale => "Verkauf beweglicher Sachen auf Grund einer anderen gerichtlichen Maßnahme"
  | .passengerCarriage => "Beförderung von Personen" | .insurance => "Versicherungsvertrag"
  | .insuranceIntermediation => "Vermittlung von Versicherungen" | .package651a => "Pauschalreisevertrag nach § 651a BGB"
  | .package651c => "Pauschalreise nach § 651c BGB"

structure Classifications where
  values : List (Kind × Evidence) := []
  closed : Evidence := .unknown
  deriving Repr

def Classifications.inKind (classes : Classifications) (kind : Kind) (source : String) : Guard :=
  let entries := (classes.values.filter (·.1 == kind)).map Prod.snd
  let value := match entries with
    | [] => absentEvidence classes.closed
    | first :: rest => if rest.all (· == first) then first else .disputed
  fact source ("Vertrag rechtlich eingeordnet als " ++ kind.label) value

def Classifications.anyKind (classes : Classifications) (source : String) (kinds : List Kind) : Guard :=
  .any (kinds.map (fun kind => classes.inKind kind source))

structure DataExchange where
  suppliedPersonalData : Evidence := .unknown
  promisedPersonalData : Evidence := .unknown
  processedOnlyForPerformanceOrLegalRequirements : Evidence := .unknown
  processedForAnotherPurpose : Evidence := .unknown
  deriving Repr

def DataExchange.exemptUse (data : DataExchange) : Guard :=
  if data.processedOnlyForPerformanceOrLegalRequirements == .yes && data.processedForAnotherPurpose == .yes then
    fact dataUseSource "Ausschließlicher Verarbeitungszweck und weiterer Verarbeitungszweck der gleichen Daten vereinbar" .disputed
  else .all [
    fact dataUseSource "Ausschließliche Zuordnung der Datenverarbeitung zur Vertragserfüllung oder rechtlichen Anforderungen"
      data.processedOnlyForPerformanceOrLegalRequirements,
    .deny (fact dataUseSource "Unternehmer verarbeitet die betreffenden Daten zu einem weiteren Zweck" data.processedForAnotherPurpose)]

def DataExchange.inScope (data : DataExchange) : Guard := .all [
  .any [fact dataSupplySource "Verbraucher stellt personenbezogene Daten dem Unternehmer bereit" data.suppliedPersonalData,
    fact dataPromiseSource "Verbraucher verpflichtet sich zur Bereitstellung personenbezogener Daten" data.promisedPersonalData],
  .deny data.exemptUse]

structure Notarisation where
  notarised : Evidence := .unknown
  legallyRequiredForContractOrDeclaration : Evidence := .unknown
  notaryInformedOfLossOf312d1 : Evidence := .unknown
  notaryInformedOfLossOf312g1 : Evidence := .unknown
  deriving Repr

def Notarisation.required (notary : Notarisation) : Guard :=
  fact notarySource "Gesetz verlangt notarielle Beurkundung des Vertrags oder einer Vertragserklärung"
    notary.legallyRequiredForContractOrDeclaration

def Notarisation.bothAdvisories (notary : Notarisation) : Guard := .all [
  fact notaryInstructionSource "Notar belehrt über den Wegfall der Informationspflichten nach § 312d Abs. 1"
    notary.notaryInformedOfLossOf312d1,
  fact notaryInstructionSource "Notar belehrt über den Wegfall des Widerrufsrechts nach § 312g Abs. 1"
    notary.notaryInformedOfLossOf312g1]

inductive DeliverySite where
  | residence | currentStay | workplace | other | unknown | disputed
  deriving Repr

inductive DeliveryGoods where
  | food | beverages | dailyHousehold | other | unknown | disputed
  deriving Repr

structure HouseholdDelivery where
  goods : DeliveryGoods := .unknown
  site : DeliverySite := .unknown
  deliveredByBusiness : Evidence := .unknown
  frequentTrips : Evidence := .unknown
  regularTrips : Evidence := .unknown
  deriving Repr

def HouseholdDelivery.qualifies (supply : HouseholdDelivery) : Guard := .all [
  fact supplySource "Lebensmittel, Getränke oder sonstige Haushaltsgegenstände des täglichen Bedarfs geliefert"
    (match supply.goods with | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes),
  fact supplySource "Lieferung am Wohnsitz, Aufenthaltsort oder Arbeitsplatz des Verbrauchers"
    (match supply.site with | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes),
  fact supplySource "Lieferung wird vom Unternehmer bewirkt" supply.deliveredByBusiness,
  fact supplySource "Unternehmer legt die Lieferfahrten häufig zurück" supply.frequentTrips,
  fact supplySource "Unternehmer legt die Lieferfahrten regelmäßig zurück" supply.regularTrips]

inductive ConnectionKind where
  | telephone | internet | fax | other | unknown | disputed
  deriving Repr

structure Telecommunications where
  contractedWithOperator : Evidence := .unknown
  usesPublicCoinOrCardPhone : Evidence := .unknown
  forUseOfThatPhone : Evidence := .unknown
  connection : ConnectionKind := .unknown
  singleConnection : Evidence := .unknown
  establishedByConsumer : Evidence := .unknown
  deriving Repr

def Telecommunications.payphone (telecom : Telecommunications) : Guard := .all [
  fact payphoneSource "Vertrag mit dem Betreiber des Telekommunikationsmittels" telecom.contractedWithOperator,
  fact payphoneSource "Schluss mit Hilfe eines öffentlichen Münz- oder Kartentelefons" telecom.usesPublicCoinOrCardPhone,
  fact payphoneSource "Vertrag dient der Nutzung dieses öffentlichen Telefons" telecom.forUseOfThatPhone]

def Telecommunications.oneConnection (telecom : Telecommunications) : Guard := .all [
  fact singleConnectionSource "Vertrag zur Nutzung einer Telefon-, Internet- oder Telefaxverbindung"
    (match telecom.connection with | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes),
  fact singleConnectionSource "Gegenstand ist eine einzelne Verbindung" telecom.singleConnection,
  fact singleConnectionSource "Verbraucher hat diese Verbindung selbst hergestellt" telecom.establishedByConsumer]

structure ImmediateExchange where
  endOfNegotiations : Option Tick := none
  performance : Record Occurrence := {}
  payment : Record Occurrence := {}
  performanceImmediate : Evidence := .unknown
  paymentImmediate : Evidence := .unknown
  considerationInCents : Option Nat := none
  deriving Repr

def ImmediateExchange.event (exchange : ImmediateExchange) (asOf : Tick) (payment : Bool) : Guard :=
  let (record, label, immediate) := if payment then (exchange.payment, "Zahlung", exchange.paymentImmediate)
    else (exchange.performance, "Leistung", exchange.performanceImmediate)
  .all [fact smallSource (label ++ " sofort bei Abschluss der Verhandlungen") immediate,
    record.guard ("Tatsächlich bewirkte " ++ label) [smallSource] fun event => .all [
      event.observed asOf ("Tatsächlich bewirkte " ++ label) [smallSource],
      match exchange.endOfNegotiations with
      | none => fact smallSource "Zeitpunkt des Abschlusses der Verhandlungen" .unknown
      | some atEnd => .check "Erfüllung zeitlich ab dem Abschluss der Verhandlungen" (atEnd ≤ event.atTime)]]

def ImmediateExchange.qualifies (exchange : ImmediateExchange) (asOf : Tick) : Guard := .all [
  exchange.event asOf false, exchange.event asOf true,
  measured "Vom Verbraucher geschuldetes Entgelt höchstens 40 Euro" "Eurocent" exchange.considerationInCents (· ≤ 4000) smallSource]

structure Housing where
  createsResidentialTenancy : Evidence := .unknown
  tenantViewing : Record Occurrence := {}
  viewingOfSameHomeByTenant : Evidence := .unknown
  deriving Repr

def Housing.viewingException (housing : Housing) (conclusion : Tick) : Guard := .all [
  fact viewingSource "Vertrag begründet ein Mietverhältnis über Wohnraum" housing.createsResidentialTenancy,
  fact viewingSource "Der Mieter besichtigte gerade die in Rede stehende Wohnung" housing.viewingOfSameHomeByTenant,
  housing.tenantViewing.guard "Tatsächliche Wohnungsbesichtigung durch den Mieter" [viewingSource] fun viewing =>
    .all [viewing.observed conclusion "Besichtigung" [viewingSource],
      .check "Wohnungsbesichtigung vor dem Vertragsschluss" (viewing.atTime < conclusion)]]

inductive ArrangementCourse where
  | successive | temporallyConnectedSameKind
  deriving Repr

inductive FinanceStage where
  | standalone | initial (course : ArrangementCourse)
  | underArrangement (course : ArrangementCourse) (firstAt : Tick) (relatedToThisArrangement : Evidence)
  | firstWithoutArrangement
  | laterWithoutArrangement (priorAt : Tick) (sameKindAndSequence : Evidence) (moreThanOneYearSincePrevious : Evidence)
  | unknown | disputed
  deriving Repr

def FinanceStage.initialGuard (stage : FinanceStage) : Guard := fact arrangementSource
  "Vertrag ist die erstmalige Vereinbarung mit geregelter Folge von Finanzvorgängen" (match stage with
    | .initial _ => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def FinanceStage.subsequentAgreed (stage : FinanceStage) (atTime : Tick) : Guard :=
  match stage with
  | .underArrangement _ firstAt related => .all [
      fact arrangementSource "Finanzvorgang ist von derselben vorangegangenen Vereinbarung und geregelten Folge erfasst" related,
      fact arrangementSource "Zeitpunkt der ursprünglichen Vereinbarung liegt vor dem Vorgang"
        (if firstAt < atTime then .yes else .disputed)]
  | .unknown => fact arrangementSource "Vorgang nach einer solchen Rahmenvereinbarung" .unknown
  | .disputed => fact arrangementSource "Vorgang nach einer solchen Rahmenvereinbarung" .disputed
  | _ => fact arrangementSource "Vorgang nach einer solchen Rahmenvereinbarung" .no

def FinanceStage.sameSeriesWithoutAgreement (stage : FinanceStage) (atTime : Tick) : Guard × Guard :=
  match stage with
  | .laterWithoutArrangement previous sameKind longGap =>
    (.all [fact financialFirstSource "Vorgänge derselben Art in einer Folge ohne Rahmenvereinbarung" sameKind,
      fact financialFirstSource "Vorangegangener gleichartiger Vorgang ist zeitlich früher"
        (if previous < atTime then .yes else .disputed)],
      fact financialGapSource "Zwischen dem letzten Vorgang derselben Art und dem jetzigen liegt mehr als ein rechtlich bestimmtes Jahr" longGap)
  | .unknown => (fact financialFirstSource "Vorgangsfolge ohne Rahmenvereinbarung" .unknown, .bottom)
  | .disputed => (fact financialFirstSource "Vorgangsfolge ohne Rahmenvereinbarung" .disputed, .bottom)
  | _ => (.bottom, .bottom)

def FinanceStage.firstWithoutAgreement (stage : FinanceStage) : Guard := fact financialFirstSource
  "Erster Vorgang einer Folge ohne anfängliche Vereinbarung" (match stage with
    | .firstWithoutArrangement => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

structure TravelNegotiations where
  basisWasOralNegotiation : Evidence := .unknown
  priorConsumerOrderOfNegotiations : Evidence := .unknown
  deriving Repr

def TravelNegotiations.ordered (travel : TravelNegotiations) : Guard := .all [
  fact travelOrderSource "Vertragsschluss beruht auf den mündlichen Verhandlungen" travel.basisWasOralNegotiation,
  fact travelOrderSource "Verbraucher bestellte gerade diese Verhandlungen vorab" travel.priorConsumerOrderOfNegotiations]

structure Contract where
  id : String
  customer : String
  business : String
  atTime : Tick
  concluded : Evidence := .unknown
  otherwiseEffective : Evidence := .unknown
  customerStatus : RoleEvidence := .given .unknown
  businessStatus : RoleEvidence := .given .unknown
  normApplicable : Evidence := .unknown
  deriving Repr

inductive Channel where
  | calls | ordinaryInformation | extraPayment | paymentMethod | hotline | remainder
  | definitions | withdrawalInformation | otherDistanceInformation | financialInformation | withdrawal | otherChapter2
  deriving BEq, Repr

def Channel.id : Channel → String
  | .calls => "312a-1" | .ordinaryInformation => "312a-2" | .extraPayment => "312a-3"
  | .paymentMethod => "312a-4" | .hotline => "312a-5" | .remainder => "312a-6"
  | .definitions => "definitions" | .withdrawalInformation => "withdrawal-information"
  | .otherDistanceInformation => "other-distance-information" | .financialInformation => "financial-information"
  | .withdrawal => "withdrawal" | .otherChapter2 => "other-chapter-2"

def Channel.label : Channel → String
  | .calls => "§ 312a Abs. 1" | .ordinaryInformation => "§ 312a Abs. 2"
  | .extraPayment => "§ 312a Abs. 3" | .paymentMethod => "§ 312a Abs. 4"
  | .hotline => "§ 312a Abs. 5" | .remainder => "§ 312a Abs. 6"
  | .definitions => "Begriffsbestimmungen nach §§ 312b und 312c"
  | .withdrawalInformation => "§ 312d Abs. 1 i.V.m. Art. 246a § 1 Abs. 2 und 3 EGBGB (Widerrufsinformation)"
  | .otherDistanceInformation => "weitere Information nach § 312d Abs. 1"
  | .financialInformation => "§ 312d Abs. 2 i.V.m. Art. 246b EGBGB (Finanzinformationen)"
  | .withdrawal => "§ 312g (für Pauschalreisen speziell Abs. 1)"
  | .otherChapter2 => "übrige Vorschriften des Kapitels 2 im Rahmen des § 312"

structure Call where
  start : Record Occurrence := {}
  caller : Actor := .unknown
  initiatedByBusinessSide : Evidence := .unknown
  seeksAgreement : Evidence := .unknown
  forDistanceFinancialContract : Evidence := .unknown
  recorded : Evidence := .unknown
  couldBeRecorded : Evidence := .unknown
  deriving Repr

structure Information where
  costComponent : String := ""
  relevantAdditionalCostStipulated : Evidence := .unknown
  costInformationMeetsArt246_1_3 : Evidence := .unknown
  everydayTransaction : Evidence := .unknown
  fulfilledImmediatelyAtConclusion : Evidence := .unknown
  hasIndependentWithdrawalRight : Evidence := .unknown
  deriving Repr

structure ExtraCharge where
  id : String := ""
  beyondConsiderationForMainPerformance : Evidence := .unknown
  explicitAgreement : Evidence := .unknown
  electronicCommerce : Evidence := .unknown
  producedByPreselection : Evidence := .unknown
  deriving Repr

structure Amounts where
  agreedInCents : Option Nat := none
  referenceInCents : Option Nat := none
  deriving Repr

def Amounts.exceeds (amounts : Amounts) (label source : String) : Guard :=
  match amounts.referenceInCents with
  | none => fact source (label ++ " mit offenem Vergleichsbetrag") .unknown
  | some base => measured (label ++ s!" gegenüber {base} Eurocent") "Eurocent" amounts.agreedInCents (base < ·) source

structure PaymentFee where
  id : String := ""
  chargedForUseOfParticularMeans : Evidence := .unknown
  customaryReasonableFreeAlternative : Evidence := .unknown
  amounts : Amounts := {}
  deriving Repr

structure HotlineFee where
  id : String := ""
  numberHeldForQuestionsOrStatements : Evidence := .unknown
  agreedFeeForCallAboutThisConcludedContract : Evidence := .unknown
  amounts : Amounts := {}
  call : Record Occurrence := {}
  provider : String := ""
  deriving Repr

structure Facts where
  asOf : Tick
  contract : Contract
  pricePromised : Evidence := .unknown
  data : DataExchange := {}
  types : Classifications := {}
  sales : SalesHistory := {}
  notary : Notarisation := {}
  delivery : HouseholdDelivery := {}
  telecom : Telecommunications := {}
  exchange : ImmediateExchange := {}
  housing : Housing := {}
  financeKind : FinanceKind := .unknown
  financeStage : FinanceStage := .unknown
  travel : TravelNegotiations := {}
  call : Call := {}
  info : Information := {}
  extraCharge : ExtraCharge := {}
  paymentFee : PaymentFee := {}
  hotline : HotlineFee := {}
  deriving Repr

def Facts.base (facts : Facts) : Guard :=
  let contract := facts.contract
  .all [
    .check "Vertrag oder Vertragsanbahnung und zwei verschiedene Beteiligte sind identifiziert"
      (!contract.id.isEmpty && !contract.customer.isEmpty && !contract.business.isEmpty && contract.customer != contract.business),
    observedTime "Vertragsbezugszeitpunkt" contract.atTime facts.asOf,
    .fact "Gepinnter BGB-Normenstand für das zeitlich bezeichnete Geschäft anwendbar" contract.normApplicable]

def Facts.consumer (facts : Facts) : Guard :=
  facts.contract.customerStatus.guard facts.contract.customer facts.contract.id facts.contract.atTime facts.asOf true

def Facts.trader (facts : Facts) : Guard :=
  facts.contract.businessStatus.guard facts.contract.business facts.contract.id facts.contract.atTime facts.asOf false

def Facts.roles (facts : Facts) : Guard := .all [facts.consumer, facts.trader]

def Facts.closed (facts : Facts) : Guard := .fact "Vertrag zum bezeichneten Zeitpunkt zustande gekommen"
  facts.contract.concluded

def Facts.price (facts : Facts) : Guard :=
  fact priceSource "Preiszusage des Verbrauchers als Vertragsinhalt oder Inhalt des konkret erstrebten Vertrags"
    facts.pricePromised

def Facts.basic (facts : Facts) : Guard := .all [facts.roles, .any [facts.price, facts.data.inScope]]

def Facts.offPremises (facts : Facts) : Guard :=
  let atTime := facts.contract.atTime
  .all [facts.roles, facts.closed, facts.sales.conclusionCoherent atTime,
    .any [facts.sales.atPlace atTime false, facts.sales.outsideOffer atTime,
    facts.sales.promptApproach atTime, facts.sales.excursion atTime]]

def Facts.distance (facts : Facts) : Guard :=
  .all [facts.roles, facts.closed, facts.sales.conclusionCoherent facts.contract.atTime,
    facts.sales.exclusiveDistance facts.contract.atTime, facts.sales.organised]

def Facts.distanceFinance (facts : Facts) : Guard := .all [facts.distance, facts.financeKind.guard]

def Facts.offPremisesForScope (facts : Facts) : Guard := .any [facts.offPremises,
  .all [.deny facts.closed, fact infoExclusionSource "Konkret beabsichtigter Vertrag fällt unter den Außergeschäftsvertrieb"
    facts.sales.intendedOffPremises]]

def Facts.distanceForScope (facts : Facts) : Guard := .any [facts.distance,
  .all [.deny facts.closed, fact infoExclusionSource "Konkret beabsichtigter Vertrag fällt unter den Fernabsatz"
    facts.sales.intendedDistance]]

def Facts.notarialException (facts : Facts) : Guard := .all [
  fact notarySource "Vertrag tatsächlich notariell beurkundet" facts.notary.notarised,
  .deny facts.distanceFinance,
  .any [facts.notary.required, .all [.deny facts.notary.required, facts.notary.bothAdvisories]]]

def Facts.socialServices (facts : Facts) : Guard :=
  facts.types.anyKind socialSource [.childCare, .socialAssistance, .longTermCare, .socialOther]

def Facts.residentialLease (facts : Facts) : Guard := facts.types.inKind .residentialTenancy housingSource

def Facts.passenger (facts : Facts) : Guard := facts.types.inKind .passengerCarriage transportSource

def Facts.smallExchange (facts : Facts) : Guard := .all [facts.offPremises, facts.exchange.qualifies facts.asOf,
  match facts.exchange.endOfNegotiations with
  | none => fact smallSource "Zeitpunkt des Abschlusses der Verhandlungen" .unknown
  | some ending => fact smallSource "Abschluss der Verhandlungen spätestens beim bezeichneten Vertragsschluss"
      (if ending ≤ facts.contract.atTime then .yes else .disputed)]

def Facts.listExceptions (facts : Facts) : List (String × String × Guard) := [
  ("notarial", notarySource, facts.notarialException),
  ("land", landSource, facts.types.anyKind landSource [.grantLandRight, .acquireLandRight, .transferLandRight]),
  ("building", buildSource, facts.types.inKind .consumerBuilding buildSource),
  ("social", socialSource, facts.socialServices), ("housing", housingSource, facts.residentialLease),
  ("holiday", timeShareSource, facts.types.anyKind timeShareSource [.timeShare, .longTermHoliday, .timeShareIntermediation, .timeshareExchange]),
  ("treatment", treatmentSource, facts.types.inKind .treatment treatmentSource),
  ("supply", supplySource, facts.delivery.qualifies),
  ("automated", automatedSource, facts.types.anyKind automatedSource [.vendingMachine, .automatedRoom]),
  ("payphone", payphoneSource, facts.telecom.payphone), ("single-connection", singleConnectionSource, facts.telecom.oneConnection),
  ("forty", smallSource, facts.smallExchange),
  ("judicial", judicialSource, facts.types.anyKind judicialSource [.enforcementSale, .judicialSale]),
  ("transport", transportSource, facts.passenger)]

def Facts.reducedListScope (facts : Facts) : Guard := .any (facts.listExceptions.map (fun (_, _, guard) => guard))

def Facts.socialOrHousingExtension (facts : Facts) : Guard := .any [facts.socialServices,
  .all [facts.residentialLease, .deny (facts.housing.viewingException facts.contract.atTime)]]

def Facts.insuranceException (facts : Facts) : Guard := facts.types.anyKind insuranceSource [.insurance, .insuranceIntermediation]

def Facts.followup (facts : Facts) : Guard := .all [facts.financeKind.guard,
  facts.financeStage.subsequentAgreed facts.contract.atTime]

def Facts.seriesInformationBar (facts : Facts) : Guard :=
  let (same, enoughTime) := facts.financeStage.sameSeriesWithoutAgreement facts.contract.atTime
  .all [facts.financeKind.guard, same, .deny enoughTime]

def Facts.travelContract (facts : Facts) : Guard := facts.types.anyKind travelSource [.package651a, .package651c]

def Facts.travelWithdrawal (facts : Facts) : Guard := .all [
  facts.types.inKind .package651a travelWithdrawalSource, facts.offPremises, .deny facts.travel.ordered]

def Channel.allowedForInsurance : Channel → Bool
  | .extraPayment | .paymentMethod | .hotline | .remainder => true | _ => false

def Channel.carriesInformation : Channel → Bool
  | .calls | .ordinaryInformation | .withdrawalInformation | .otherDistanceInformation | .financialInformation => true
  | _ => false

def Channel.allowedByList (facts : Facts) : Channel → Guard
  | .calls | .extraPayment | .paymentMethod | .remainder => .top
  | .hotline => .any [.deny facts.reducedListScope, facts.passenger]
  | .definitions | .withdrawalInformation | .withdrawal =>
    .any [.deny facts.reducedListScope, facts.socialOrHousingExtension]
  | _ => .deny facts.reducedListScope

def Facts.generalChannel (facts : Facts) (kind : Channel) : Guard := .all [
  facts.basic,
  kind.allowedByList facts,
  if kind.allowedForInsurance then .top else .deny facts.insuranceException,
  if kind == .hotline then .top else .deny facts.followup,
  if kind.carriesInformation then .deny facts.seriesInformationBar else .top]

def Facts.channel (facts : Facts) (kind : Channel) : Guard :=
  let core := if kind == .hotline then .any [facts.generalChannel kind, .all [facts.basic, facts.followup]]
    else facts.generalChannel kind
  let travel := match kind with
    | .extraPayment | .paymentMethod | .hotline | .remainder => .any [core, .all [facts.trader, facts.travelContract]]
    | .withdrawal => .any [.all [.deny facts.travelContract, core], facts.travelWithdrawal]
    | _ => .all [.deny facts.travelContract, core]
  let internal := if kind == .ordinaryInformation then
    .deny (.any [facts.offPremisesForScope, facts.distanceForScope, facts.financeKind.guard]) else .top
  .all [facts.base, travel, internal]

def Channel.all : List Channel := [.calls, .ordinaryInformation, .extraPayment, .paymentMethod, .hotline, .remainder,
  .definitions, .withdrawalInformation, .otherDistanceInformation, .financialInformation, .withdrawal, .otherChapter2]

inductive Effect where
  | channel (kind : Channel) (available : Bool)
  | regime (description : String)
  | businessPremises (venue : String)
  | qualifyingMedium (medium : String)
  | duty (description : String)
  | costCondition (component : String) (satisfied : Bool)
  | extraChargeRequirement (component : String) (satisfied : Bool)
  | ineffectiveFee (component : String) (reason : String)
  | noProviderFee (provider : String)
  | providerClaim (provider business : String)
  | contractRemainder
  deriving Repr

def Effect.render : Effect → String
  | .channel kind true => kind.label ++ " im geprüften Anwendungsumfang erreichbar"
  | .channel kind false => kind.label ++ " im geprüften Anwendungsumfang gesperrt"
  | .regime description => description
  | .businessPremises venue => venue ++ " ist ein Geschäftsraum im Sinne des § 312b Abs. 2"
  | .qualifyingMedium medium => medium ++ " ist ein Fernkommunikationsmittel nach § 312c Abs. 2"
  | .duty description => description
  | .costCondition component true => s!"Für {component} ist die Informationsbedingung des § 312a Abs. 2 Satz 2 erfüllt"
  | .costCondition component false => s!"{component} kann vom Verbraucher wegen der fehlenden Kosteninformation nicht verlangt werden"
  | .extraChargeRequirement component true => s!"Für {component} sind die Anforderungen an die Zusatzvereinbarung aus § 312a Abs. 3 erfüllt"
  | .extraChargeRequirement component false => s!"{component} ist nach § 312a Abs. 3 nicht vereinbart oder nicht Vertragsbestandteil geworden"
  | .ineffectiveFee component reason => s!"Vereinbarung zu {component} wegen {reason} unwirksam"
  | .noProviderFee provider => s!"Der Kunde schuldet {provider} kein Entgelt für den betroffenen Anruf (§ 312a Abs. 5 Satz 2)"
  | .providerClaim provider business => s!"{provider} darf von {business} das Entgelt für die bloße Telekommunikationsnutzung verlangen (§ 312a Abs. 5 Satz 3)"
  | .contractRemainder => "Vertrag bleibt im Übrigen wirksam (§ 312a Abs. 6)"

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (guard : Guard)
    (eventAt : Option Tick := none) : Branch Effect :=
  ⟨id, sources, facts.contract.id, effect, .all [facts.base, guard], some (eventAt.getD facts.contract.atTime)⟩

def Facts.scopeRules (facts : Facts) : List (Branch Effect) :=
  let contract := facts.contract.atTime
  let dataChoice : String → Evidence → Guard := fun source value => .all [facts.roles,
    fact source "Konkrete personenbezogene Daten als Bezugspunkt des Vertrags" value, .deny facts.data.exemptUse]
  let (series, longGap) := facts.financeStage.sameSeriesWithoutAgreement contract
  let extra : Guard := .all [facts.basic, facts.socialOrHousingExtension]
  let news : Guard := .all [facts.basic, facts.financeKind.guard]
  let travel : Guard := .all [facts.trader, facts.travelContract]
  let notary := fact notarySource "Vertrag tatsächlich notariell beurkundet" facts.notary.notarised
  [facts.branch "price-basis" [priceSource] (.regime "Kapitel 1 und 2 sind wegen der Preiszusage dem Grunde nach eröffnet")
     (.all [facts.roles, facts.price]),
   facts.branch "provided-personal-data" [dataSupplySource] (.regime "Kapitel 1 und 2 sind wegen der Bereitstellung personenbezogener Daten dem Grunde nach eröffnet")
     (dataChoice dataSupplySource facts.data.suppliedPersonalData),
   facts.branch "promised-personal-data" [dataPromiseSource] (.regime "Kapitel 1 und 2 sind wegen der zugesagten Bereitstellung personenbezogener Daten dem Grunde nach eröffnet")
     (dataChoice dataPromiseSource facts.data.promisedPersonalData),
   facts.branch "data-purpose-exemption" [dataUseSource] (.regime "Der konkrete Datenverarbeitungszweck sperrt den Datenweg des § 312 Abs. 1a")
     (.all [facts.roles, .any [fact dataSupplySource "Daten bereitgestellt" facts.data.suppliedPersonalData,
       fact dataPromiseSource "Datenbereitstellung versprochen" facts.data.promisedPersonalData], facts.data.exemptUse]),
   facts.branch "notarial-distance-finance" [notaryFinanceSource]
     (.regime "Der Finanzfernabsatzvertrag fällt aus der notariellen Bereichsausnahme heraus")
     (.all [facts.basic, notary, facts.distanceFinance]),
   facts.branch "voluntary-notarial-advice" [notaryInstructionSource]
     (.regime "Freiwillige Beurkundung erfüllt den Beratungszweig für die eingeschränkte Anwendbarkeit")
     (.all [facts.basic, notary, .deny facts.notary.required, .deny facts.distanceFinance, facts.notary.bothAdvisories]),
   facts.branch "passenger-keeps-hotline" [transportFeesSource] (.regime "Bei Personenbeförderung gilt zusätzlich § 312a Abs. 5")
     (.all [facts.basic, facts.passenger]),
   facts.branch "retain-distance-definitions" [retainedDefinitionSource]
     (.regime "Bei sozialen Diensten und den erfassten Wohnraummietverträgen bleiben die beiden Begriffsbestimmungen anwendbar") extra,
   facts.branch "retain-withdrawal-advice" [retainedInfoSource]
     (.regime "Zusatzkanal für Widerrufsbelehrung und weitere Angaben nach § 312d Abs. 1 i.V.m. Art. 246a § 1 Abs. 2 und 3 EGBGB") extra,
   facts.branch "retain-withdrawal-review" [retainedWithdrawalSource]
     (.regime "§ 312g ist über die Sonderregel für soziale Dienste oder Wohnraum zur gesonderten Prüfung eröffnet") extra,
   facts.branch "prior-viewing-rental" [viewingSource]
     (.regime "Bei Begründung des Wohnraummietverhältnisses nach Besichtigung entfallen die zusätzlichen Kanäle aus § 312 Abs. 3 Satz 1")
     (.all [facts.basic, facts.residentialLease, facts.housing.viewingException contract]),
   facts.branch "insurance-reduced-scope" [insuranceSource]
     (.regime "Für Versicherung oder Versicherungsvermittlung verbleiben im Anwendungsbereich nur § 312a Abs. 3 bis 6")
     (.all [facts.basic, facts.insuranceException]),
   facts.branch "initial-financial-arrangement" [arrangementSource]
     (.regime "Erstmalige Finanzvereinbarung ist der Bezugspunkt der Vorschriften der Kapitel 1 und 2 für diese Folge")
     (.all [news, facts.financeStage.initialGuard]),
   facts.branch "subsequent-financial-arrangement" [arrangementSource, arrangementFeesSource]
     (.regime "Finanzvorgang unter der früheren Vereinbarung behält § 312a Abs. 5 als eigenen Kanal") (.all [news, facts.followup]),
   facts.branch "initial-without-arrangement" [financialFirstSource]
     (.regime "Unternehmerinformationen bei erstem Finanzvorgang der Folge ohne ursprüngliche Vereinbarung prüfen")
     (.all [news, facts.financeStage.firstWithoutAgreement]),
   facts.branch "later-without-arrangement" [financialFirstSource]
     (.regime "Unternehmerinformationen werden beim Folgegeschäft ohne ursprüngliche Vereinbarung nicht nochmals vorausgesetzt")
     (.all [news, facts.seriesInformationBar]),
   facts.branch "new-series-after-one-year" [financialGapSource, financialFirstSource]
     (.regime "Strikt mehr als ein Jahr ohne gleichartigen Vorgang eröffnet eine neue Informationsfolge")
     (.all [news, series, longGap]),
   facts.branch "package-travel-channels" [travelSource]
     (.regime "Reisebezogene Kanäle sind § 312a Abs. 3 bis 6, § 312i, § 312j Abs. 2 bis 5 und § 312m") travel,
   facts.branch "package-travel-nonconsumer" [nonConsumerTravelSource]
     (.regime "Die unter § 312 Abs. 6 Satz 1 genannten Kanäle erfassen den Reisenden auch ohne Verbrauchereigenschaft")
     (.all [travel, .deny facts.consumer]),
   facts.branch "package-travel-possible-withdrawal" [travelWithdrawalSource]
     (.regime "§ 312g Abs. 1 ist für die bezeichnete Pauschalreise nach § 651a zur eigenständigen Prüfung eröffnet")
     facts.travelWithdrawal,
   facts.branch "package-travel-prior-order" [travelOrderSource]
     (.regime "Die vorhergehende Bestellung der tragenden mündlichen Verhandlungen sperrt den zusätzlichen Widerrufskanal")
     (.all [facts.types.inKind .package651a travelWithdrawalSource, facts.offPremises, facts.travel.ordered])] ++
  (facts.listExceptions.map fun (id, source, condition) =>
    facts.branch ("312-2-" ++ id) [partialSource, source]
      (.regime ("Fallgruppe der beschränkten Anwendbarkeit nach § 312 Abs. 2 mit Beleg " ++ source))
      (.all [facts.basic, condition])) ++
  (Channel.all.flatMap fun kind =>
    [facts.branch (kind.id ++ "-available") [] (.channel kind true) (facts.channel kind),
     facts.branch (kind.id ++ "-excluded") [] (.channel kind false) (.deny (facts.channel kind))])

def Facts.classificationRules (facts : Facts) : List (Branch Effect) :=
  let atTime := facts.contract.atTime
  let relevant : Guard := .all [facts.roles, facts.closed, facts.sales.conclusionCoherent atTime]
  let close := facts.sales.faceAtConclusion.selected.toList.map (·.venue)
  let offer := facts.sales.consumerOffer.selected.toList.map (·.contact.venue)
  let approaches := facts.sales.precedingApproach.selected.toList.map (·.contact.venue)
  let venues := close ++ offer ++ approaches
  let media := (facts.sales.distanceAtConclusion.selected.toList ++ facts.sales.negotiations).map (·.medium)
  [facts.branch "outside-conclusion" [outsideSource] (.regime "Außergeschäftsvertrag durch gleichzeitige Anwesenheit beim Außenschluss")
     (.all [relevant, facts.sales.atPlace atTime false]),
   facts.branch "outside-offer" [offerSource] (.regime "Außergeschäftsvertrag aufgrund eines unter Außenbedingungen abgegebenen Verbraucherangebots")
     (.all [relevant, facts.sales.outsideOffer atTime]),
   facts.branch "outside-approach" [approachSource] (.regime "Außergeschäftsvertrag nach unmittelbarer persönlicher und individueller Außenansprache")
     (.all [relevant, facts.sales.promptApproach atTime]),
   facts.branch "outside-excursion" [tourSource] (.regime "Außergeschäftsvertrag auf einem hierfür unternehmerseitig organisierten Ausflug")
     (.all [relevant, facts.sales.excursion atTime]),
   facts.branch "distance-contract" [remoteSource, systemSource] (.regime "Fernabsatzvertrag bei ausschließlicher Fernkommunikation im organisierten System")
     facts.distance,
   facts.branch "distance-without-system" [systemSource]
     (.regime "Gesondert belegtes Fehlen eines organisierten Vertriebs- oder Dienstleistungssystems schließt Fernabsatz aus")
     (.all [relevant, facts.sales.exclusiveDistance atTime, .deny facts.sales.organised])] ++
  (venues.mapIdx (fun index venue =>
    let suffix := "-" ++ toString (index + 1)
    [facts.branch ("fixed-venue" ++ suffix) [fixedSource] (.businessPremises venue.id) (venue.direct false),
     facts.branch ("movable-venue" ++ suffix) [mobileSource] (.businessPremises venue.id) (venue.direct true),
     facts.branch ("representative-venue" ++ suffix) [agentSiteSource, equivalentActorSource] (.businessPremises venue.id) venue.agentSpace])).flatten ++
  (if let some contact := facts.sales.faceAtConclusion.selected then
    [facts.branch "authorised-agent-at-conclusion" [equivalentActorSource]
      (.regime "Bezeichnete handelnde Person steht bei der Beurteilung des Vertriebswegs dem Unternehmer gleich")
      (.all [relevant, contact.meeting atTime equivalentActorSource, contact.actor.delegated equivalentActorSource,
        .check "Begegnung beim bezeichneten Vertragsschluss" (contact.event.atTime == atTime)])] else []) ++
  media.mapIdx (fun index medium =>
    facts.branch ("remote-medium-" ++ toString (index + 1)) [mediumSource] (.qualifyingMedium medium.label) medium.remote)

def Facts.callEvent (facts : Facts) : Guard := facts.call.start.guard "Beginn des bezeichneten Telefonanrufs" [callerSource]
  fun call => .all [call.observed facts.asOf "Telefonanruf" [callerSource],
    .any [.deny facts.closed, .check "Anbahnungsgespräch spätestens beim bezeichneten Vertragsschluss"
      (call.atTime ≤ facts.contract.atTime)]]

def Facts.businessCall (facts : Facts) : Guard := .all [facts.channel .calls, facts.callEvent,
  facts.call.caller.guard callerSource,
  fact callerSource "Anruf wurde von Unternehmerseite veranlasst" facts.call.initiatedByBusinessSide,
  fact purposeSource "Zweck des Anrufs ist der Abschluss des bezeichneten Vertrags" facts.call.seeksAgreement]

def Facts.financialCall (facts : Facts) : Guard := .all [facts.channel .calls, facts.callEvent,
  fact callRecordSource "Dieser Anruf gehört zur Anbahnung des bezeichneten Finanzvertrags im Fernabsatz"
    facts.call.forDistanceFinancialContract,
  .any [.all [facts.distanceFinance, facts.call.start.guard "Anruf gehört zeitlich zum Abschlussvorgang" [callRecordSource]
      (·.observed facts.contract.atTime "Anruf spätestens beim Vertragsschluss" [callRecordSource])],
    .all [.deny facts.closed, facts.financeKind.guard]],
  .any [fact callRecordSource "Dieser Anruf wird aufgezeichnet" facts.call.recorded,
    fact callRecordSource "Dieser Anruf könnte aufgezeichnet werden" facts.call.couldBeRecorded]]

def Facts.informationRules (facts : Facts) : List (Branch Effect) :=
  let ordinary := facts.channel .ordinaryInformation
  let instant : Guard := .all [
    fact infoSource "Geschäft des täglichen Lebens nach Art. 246 Abs. 2 EGBGB" facts.info.everydayTransaction,
    fact infoSource "Geschäft bei Vertragsschluss sofort erfüllt" facts.info.fulfilledImmediatelyAtConclusion]
  let cost : Guard := .all [ordinary, facts.closed,
    fact costsSource "Kostenposition ist identifiziert" (if facts.info.costComponent.isEmpty then .unknown else .yes),
    fact costsSource "Unternehmer verlangt den bezeichneten Fracht-, Liefer-, Versand- oder sonstigen Kostenposten"
      facts.info.relevantAdditionalCostStipulated]
  let informed := fact costsSource "Information über genau diese Kosten erfüllt Art. 246 Abs. 1 Nr. 3 EGBGB"
    facts.info.costInformationMeetsArt246_1_3
  let callAt := facts.call.start.selected.map (·.atTime)
  [facts.branch "beginning-caller-identity" [callerSource] (.duty "Anrufer hat zu Gesprächsbeginn die eigene Identität offenzulegen")
     facts.businessCall callAt,
   facts.branch "beginning-principal-identity" [principalSource] (.duty "Anrufer hat zu Gesprächsbeginn die Identität des Auftraggebers offenzulegen")
     (.all [facts.businessCall, facts.call.caller.delegated principalSource]) callAt,
   facts.branch "beginning-business-purpose" [purposeSource] (.duty "Anrufer hat zu Gesprächsbeginn den geschäftlichen Zweck des Anrufs offenzulegen")
     facts.businessCall callAt,
   facts.branch "financing-call-recording-information" [callRecordSource]
     (.duty "Unternehmer hat über Aufzeichnung oder mögliche Aufzeichnung des Telefonanrufs zu informieren")
     facts.financialCall callAt,
   facts.branch "ordinary-information-art-246" [infoSource]
     (.duty "Unternehmer muss die einschlägigen Informationen nach Art. 246 Abs. 1 EGBGB geben") (.all [ordinary, .deny instant]),
   facts.branch "ordinary-text-instruction-art-246" [infoSource]
     (.duty "Bei anderweitig belegtem Widerrufsrecht ist die Belehrung in Textform nach Art. 246 Abs. 3 EGBGB zu prüfen")
     (.all [ordinary, fact infoSource "Dem Verbraucher steht ein Widerrufsrecht aus gesonderter Prüfung zu"
       facts.info.hasIndependentWithdrawalRight]),
   facts.branch "ordinary-information-excluded" [infoExclusionSource]
     (.regime "§ 312a Abs. 2 Sätze 1 und 2 greifen bei Außergeschäfts-, Fernabsatz- oder Finanzdienstleistungsverträgen nicht")
     (.all [facts.basic, .any [facts.offPremisesForScope, facts.distanceForScope, facts.financeKind.guard]]),
   facts.branch "cost-information-condition-met" [costsSource] (.costCondition facts.info.costComponent true) (.all [cost, informed]),
   facts.branch "cost-information-condition-not-met" [costsSource] (.costCondition facts.info.costComponent false)
     (.all [cost, .deny informed])]

def Facts.extraChargeScope (facts : Facts) : Guard := .all [facts.channel .extraPayment, facts.closed,
  fact expressSource "Zusatzvereinbarung im bezeichneten Umfang individualisiert" (if facts.extraCharge.id.isEmpty then .unknown else .yes),
  fact expressSource "Verbraucher oder erfasster Reisender soll über das Entgelt der Hauptleistung hinaus zahlen"
    facts.extraCharge.beyondConsiderationForMainPerformance]

def Facts.expressCharge (facts : Facts) : Guard :=
  fact expressSource "Zusatzentgelt wurde ausdrücklich vereinbart" facts.extraCharge.explicitAgreement

def Facts.digitalPreselection (facts : Facts) : Guard := .all [
  fact presetSource "Vertrag im elektronischen Geschäftsverkehr" facts.extraCharge.electronicCommerce,
  fact presetSource "Unternehmer hat die Zustimmung durch Voreinstellung herbeigeführt"
    facts.extraCharge.producedByPreselection]

def Facts.paymentFeeScope (facts : Facts) : Guard := .all [facts.channel .paymentMethod, facts.closed,
  fact freePaymentSource "Zahlungsmittelvereinbarung identifiziert" (if facts.paymentFee.id.isEmpty then .unknown else .yes),
  fact freePaymentSource "Vereinbarung verpflichtet zu einem Entgelt für die Nutzung eines bestimmten Zahlungsmittels"
    facts.paymentFee.chargedForUseOfParticularMeans]

def Facts.noFreePayment (facts : Facts) : Guard := .deny
  (fact freePaymentSource "Gängige, zumutbare und unentgeltliche Zahlungsmöglichkeit besteht"
    facts.paymentFee.customaryReasonableFreeAlternative)

def Facts.excessPaymentFee (facts : Facts) : Guard := facts.paymentFee.amounts.exceeds
  "Zahlungsmittelentgelt geht über die Nutzungskosten des Unternehmers hinaus" paymentCostSource

def Facts.invalidHotline (facts : Facts) : Guard := .all [facts.channel .hotline, facts.closed,
  fact hotlineSource "Hotlinevereinbarung identifiziert" (if facts.hotline.id.isEmpty then .unknown else .yes),
  fact hotlineSource "Unternehmer hält Rufnummer für Fragen oder Erklärungen zu dem geschlossenen Vertrag bereit"
    facts.hotline.numberHeldForQuestionsOrStatements,
  fact hotlineSource "Vereinbarung verpflichtet den Kunden zur Zahlung für genau einen solchen Anruf"
    facts.hotline.agreedFeeForCallAboutThisConcludedContract,
  facts.hotline.amounts.exceeds "Vereinbartes Entgelt ist höher als die bloße Telekommunikationsnutzung" hotlineSource]

def Facts.usedHotline (facts : Facts) : Guard := .all [
  fact hotlineConsumerSource "Telekommunikationsanbieter für diesen Anruf bezeichnet"
    (if facts.hotline.provider.isEmpty then .unknown else .yes),
  facts.hotline.call.guard "Tatsächlicher Anruf zu diesem bereits geschlossenen Vertrag" [hotlineConsumerSource, hotlineProviderSource]
    fun call => .all [call.observed facts.asOf "Anruf beim Unternehmer" [hotlineConsumerSource],
      .check "Anruf nicht vor Vertragsschluss" (facts.contract.atTime ≤ call.atTime)]]

def Facts.feeRules (facts : Facts) : List (Branch Effect) :=
  let extra := facts.extraChargeScope
  let noExpress : Guard := .all [extra, .deny facts.expressCharge]
  let preset : Guard := .all [extra, facts.digitalPreselection]
  let noFree : Guard := .all [facts.paymentFeeScope, facts.noFreePayment]
  let excess : Guard := .all [facts.paymentFeeScope, facts.excessPaymentFee]
  let hotline := facts.invalidHotline
  let called : Guard := .all [hotline, facts.usedHotline]
  [facts.branch "express-extra-charge-required" [expressSource]
     (.duty "Unternehmer kann die Zusatzvergütung nur ausdrücklich vereinbaren") extra,
   facts.branch "extra-charge-requirements-met" [expressSource, presetSource]
     (.extraChargeRequirement facts.extraCharge.id true) (.all [extra, facts.expressCharge, .deny facts.digitalPreselection]),
   facts.branch "extra-charge-not-express" [expressSource] (.extraChargeRequirement facts.extraCharge.id false) noExpress,
   facts.branch "extra-charge-preselection" [presetSource] (.extraChargeRequirement facts.extraCharge.id false) preset,
   facts.branch "payment-fee-no-free-alternative" [freePaymentSource]
     (.ineffectiveFee facts.paymentFee.id "fehlender gängiger und zumutbarer unentgeltlicher Zahlungsmöglichkeit") noFree,
   facts.branch "payment-fee-excess" [paymentCostSource]
     (.ineffectiveFee facts.paymentFee.id "Überschreitung der dem Unternehmer entstehenden Zahlungsmittelkosten") excess,
   facts.branch "hotline-excess" [hotlineSource] (.ineffectiveFee facts.hotline.id "überhöhter Hotlinekosten") hotline,
   facts.branch "no-customer-fee-to-telecom" [hotlineConsumerSource, hotlineSource]
     (.noProviderFee facts.hotline.provider) called (facts.hotline.call.selected.map (·.atTime)),
   facts.branch "telecom-claim-against-business" [hotlineProviderSource, hotlineSource]
     (.providerClaim facts.hotline.provider facts.contract.business) called (facts.hotline.call.selected.map (·.atTime)),
   facts.branch "remainder-after-fee-defect" [remainderSource] .contractRemainder
     (.all [facts.channel .remainder, facts.closed, .any [noExpress, preset, noFree, excess, hotline],
       fact remainderSource "Restvertrag erfüllt seine übrigen Wirksamkeitsvoraussetzungen" facts.contract.otherwiseEffective])]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.scopeRules ++ facts.classificationRules ++ facts.informationRules ++ facts.feeRules

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem finance_recording_not_just_any_phone_call (facts : Facts) :
    facts.financialCall.established = true → facts.call.forDistanceFinancialContract = .yes ∧
      (facts.call.recorded = .yes ∨ facts.call.couldBeRecorded = .yes) := by
  intro supported
  have sem := (Guard.established_iff _ _).mp supported
  exact ⟨sem.2.2.1, sem.2.2.2.2⟩

theorem channel_requires_base (facts : Facts) (kind : Channel) :
    (facts.channel kind).established = true → facts.base.Holds true := by
  intro supported
  exact ((Guard.established_iff _ _).mp supported).1

namespace Examples

def seen (label : String) (tick : Tick) : Occurrence := ⟨label, tick, .yes⟩
def noted (item : α) : Record α := ⟨some item, .yes⟩
def absent : Record α := { closed := .yes }

def base : Facts := {
  asOf := 30
  contract := ⟨"Vertrag K", "Kunde K", "Unternehmen U", 14, .yes, .yes, .given .yes, .given .yes, .yes⟩
  pricePromised := .yes
  data := ⟨.no, .no, .no, .no⟩
  types := { closed := .yes }
  sales := {
    faceAtConclusion := absent, distanceAtConclusion := absent, consumerOffer := absent,
    precedingApproach := absent, trip := absent, negotiationsExhaustive := .yes,
    organisedDistanceSalesOrService := .no, intendedOffPremises := .no, intendedDistance := .no }
  notary := ⟨.no, .no, .no, .no⟩
  delivery := ⟨.other, .other, .no, .no, .no⟩
  telecom := ⟨.no, .no, .no, .other, .no, .no⟩
  exchange := ⟨some 14, absent, absent, .no, .no, none⟩
  housing := ⟨.no, absent, .no⟩
  financeKind := .outside
  financeStage := .standalone
  call := ⟨absent, .other, .no, .no, .no, .no, .no⟩
  travel := ⟨.no, .no⟩
  info := ⟨"Lieferzuschlag", .no, .no, .no, .no, .no⟩
  extraCharge := ⟨"Zusatzentgelt", .no, .no, .no, .no⟩
  paymentFee := ⟨"Zahlungsmittelentgelt", .no, .yes, {}⟩
  hotline := ⟨"Telefonentgelt", .no, .no, {}, absent, "Netz N"⟩ }

def street : Venue := ⟨"öffentlicher Gehweg", .neither, .other, .no, .no⟩
def shop : Venue := ⟨"Ladengeschäft", .fixedCommercial, .business, .yes, .yes⟩
def movingShop : Venue := ⟨"Verkaufsfahrzeug", .movableCommercial, .business, .no, .yes⟩
def agent : Actor := .agent "Vertriebsbeauftragte V" .yes
def agentShop : Venue := ⟨"Geschäftsraum von V", .fixedCommercial, agent, .yes, .yes⟩

def meeting (venue : Venue) (tick : Tick) (actor : Actor := .business) : Contact :=
  ⟨seen "Begegnung" tick, actor, venue, .yes⟩

def message (medium : Medium) (tick : Tick) (withoutPresence : Evidence := .yes) : Communication :=
  ⟨seen "Kommunikation" tick, .business, medium, withoutPresence⟩

def closeMeeting (venue : Venue) (actor : Actor := .business) : Facts := { base with
  sales := { base.sales with faceAtConclusion := noted (meeting venue 14 actor) } }

def closeOnline (kind : Medium := .digitalServiceDDG) : Facts := { base with sales := { base.sales with
  distanceAtConclusion := noted (message kind 14)
  negotiations := [message .email 11]
  organisedDistanceSalesOrService := .yes } }

def atOutside : Facts := closeMeeting street

def outsideOffer : Facts := { (closeMeeting shop) with sales := { (closeMeeting shop).sales with
  consumerOffer := noted ⟨meeting street 12, .yes⟩ } }

def immediateApproach (personal individual immediate : Evidence) (inside : Bool := true) : Facts :=
  let endScene := if inside then closeMeeting shop else closeOnline
  { endScene with sales := { endScene.sales with
    precedingApproach := noted ⟨meeting street 13, personal, individual, immediate⟩ } }

def onTrip : Facts := { base with sales := { base.sales with
  trip := noted ⟨seen "Werbeausflug" 11, .yes, .yes, .yes, .yes⟩ } }

def mixed : Facts := { (closeOnline) with sales := { (closeOnline).sales with
  negotiations := [message .email 10, message .inPerson 12 .no] } }

def addKind (facts : Facts) (kind : Kind) : Facts :=
  { facts with types := { facts.types with values := (kind, .yes) :: facts.types.values } }

def typed (kind : Kind) : Facts := addKind base kind

def dataCase (price : Evidence) (data : DataExchange) : Facts := { base with pricePromised := price, data }

def notarised (required lossInfo lossRight : Evidence) (facts : Facts := base) : Facts :=
  { facts with notary := ⟨.yes, required, lossInfo, lossRight⟩ }

def finance (kind : FinanceKind) (stage : FinanceStage := .standalone) : Facts :=
  { closeOnline with financeKind := kind, financeStage := stage }

def small (amount : Nat) (immediatePayment : Evidence := .yes) (facts : Facts := atOutside) : Facts := { facts with
  exchange := ⟨some 14, noted (seen "Leistung bewirkt" 14), noted (seen "Preis gezahlt" 14), .yes, immediatePayment, some amount⟩ }

def rented (k : Facts) (founding : Evidence) (visited : Record Occurrence) : Facts :=
  { addKind k .residentialTenancy with housing := ⟨founding, visited, .yes⟩ }

def noViewing := rented (closeOnline) .yes absent
def priorViewing := rented (closeOnline) .yes (noted (seen "Besichtigung in der Wohnung" 7))

def packageTravel (kind : Kind) (consumer oral ordered : Evidence) : Facts :=
  let facts := addKind atOutside kind
  { facts with contract := { facts.contract with customerStatus := .given consumer }, travel := ⟨oral, ordered⟩ }

def tradeCall (actor : Actor) (initiative : Evidence := .yes) : Facts := { base with
  call := ⟨noted (seen "Anruf" 10), actor, initiative, .yes, .no, .no, .no⟩ }

def financeCall (recorded couldBeRecorded : Evidence) (tick : Tick := 10) : Facts := { finance .credit with
  call := ⟨noted (seen "Telefongespräch über Finanzabschluss" tick), .business, .yes, .yes, .yes, recorded, couldBeRecorded⟩ }

def awaitConclusion : Facts := { tradeCall agent with
  contract := { base.contract with atTime := 10, concluded := .no } }

def costs (informed : Evidence) : Facts := { base with info := { base.info with
  relevantAdditionalCostStipulated := .yes, costInformationMeetsArt246_1_3 := informed } }

def extraFee (express digital preset : Evidence) : Facts := { base with
  extraCharge := ⟨"zusätzliche Servicegebühr", .yes, express, digital, preset⟩ }

def paymentMethodFee (alternative : Evidence) (agreed : Nat) : Facts := { base with
  paymentFee := ⟨"Gebühr für Zahlungsart", .yes, alternative, ⟨some agreed, some 100⟩⟩ }

def hotlineFee (agreed : Nat) (used : Record Occurrence := noted (seen "Frage zum bestehenden Vertrag" 20)) : Facts :=
  { base with hotline := ⟨"Hotlinezuschlag", .yes, .yes, ⟨some agreed, some 100⟩, used, "Netzbetreiber N"⟩ }

def identityFacts (party actName : String) (privatePurpose : Evidence) : CivilIdentity.TransactionFacts := {
  party, asOf := 30, act := seen actName 14, participant := .naturalPerson,
  predominantlyOutsideBusinessAndIndependentOccupation := privatePurpose,
  actedInBusinessOrIndependentOccupation := if privatePurpose == .yes then .no else .yes }

def linkedRoles (name : String) : Facts := { base with contract := { base.contract with
  customerStatus := .assessed (identityFacts base.contract.customer name .yes)
  businessStatus := .assessed (identityFacts base.contract.business name .no) } }

end Examples

open Examples

theorem price_and_data_are_independent :
    (dataCase .yes ⟨.yes, .no, .yes, .no⟩).hasFinding "price-basis" = true ∧
    (dataCase .yes ⟨.yes, .no, .yes, .no⟩).hasFinding "data-purpose-exemption" = true ∧
    (dataCase .no ⟨.yes, .no, .yes, .no⟩).basic.established false = true ∧
    (dataCase .no ⟨.no, .yes, .no, .yes⟩).hasFinding "promised-personal-data" = true ∧
    (dataCase .no ⟨.yes, .no, .unknown, .unknown⟩).openFinding "provided-personal-data" = true := by decide

theorem notarisation_requires_both_advisories_when_voluntary :
    (notarised .yes .no .no).notarialException.established = true ∧
    (notarised .no .yes .yes).notarialException.established = true ∧
    (notarised .no .yes .no).notarialException.established false = true ∧
    (notarised .no .yes .unknown).openFinding "312-2-notarial" = true ∧
    (notarised .yes .yes .yes (finance .credit)).hasFinding "notarial-distance-finance" = true := by decide

theorem partial_channels_after_classified_exceptions :
    ((typed .consumerBuilding).channel .calls).established = true ∧
    ((typed .consumerBuilding).channel .ordinaryInformation).established false = true ∧
    ((typed .enforcementSale).channel .extraPayment).established = true ∧
    ((typed .passengerCarriage).channel .hotline).established = true ∧
    ((typed .passengerCarriage).channel .withdrawal).established false = true := by decide

theorem all_list_exceptions_have_kernel_witnesses :
    let delivery : Facts := { base with delivery := ⟨.food, .residence, .yes, .yes, .yes⟩ }
    let payphone : Facts := { base with telecom := ⟨.yes, .yes, .yes, .other, .no, .no⟩ }
    let connection : Facts := { base with telecom := ⟨.no, .no, .no, .internet, .yes, .yes⟩ }
    ([ (notarised .yes .no .no, "notarial"), (typed .grantLandRight, "land"),
       (typed .consumerBuilding, "building"), (typed .childCare, "social"), (noViewing, "housing"),
       (typed .timeShare, "holiday"), (typed .treatment, "treatment"), (delivery, "supply"),
       (typed .vendingMachine, "automated"), (payphone, "payphone"), (connection, "single-connection"),
       (small 4000, "forty"), (typed .judicialSale, "judicial"), (typed .passengerCarriage, "transport")
     ].all fun (facts, id) => facts.hasFinding ("312-2-" ++ id)) = true := by decide

theorem small_exchange_requires_immediate_performance :
    (small 4000).hasFinding "312-2-forty" = true ∧
    (small 4001).smallExchange.established false = true ∧
    (small 4000 .no).smallExchange.established false = true ∧
    (small 4000 .yes (closeMeeting shop)).smallExchange.established false = true ∧
    (small 4000 .unknown).openFinding "312-2-forty" = true := by decide

theorem residential_viewing_does_not_remove_other_scope :
    (noViewing.channel .withdrawalInformation).established = true ∧
    (noViewing.channel .otherDistanceInformation).established false = true ∧
    (priorViewing.channel .withdrawal).established false = true ∧
    (priorViewing.channel .extraPayment).established = true ∧
    ((rented (closeOnline) .no (noted (seen "Besichtigung" 7))).channel .withdrawal).established = true ∧
    ((typed .longTermCare).channel .definitions).established = true := by decide

theorem insurance_and_intermediation_keep_only_designated_a_channels :
    ((typed .insurance).channel .paymentMethod).established = true ∧
    ((typed .insurance).channel .calls).established false = true ∧
    ((typed .insuranceIntermediation).channel .hotline).established = true ∧
    ((typed .insuranceIntermediation).channel .withdrawal).established false = true := by decide

theorem financial_events_distinguish_initial_transactions_and_reset :
    ((finance .banking (.initial .successive)).channel .financialInformation).established = true ∧
    ((finance .banking (.underArrangement .temporallyConnectedSameKind 6 .yes)).channel .financialInformation).established false = true ∧
    ((finance .banking (.underArrangement .successive 6 .yes)).channel .hotline).established = true ∧
    ((finance .banking (.laterWithoutArrangement 6 .yes .no)).channel .financialInformation).established false = true ∧
    ((finance .banking (.laterWithoutArrangement 6 .yes .no)).channel .paymentMethod).established = true ∧
    ((finance .banking (.laterWithoutArrangement 6 .yes .yes)).channel .financialInformation).established = true ∧
    (finance .banking (.laterWithoutArrangement 6 .yes .unknown)).openFinding "financial-information-available" = true := by decide

theorem package_travel_distinguishes_fee_and_withdrawal_scope :
    ((packageTravel .package651a .no .no .no).channel .extraPayment).established = true ∧
    ((packageTravel .package651a .no .no .no).channel .withdrawal).established false = true ∧
    ((packageTravel .package651a .yes .yes .no).channel .withdrawal).established = true ∧
    ((packageTravel .package651a .yes .yes .yes).channel .withdrawal).established false = true ∧
    ((packageTravel .package651c .yes .yes .no).channel .withdrawal).established false = true ∧
    (packageTravel .package651a .yes .yes .unknown).openFinding "package-travel-possible-withdrawal" = true := by decide

theorem outside_cases_and_business_premises_distinguished :
    atOutside.offPremises.established = true ∧ outsideOffer.offPremises.established = true ∧
    (immediateApproach .yes .yes .yes).offPremises.established = true ∧
    (immediateApproach .yes .yes .yes false).offPremises.established = true ∧
    (immediateApproach .yes .no .yes).offPremises.established false = true ∧
    onTrip.offPremises.established = true ∧ (closeMeeting movingShop).offPremises.established false = true ∧
    (closeMeeting agentShop agent).offPremises.established false = true ∧
    (closeMeeting { movingShop with habitualActivity := .no }).offPremises.established = true := by decide

theorem distance_needs_the_entire_negotiation_and_organised_system :
    let occasional : Facts := { closeOnline with sales := { (closeOnline).sales with organisedDistanceSalesOrService := .no } }
    (closeOnline).distance.established = true ∧ mixed.distance.established false = true ∧
    occasional.hasFinding "distance-without-system" = true := by decide

theorem partial_negotiation_log_is_open :
    let incomplete : Facts := { closeOnline with sales := { (closeOnline).sales with negotiationsExhaustive := .no } }
    incomplete.openFinding "distance-contract" = true := by decide

theorem listed_remote_media_are_executable :
    ([Medium.letter, .catalogue, .phone, .fax, .email, .sms, .broadcasting, .digitalServiceDDG,
      .other "Beurteilte Verbindung" .yes].all fun medium => (closeOnline medium).distance.established) = true ∧
    ((closeOnline (.other "Ungeklärte Verbindung" .unknown)).openFinding "distance-contract") = true := by decide

theorem caller_and_recording_requirements_are_separate :
    awaitConclusion.hasFinding "beginning-principal-identity" = true ∧
    (tradeCall .business).hasFinding "beginning-caller-identity" = true ∧
    (tradeCall .business).hasFinding "beginning-principal-identity" = false ∧
    (tradeCall .business .no).hasFinding "beginning-business-purpose" = false ∧
    (financeCall .yes .no).hasFinding "financing-call-recording-information" = true ∧
    (financeCall .no .yes).hasFinding "financing-call-recording-information" = true ∧
    (financeCall .no .yes 22).hasFinding "financing-call-recording-information" = false := by decide

theorem cost_information_and_electronic_preselection_are_separate :
    (costs .yes).hasFinding "cost-information-condition-met" = true ∧
    (costs .no).hasFinding "cost-information-condition-not-met" = true ∧
    (costs .unknown).openFinding "cost-information-condition-met" = true ∧
    (extraFee .yes .yes .yes).hasFinding "extra-charge-preselection" = true ∧
    (extraFee .yes .yes .no).hasFinding "extra-charge-requirements-met" = true ∧
    (extraFee .no .no .no).hasFinding "extra-charge-not-express" = true := by decide

theorem ordinary_information_respects_article_246_and_sales_form :
    let instant : Facts := { base with info := { base.info with
      everydayTransaction := .yes, fulfilledImmediatelyAtConclusion := .yes } }
    let plannedRemote : Facts := { awaitConclusion with sales := { awaitConclusion.sales with intendedDistance := .yes } }
    base.hasFinding "ordinary-information-art-246" = true ∧
    instant.hasFinding "ordinary-information-art-246" = false ∧
    atOutside.hasFinding "ordinary-information-excluded" = true ∧
    (closeOnline).hasFinding "ordinary-information-excluded" = true ∧
    ({ closeMeeting shop with financeKind := .investment } : Facts).hasFinding "ordinary-information-excluded" = true ∧
    plannedRemote.hasFinding "ordinary-information-excluded" = true := by decide

theorem payment_alternative_and_cost_ceiling :
    (paymentMethodFee .no 100).hasFinding "payment-fee-no-free-alternative" = true ∧
    (paymentMethodFee .no 100).hasFinding "payment-fee-excess" = false ∧
    (paymentMethodFee .yes 101).hasFinding "payment-fee-excess" = true ∧
    (paymentMethodFee .yes 100).hasFinding "payment-fee-excess" = false ∧
    (paymentMethodFee .unknown 100).openFinding "payment-fee-no-free-alternative" = true := by decide

theorem hotline_fee_and_recourse :
    (hotlineFee 101).hasFinding "hotline-excess" = true ∧
    (hotlineFee 101).hasFinding "no-customer-fee-to-telecom" = true ∧
    (hotlineFee 101).hasFinding "telecom-claim-against-business" = true ∧
    (hotlineFee 101).hasFinding "remainder-after-fee-defect" = true ∧
    (hotlineFee 101 absent).hasFinding "hotline-excess" = true ∧
    (hotlineFee 101 absent).hasFinding "telecom-claim-against-business" = false ∧
    (hotlineFee 100).hasFinding "hotline-excess" = false := by decide

theorem roles_are_reused_only_for_the_identified_transaction :
    (linkedRoles "Vertrag K").roles.established = true ∧
    (linkedRoles "Anderer Vertrag").openFinding "price-basis" = true := by decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  ⟨"V312-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.asOf, [], []⟩

private def legalKindCases : List PackageCase :=
  ([ ("land-grant", Kind.grantLandRight), ("land-acquire", .acquireLandRight), ("land-transfer", .transferLandRight),
    ("consumer-building", .consumerBuilding), ("childcare", .childCare), ("social-assistance", .socialAssistance),
    ("longterm-care", .longTermCare), ("other-social", .socialOther),
    ("time-share", .timeShare), ("long-holiday", .longTermHoliday), ("holiday-intermediation", .timeShareIntermediation),
    ("time-share-exchange", .timeshareExchange), ("treatment", .treatment), ("vending", .vendingMachine),
    ("automated-room", .automatedRoom), ("enforcement", .enforcementSale), ("judicial", .judicialSale),
    ("passenger", .passengerCarriage), ("insurance", .insurance), ("insurance-agent", .insuranceIntermediation)
  ] : List (String × Kind)).map fun (id, kind) => exampleCase id ("Rechtlich beurteilte Fallgruppe " ++ kind.label ++ ".") (typed kind)

private def mediumCases : List PackageCase :=
  ([ ("letter", Medium.letter), ("catalogue", .catalogue), ("phone", .phone), ("fax", .fax), ("email", .email),
    ("sms", .sms), ("broadcasting", .broadcasting), ("digital-ddg", .digitalServiceDDG),
    ("other-medium", .other "Sonstige Fernverbindung mit beurteilten Eigenschaften" .yes)
  ] : List (String × Medium)).map fun (id, kind) => exampleCase ("medium-" ++ id)
    ("Fernkommunikation unter Verwendung von " ++ kind.label ++ " im organisierten System.") (closeOnline kind)

private def financeNotaryCases : List PackageCase :=
  ([ ("banking", FinanceKind.banking), ("credit", .credit), ("insurance-related", .insuranceRelated),
    ("individual-retirement", .individualRetirement), ("investment", .investment), ("payment", .payment)
  ] : List (String × FinanceKind)).map fun (id, kind) => exampleCase ("notary-finance-" ++ id)
    ("Notariell beurkundete Finanzdienstleistung im Fernabsatz. Gesetzliche Einordnung als " ++ kind.label ++ ".")
    (notarised .yes .no .no (finance kind))

def package : Package := ⟨"consumer-contract-scope", "§§ 312–312c BGB – Verbraucherverträge und besondere Vertriebsformen",
  [exampleCase "price" "Preisversprechen und belegte Rollen im gewöhnlichen Verbrauchervertrag." base,
   exampleCase "price-with-exempt-data" "Preisversprechen und zusätzlich Datenverarbeitung ausschließlich für die Erfüllung." (dataCase .yes ⟨.yes, .no, .yes, .no⟩),
   exampleCase "data-supplied" "Kein Preisversprechen. Personenbezogene Daten sind bereitgestellt und werden zusätzlich für Werbung verarbeitet." (dataCase .no ⟨.yes, .no, .no, .yes⟩),
   exampleCase "data-promise" "Kein Preisversprechen. Verpflichtung zur Bereitstellung personenbezogener Daten für einen weiteren Verarbeitungszweck." (dataCase .no ⟨.no, .yes, .no, .yes⟩),
   exampleCase "data-exempt" "Nur zur Leistungserfüllung benötigte Datenverarbeitung und kein Preis." (dataCase .no ⟨.yes, .no, .yes, .no⟩),
   exampleCase "data-unknown" "Ausschließlichkeit der Datenverarbeitungszwecke offen." (dataCase .no ⟨.yes, .no, .unknown, .unknown⟩),
   exampleCase "data-disputed" "Die angeblich ausschließliche Verarbeitung für Leistungspflichten steht neben Belegen für einen zusätzlichen Zweck." (dataCase .no ⟨.yes, .no, .yes, .yes⟩),
   exampleCase "notary-required" "Gesetzlich erforderliche und tatsächlich erfolgte notarielle Beurkundung außerhalb des Finanzfernabsatzes." (notarised .yes .no .no),
   exampleCase "notary-voluntary" "Freiwillige Beurkundung nach Belehrung über Wegfall der Informationspflichten und des Widerrufsrechts." (notarised .no .yes .yes),
   exampleCase "notary-one-advisory" "Bei freiwilliger Beurkundung wurde nur der Wegfall der Information belehrt." (notarised .no .yes .no),
   exampleCase "notary-open" "Ob der Notar auch über den Wegfall des Widerrufsrechts belehrte, bleibt offen." (notarised .no .yes .unknown),
   exampleCase "supply-food" "Unternehmer liefert Lebensmittel durch häufige regelmäßige Fahrten an den Wohnsitz." { base with delivery := ⟨.food, .residence, .yes, .yes, .yes⟩ },
   exampleCase "supply-beverages" "Unternehmer liefert Getränke durch häufige und regelmäßige Fahrten am Aufenthaltsort." { base with delivery := ⟨.beverages, .currentStay, .yes, .yes, .yes⟩ },
   exampleCase "supply-household" "Unternehmer liefert täglichen Haushaltsbedarf durch häufige und regelmäßige Fahrten am Arbeitsplatz." { base with delivery := ⟨.dailyHousehold, .workplace, .yes, .yes, .yes⟩ },
   exampleCase "supply-rare" "Lebensmittellieferung an den Wohnsitz auf einer gelegentlichen Fahrt." { base with delivery := ⟨.food, .residence, .yes, .no, .no⟩ },
   exampleCase "public-payphone" "Vertrag mit dem Betreiber über die Nutzung des öffentlichen Münz- oder Kartentelefons." { base with telecom := { base.telecom with contractedWithOperator := .yes, usesPublicCoinOrCardPhone := .yes, forUseOfThatPhone := .yes } },
   exampleCase "single-telephone" "Nur eine vom Verbraucher selbst hergestellte Telefonverbindung." { base with telecom := { base.telecom with connection := .telephone, singleConnection := .yes, establishedByConsumer := .yes } },
   exampleCase "single-internet" "Nur eine vom Verbraucher selbst hergestellte Internetverbindung." { base with telecom := { base.telecom with connection := .internet, singleConnection := .yes, establishedByConsumer := .yes } },
   exampleCase "single-fax" "Nur eine vom Verbraucher selbst hergestellte Telefaxverbindung." { base with telecom := { base.telecom with connection := .fax, singleConnection := .yes, establishedByConsumer := .yes } },
   exampleCase "forty" "Gemeldete Leistung und Zahlung erfolgen im Außergeschäft bei Verhandlungsende. Geschuldet sind genau 40 EUR." (small 4000),
   exampleCase "forty-above" "Sofort beiderseits erfülltes Außergeschäft mit 40,01 EUR Entgelt." (small 4001),
   exampleCase "forty-delayed" "40 EUR im Außergeschäft mit belegter fehlender sofortiger Zahlung." (small 4000 .no),
   exampleCase "forty-payment-open" "Sofortigkeit der Zahlung im Außergeschäft bleibt offen." (small 4000 .unknown),
   exampleCase "flat-no-viewing" "Fernabsatz über Wohnraummiete ohne vorherige Besichtigung." noViewing,
   exampleCase "flat-prior-viewing" "Fernabsatz über Begründung eines Mietverhältnisses nach Besichtigung genau dieser Wohnung." priorViewing,
   exampleCase "flat-later-agreement" "Gesonderte Vereinbarung ohne Begründung eines Mietverhältnisses. Der Mieter hat zuvor besichtigt." (rented (closeOnline) .no (noted (seen "Besichtigung" 7))),
   exampleCase "flat-viewing-open" "Begründung eines Wohnraummietverhältnisses. Eine vorherige Besichtigung bleibt offen." (rented (closeOnline) .yes {}),
   exampleCase "first-financial-arrangement" "Erstmaliger Rahmenvertrag für aufeinanderfolgende Finanzgeschäfte." (finance .banking (.initial .successive)),
   exampleCase "arranged-financial-followup" "Zeitlich zusammenhängender gleichartiger Vorgang unter der bezeichneten ursprünglichen Vereinbarung." (finance .banking (.underArrangement .temporallyConnectedSameKind 6 .yes)),
   exampleCase "financial-first-without-arrangement" "Erster Finanzvorgang in einer Folge ohne Rahmenvereinbarung." (finance .banking .firstWithoutArrangement),
   exampleCase "financial-within-year" "Gleichartiger Folgegeschäftsvorgang ohne Rahmenvertrag. Der rechtlich beurteilte Abstand beträgt genau ein Jahr." (finance .banking (.laterWithoutArrangement 6 .yes .no)),
   exampleCase "financial-more-than-year" "Rechtlich bestimmter Abstand von mehr als einem Jahr zum letzten gleichartigen Vorgang." (finance .banking (.laterWithoutArrangement 6 .yes .yes)),
   exampleCase "financial-gap-open" "Zeitabstand von mehr als einem Jahr zum gleichartigen Vorgang ist nicht festgestellt." (finance .banking (.laterWithoutArrangement 6 .yes .unknown)),
   exampleCase "travel-nonconsumer" "Reisender ist kein Verbraucher. Pauschalreise nach § 651a." (packageTravel .package651a .no .no .no),
   exampleCase "travel-consumer" "Verbraucher schließt Pauschalreise nach § 651a auf dem Gehweg. Keine frühere Bestellung der tragenden mündlichen Verhandlungen." (packageTravel .package651a .yes .yes .no),
   exampleCase "travel-ordered" "Die mündlichen Verhandlungen über die außerhalb geschlossene Pauschalreise beruhen auf vorheriger Verbraucherbestellung." (packageTravel .package651a .yes .yes .yes),
   exampleCase "travel-order-open" "Vorherige Bestellung der tragenden mündlichen Verhandlungen über die Pauschalreise ist offen." (packageTravel .package651a .yes .yes .unknown),
   exampleCase "travel-651c" "Verbraucherfall nach § 651c. Die gesonderte Reisewiderrufsregel nennt § 651a." (packageTravel .package651c .yes .yes .no),
   exampleCase "caller-before-conclusion" "Die Vertriebsperson ruft im Auftrag an, um den konkret bezeichneten Verbrauchervertrag erst abzuschließen." awaitConclusion,
   exampleCase "caller-direct" "Unternehmer ruft selbst an, um den bezeichneten Vertrag zu schließen." (tradeCall .business),
   exampleCase "caller-consumer-initiated" "Verbraucher ruft selbst an. Kein unternehmerseitig ausgelöster Abschlussanruf." (tradeCall .business .no),
   exampleCase "call-recorded" "Der Finanzfernabsatzanruf wird aufgezeichnet." (financeCall .yes .no),
   exampleCase "call-could-record" "Im konkreten Finanzfernabsatzanruf wäre eine Aufzeichnung möglich." (financeCall .no .yes),
   exampleCase "call-could-record-open" "Tatsächliche Aufzeichnung ausgeschlossen. Aufzeichnungsmöglichkeit offen." (financeCall .no .unknown),
   exampleCase "ordinary-information" "Gewöhnliches Geschäft im Laden mit gesondert belegtem Widerrufsrecht." { base with info := { base.info with hasIndependentWithdrawalRight := .yes } },
   exampleCase "ordinary-information-daily" "Geschäft des täglichen Lebens und sofortige Erfüllung bei Vertragsschluss." { base with info := { base.info with everydayTransaction := .yes, fulfilledImmediatelyAtConclusion := .yes } },
   exampleCase "ordinary-information-financial" "Finanzdienstleistung wird im Laden abgeschlossen. § 312a Abs. 2 bleibt ausgeschlossen." { closeMeeting shop with financeKind := .investment },
   exampleCase "additional-costs-met" "Lieferzuschlag mit beurteiltem Nachweis nach Art. 246 Abs. 1 Nr. 3 EGBGB." (costs .yes),
   exampleCase "additional-costs-no" "Der bezeichnete Lieferzuschlag ist nicht im gesetzlich erforderlichen Umfang offengelegt." (costs .no),
   exampleCase "additional-costs-open" "Die Offenlegung des Lieferzuschlags ist rechtlich noch nicht festgestellt." (costs .unknown),
   exampleCase "extra-charge-implicit" "Zusatzgebühr zum Hauptleistungspreis nur stillschweigend erfasst." (extraFee .no .no .no),
   exampleCase "extra-charge-preset" "Zusatzgebühr wurde im elektronischen Geschäftsverkehr per Voreinstellung herbeigeführt." (extraFee .yes .yes .yes),
   exampleCase "extra-charge-clear" "Zusatzgebühr wurde ausdrücklich und ohne elektronische Voreinstellung vereinbart." (extraFee .yes .yes .no),
   exampleCase "extra-charge-preset-open" "Ausdrückliche Zusatzgebühr im elektronischen Geschäftsverkehr. Herkunft der Vorauswahl ist offen." (extraFee .yes .yes .unknown),
   exampleCase "payment-no-free" "Keine gängige zumutbare unentgeltliche Zahlungsoption, Entgelt entspricht exakt den Kosten." (paymentMethodFee .no 100),
   exampleCase "payment-overcharge" "Kostenfreie Alternative vorhanden, aber das Entgelt liegt über den Kosten der gewählten Zahlungsart." (paymentMethodFee .yes 101),
   exampleCase "payment-exact-costs" "Kostenfreie geeignete Alternative und exakt kostendeckendes Zahlungsmittelentgelt." (paymentMethodFee .yes 100),
   exampleCase "payment-free-open" "Kosten exakt erreicht. Kostenfreie zumutbare Alternative bleibt offen." (paymentMethodFee .unknown 100),
   exampleCase "hotline-excess" "Verbraucher hat wegen eines bestehenden Vertrags angerufen. Der vereinbarte Preis übersteigt die reine Telekommunikationsnutzung." (hotlineFee 101),
   exampleCase "hotline-costs" "Hotlineentgelt entspricht dem Entgelt für die bloße Telekommunikationsnutzung." (hotlineFee 100),
   exampleCase "hotline-no-call" "Überhöhte Hotlinevereinbarung für einen bestehenden Vertrag. Ein Anruf ist nicht erfolgt." (hotlineFee 101 absent),
   exampleCase "outside-conclusion" "Unternehmer und Verbraucher schließen den Vertrag gleichzeitig körperlich anwesend auf dem Gehweg." atOutside,
   exampleCase "outside-consumer-offer" "Verbraucher gibt das später angenommene Angebot bei einer Begegnung auf dem Gehweg ab." outsideOffer,
   exampleCase "outside-approach" "Unmittelbare persönliche und individuelle Ansprache auf dem Gehweg, Abschluss im Laden." (immediateApproach .yes .yes .yes),
   exampleCase "outside-approach-then-distance" "Unmittelbare persönliche und individuelle Ansprache auf dem Gehweg, Abschluss per Fernkommunikation. Ansprache ist bei der Tatsachenbewertung noch keine Vertragsverhandlung." (immediateApproach .yes .yes .yes false),
   exampleCase "outside-approach-individual-open" "Persönliche Ansprache vor Ladenschluss. Individuelle Ansprache ist nicht festgestellt." (immediateApproach .yes .unknown .yes),
   exampleCase "outside-excursion" "Unternehmerseitig organisierter Werbeausflug mit Abschlussziel und tatsächlichem Vertragsschluss auf dem Ausflug." onTrip,
   exampleCase "fixed-premises" "Abschluss im dauerhaft genutzten unbeweglichen Ladengeschäft." (closeMeeting shop),
   exampleCase "mobile-premises" "Abschluss in einem gewöhnlich eingesetzten Verkaufsfahrzeug." (closeMeeting movingShop),
   exampleCase "occasional-mobile" "Gewerblicher Verkaufswagen, der hier gewöhnlich nicht eingesetzt wird." (closeMeeting { movingShop with habitualActivity := .no }),
   exampleCase "representative-premises" "Abschluss mit der beauftragten Vertriebsperson in ihrem gewöhnlich genutzten Gewerberaum." (closeMeeting agentShop agent),
   exampleCase "mixed-negotiations" "Rechtlich erhebliche Verhandlung im Laden und weitere Fernverhandlung. Fernschluss im organisierten System." mixed,
   exampleCase "distance-occasional" "Ausschließliche Fernkommunikation ohne organisiertes Vertriebssystem." { closeOnline with sales := { (closeOnline).sales with organisedDistanceSalesOrService := .no } },
   exampleCase "distance-log-incomplete" "Bekannte Verhandlungen und Schluss per Fernkommunikation. Das Protokoll rechtlich maßgeblicher Verhandlungen ist ausdrücklich unvollständig." { closeOnline with sales := { (closeOnline).sales with negotiationsExhaustive := .no } },
   exampleCase "distance-system-open" "Ausschließliche Fernkommunikation belegt. Organisation des Vertriebssystems offen." { closeOnline with sales := { (closeOnline).sales with organisedDistanceSalesOrService := .unknown } },
   exampleCase "roles-matched" "Verbraucher- und Unternehmertatsachen wurden für genau dieses Geschäft nach §§ 13, 14 BGB geprüft." (linkedRoles "Vertrag K"),
   exampleCase "roles-other-contract" "Die Rollenprüfung bezieht sich auf ein anderes Geschäft." (linkedRoles "Anderer Vertrag")] ++
  legalKindCases ++ mediumCases ++ financeNotaryCases⟩

end GermanLegalLean.BGB.ConsumerContractScope
