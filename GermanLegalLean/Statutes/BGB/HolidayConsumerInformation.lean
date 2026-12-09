import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.HolidayRightsContracts

namespace GermanLegalLean.BGB.HolidayConsumerInformation

open PerformanceBreach (Occurrence)
open ConsumerContractScope (Contract)

abbrev priorInformationSource := "bgb.482.1.1.prior-information-before-consumer-statement"
abbrev clearInformationSource := "bgb.482.1.2.clear-and-understandable-information"
abbrev advertisingSource := "bgb.482.2.1.notice-where-to-obtain-information"
abbrev invitationSource := "bgb.482.2.2.invitation-identifies-commercial-character"
abbrev availabilitySource := "bgb.482.2.3.information-accessible-throughout-event"
abbrev investmentAdvertisingSource := "bgb.482.3.1.prohibited-investment-advertising"
abbrev investmentSaleSource := "bgb.482.3.1.prohibited-investment-sale"
abbrev withdrawalNoticeSource := "bgb.482a.1.text-withdrawal-notice-before-conclusion"
abbrev writtenConfirmationSource := "bgb.482a.2.written-confirmation-of-receipt"
abbrev withdrawalFormSource := "bgb.482a.3.withdrawal-information-form-details"

inductive ContractClass where
  | timeshare | longTermHoliday | intermediation | exchangeSystem | other | unknown | disputed
  deriving BEq, Repr

inductive Annex where
  | timeshareI | holidayII | intermediationIII | exchangeIV
  deriving BEq, DecidableEq, Repr

def Annex.label : Annex → String
  | .timeshareI => "Anhang I" | .holidayII => "Anhang II"
  | .intermediationIII => "Anhang III" | .exchangeIV => "Anhang IV"

def ContractClass.annex : ContractClass → Option Annex
  | .timeshare => some .timeshareI | .longTermHoliday => some .holidayII
  | .intermediation => some .intermediationIII | .exchangeSystem => some .exchangeIV
  | _ => none

def ContractClass.support (kind : ContractClass) (accepted : ContractClass → Bool) : Evidence :=
  match kind with
  | .unknown => .unknown | .disputed => .disputed
  | k => if accepted k then .yes else .no

def ContractClass.fromFamily : HolidayRightsContracts.Family → ContractClass
  | .timeshare => .timeshare | .longTermHolidayProduct => .longTermHoliday
  | .mediation => .intermediation | .exchangeSystem => .exchangeSystem

structure OfferQualification where
  facts : HolidayRightsContracts.Facts
  family : HolidayRightsContracts.Family
  deriving Repr

structure MarketOffer where
  id : String
  object : String
  supplier : String
  contractClass : ContractClass
  asOf : Tick
  pinnedLegalRegimeApplies : Evidence := .unknown
  classifiedForThisOffer : Evidence := .unknown
  occursInSupplierBusiness : Evidence := .unknown
  qualification : Option OfferQualification := none
  deriving Repr

def MarketOffer.subject (f : MarketOffer) : String := s!"Vertragsangebot {f.id} über {f.object}, Unternehmer {f.supplier}"

def MarketOffer.classSupport (f : MarketOffer) (accepted : ContractClass → Bool) : Evidence :=
  match f.classifiedForThisOffer with
  | .yes => f.contractClass.support accepted
  | .disputed => .disputed
  | _ => .unknown

def MarketOffer.classGuard (f : MarketOffer) (accepted : ContractClass → Bool) (src label : String) : Guard :=
  match f.qualification with
  | none => .fact label (f.classSupport accepted) [src]
  | some proof =>
    let c := proof.facts.context
    let classified := proof.facts.offered proof.family
    .all [.check "Begriffliche Prüfung umfasst dieses Vertragsangebot, seine Hauptleistung, Anbieter und Bewertungszeit"
        (c.contract.id == f.id && proof.facts.obligation == f.object && c.contract.business == f.supplier &&
          c.asOf == f.asOf && ContractClass.fromFamily proof.family == f.contractClass),
      classified,
      if classified.established then .check label (accepted (ContractClass.fromFamily proof.family)) else .top]

def MarketOffer.scope (f : MarketOffer) (src : String) : Guard := .all [
  .check "Angebot, Leistungsgegenstand und genau der anbietende Unternehmer sind bezeichnet"
    (!f.id.isEmpty && !f.object.isEmpty && !f.supplier.isEmpty),
  .fact "Gepinnter Wortlaut ist für dieses Angebot zeitlich und sachlich einschlägig" f.pinnedLegalRegimeApplies [src],
  f.classGuard (fun k => k.annex.isSome) src "Angebot betrifft einen Vertrag nach §§ 481 bis 481b",
  .fact "Angebot gehört zum geschäftlichen Tätigkeitsbereich dieser Person" f.occursInSupplierBusiness [src]]

structure OfferRef where
  id : String
  object : String
  supplier : String
  deriving BEq, Repr

def OfferRef.from (f : MarketOffer) : OfferRef := ⟨f.id, f.object, f.supplier⟩

def OfferRef.scope (r : OfferRef) (f : MarketOffer) : Guard :=
  .check "Beleg betrifft dasselbe beworbene Vertragsangebot, seinen Leistungsgegenstand und den Unternehmer"
    (r == OfferRef.from f)

structure Negotiation where
  offer : MarketOffer
  parties : Contract
  specificallySeeksThisCoveredContract : Evidence := .unknown
  deriving Repr

def Negotiation.subject (f : Negotiation) : String := f.offer.subject ++ s!", Verbraucher {f.parties.customer}"

def Negotiation.scope (f : Negotiation) (src : String) : Guard :=
  let roles : ConsumerContractScope.Facts := { asOf := f.offer.asOf, contract := f.parties }
  .all [f.offer.scope src, roles.base, roles.roles,
    .check "Anbahnung und Angebot stimmen über Geschäft und Unternehmer überein"
      (f.parties.id == f.offer.id && f.parties.business == f.offer.supplier),
    (match f.offer.qualification with
    | none => .top
    | some proof => .check "Die verwendete Klassifikation gehört zu diesem Verbraucher und diesem Geschäftsbezugspunkt"
        (proof.facts.context.contract.customer == f.parties.customer &&
          proof.facts.context.contract.atTime == f.parties.atTime)),
    .fact "Geprüfte Anbahnung bezieht sich auf das bezeichnete Angebot gegenüber genau diesem Verbraucher"
      f.specificallySeeksThisCoveredContract [src]]

structure NegotiationRef where
  offer : OfferRef
  consumer : String
  deriving BEq, Repr

def NegotiationRef.from (f : Negotiation) : NegotiationRef :=
  ⟨OfferRef.from f.offer, f.parties.customer⟩

def NegotiationRef.scope (r : NegotiationRef) (f : Negotiation) : Guard :=
  .all [r.offer.scope f.offer, .check "Beleg bezieht sich auf genau diesen Verbraucher" (r.consumer == f.parties.customer)]

private def branch (id src subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"holiday-information-" ++ id, [src], subject, outcome, guard, if guard.established then t else none⟩

inductive RelativeOrder where
  | before | notBefore | unknown | disputed
  deriving Repr

def RelativeOrder.strictlyBefore (a b : Tick) (atIdenticalStamp : RelativeOrder) (src label : String) : Guard :=
  if a != b then .check label (a < b)
  else .fact (label ++ " trotz gleicher Zeitmarke") (match atIdenticalStamp with
    | .before => .yes | .notBefore => .no | .unknown => .unknown | .disputed => .disputed) [src]

structure ConsumerDeclaration where
  negotiation : NegotiationRef
  occurred : Occurrence
  isThisConsumersDeclarationTowardConclusion : Evidence := .unknown
  deriving Repr

def ConsumerDeclaration.scope (d : ConsumerDeclaration) (f : Negotiation) : Guard := .all [
  d.negotiation.scope f, d.occurred.observed f.offer.asOf "Abgabe der Verbrauchererklärung" [priorInformationSource],
  .fact "Konkrete Erklärung des Verbrauchers ist auf den Abschluss des bezeichneten Vertrags gerichtet"
    d.isThisConsumersDeclarationTowardConclusion [priorInformationSource]]

structure Conclusion where
  negotiation : NegotiationRef
  occurred : Occurrence
  isConclusionOfTheIdentifiedContract : Evidence := .unknown
  deriving Repr

def Conclusion.scope (c : Conclusion) (f : Negotiation) : Guard := .all [
  c.negotiation.scope f, c.occurred.observed f.offer.asOf "Abschluss des bezeichneten Vertrags" [withdrawalNoticeSource],
  .fact "Vertragsabschluss ist für diesen Vertrag und diese Beteiligten rechtlich bestimmt"
    c.isConclusionOfTheIdentifiedContract [withdrawalNoticeSource],
  match f.parties.concluded with
  | .yes =>
    if c.occurred.atTime == f.parties.atTime then .top
    else
      .fact "Zum Abschluss genau dieses Vertrags gibt es zwei verschiedene Zeitmarken"
        (if c.isConclusionOfTheIdentifiedContract == .yes && c.occurred.established == .yes then .disputed else .unknown)
        [withdrawalNoticeSource]
  | .no =>
    if c.isConclusionOfTheIdentifiedContract == .yes && c.occurred.established == .yes then
      .fact "Zur Frage des Abschlusses genau dieses Vertrags gibt es widersprechende Belege" .disputed [withdrawalNoticeSource]
    else .top
  | .disputed => .fact "Der Abschluss genau dieses Vertrags bleibt streitig" .disputed [withdrawalNoticeSource]
  | .unknown => .top]

structure Transmission where
  negotiation : NegotiationRef
  document : String
  issuer : String
  recipient : String
  available : Occurrence
  attributedToSupplier : Evidence := .unknown
  actuallyProvidedToConsumer : Evidence := .unknown
  form : Form.DeclarationFacts := {}
  deriving Repr

def Transmission.scope (t : Transmission) (f : Negotiation) (src : String) : Guard := .all [
  t.negotiation.scope f,
  .check "Genau bezeichnetes Dokument ist für diesen Verbraucher bestimmt und sein Aussteller identifiziert"
    (t.recipient == f.parties.customer && !t.document.isEmpty && !t.issuer.isEmpty),
  t.available.observed f.offer.asOf "Rechtlich zugeordnete Bereitstellung des Dokuments" [src],
  .fact "Erklärung stammt von diesem Unternehmer oder ist ihm im bezeichneten Geschäft rechtlich zurechenbar"
    t.attributedToSupplier [src],
  .fact "Verbraucher konnte auf dieses konkrete Dokument tatsächlich zugreifen" t.actuallyProvidedToConsumer [src]]

def Transmission.textForm (t : Transmission) : Guard := Form.textForm { declarations := .single t.form }

inductive DetailedInformation where
  | inForm (partThreePresent : Evidence)
  | otherwiseProvided (partThreeDocument : String) (partThreePresent : Evidence) (locationIndicatedInStandardForm : Evidence)
  | unknown | disputed
  deriving Repr

def DetailedInformation.scope (d : DetailedInformation) : Guard :=
  let src := priorInformationSource
  match d with
  | .inForm contained => .fact "Angaben aus Teil 3 des zutreffenden Anhangs stehen vollständig im Formblatt"
      contained [src]
  | .otherwiseProvided detailDocument contained indicated => .all [
    .check "Das im Formblatt verknüpfte gesonderte Dokument ist bestimmt" !detailDocument.isEmpty,
    .fact "Angaben aus Teil 3 des zutreffenden Anhangs sind separat vollständig zur Verfügung gestellt" contained [src],
    .fact "Das Formblatt gibt an, wo diese gesonderten Angaben zu finden sind" indicated [src]]
  | .unknown => .fact "Vollständige nach dem einschlägigen Anhang vorgesehene Angaben aus Teil 3" .unknown [src]
  | .disputed => .fact "Vollständigkeit der Angaben aus Teil 3 und deren Ort sind streitig" .disputed [src]

structure AnnexPacket where
  offer : OfferRef
  annex : Annex
  document : String
  completePartsOneAndTwoInMatchingForm : Evidence := .unknown
  readilyAccessible : Evidence := .unknown
  details : DetailedInformation := .unknown
  deriving Repr

def AnnexPacket.scope (p : AnnexPacket) (offer : MarketOffer) : Guard := .all [
  p.offer.scope offer, .check "Formblatt ist eindeutig bezeichnet" !p.document.isEmpty,
  offer.classGuard (fun kind => kind.annex == some p.annex) priorInformationSource
    "Formblatt verwendet den nach Vertragsart zugewiesenen Anhang",
  .fact "Teile 1 und 2 des konkreten Anhangs stehen vollständig im passenden vorgegebenen Formblatt"
    p.completePartsOneAndTwoInMatchingForm [priorInformationSource],
  .fact "Vollständige Angaben sind dem Verbraucher in leicht zugänglicher Form bereitgestellt"
    p.readilyAccessible [priorInformationSource],
  p.details.scope]

structure PriorInformation where
  transmission : Transmission
  packet : AnnexPacket
  separatelyTransmittedDetails : Option Transmission := none
  timelyForInformedDecision : Evidence := .unknown
  clearAndUnderstandable : Evidence := .unknown
  orderAtSharedStamp : RelativeOrder := .unknown
  separateDetailsOrderAtSharedStamp : RelativeOrder := .unknown
  deriving Repr

def PriorInformation.detailScope (i : PriorInformation) (f : Negotiation) (src : String) : Guard :=
  match i.packet.details with
  | .otherwiseProvided detailDocument _ _ =>
    match i.separatelyTransmittedDetails with
    | some details => .all [
      .check "Separater Zugang betrifft genau das bezeichnete zusätzliche Informationsdokument"
        (details.document == detailDocument && details.document != i.transmission.document),
      details.scope f src]
    | none => .fact "Zugeordnete Bereitstellung der gesonderten Angaben aus Teil 3" .unknown [src]
  | _ => .top

def PriorInformation.detailDelivery (i : PriorInformation) (f : Negotiation) (d : ConsumerDeclaration) : Guard :=
  let src := priorInformationSource
  .all [i.detailScope f src, match i.packet.details, i.separatelyTransmittedDetails with
    | .otherwiseProvided _ _ _, some details => .all [details.textForm,
        RelativeOrder.strictlyBefore details.available.atTime d.occurred.atTime i.separateDetailsOrderAtSharedStamp src
          "Auch gesonderte Angaben aus Teil 3 sind vor der Abgabe der Verbrauchererklärung verfügbar"]
    | _, _ => .top]

def PriorInformation.lastProvisionStamp (i : PriorInformation) : Tick :=
  match i.packet.details, i.separatelyTransmittedDetails with
  | .otherwiseProvided _ _ _, some details => max i.transmission.available.atTime details.available.atTime
  | _, _ => i.transmission.available.atTime

def priorInformationDutyRule (f : Negotiation) : Branch String :=
  branch "duty-to-advise-consumer-before-declaration" priorInformationSource f.subject
    "Der Unternehmer muss die einschlägigen Informationen rechtzeitig vor Abgabe der auf den Vertragsschluss gerichteten Verbrauchererklärung in Textform zur Verfügung stellen."
    (f.scope priorInformationSource)

def annexForOfferRule (f : MarketOffer) : Branch String :=
  let label := f.contractClass.annex.map Annex.label |>.getD "der für die Vertragsart einschlägige Anhang"
  branch "information-annex-assigned-by-contract-type" priorInformationSource f.subject
    s!"Für diese Vertragsart weist Art. 242 § 1 EGBGB die Angaben nach {label} der Richtlinie 2008/122/EG zu."
    (f.scope priorInformationSource)

def priorInformationGivenRule (f : Negotiation) (d : ConsumerDeclaration) (i : PriorInformation) : Branch String :=
  let src := priorInformationSource
  branch "timely-pre-declaration-information-proved" src f.subject
    "Die genau zugeordneten vorvertraglichen Informationen sind dem Verbraucher rechtzeitig vor Abgabe seiner Erklärung in Textform zur Verfügung gestellt worden."
    (.all [f.scope src, d.scope f, i.transmission.scope f src, i.transmission.textForm, i.packet.scope f.offer, i.detailDelivery f d,
      .check "Bereitgestellte Erklärung und geprüftes Paket betreffen dasselbe Formblatt"
        (i.transmission.document == i.packet.document),
      RelativeOrder.strictlyBefore i.transmission.available.atTime d.occurred.atTime i.orderAtSharedStamp src
        "Information ist vor Abgabe der auf Abschluss gerichteten Verbrauchererklärung verfügbar",
      .fact "Für diesen Verbraucher ist die rechtlich erforderliche Zeit zur Information vor Abgabe gewährleistet"
        i.timelyForInformedDecision [src]]) (some i.lastProvisionStamp)

def clearInformationRule (f : Negotiation) (i : PriorInformation) : Branch String :=
  let src := clearInformationSource
  branch "this-information-is-clear-and-understandable" src f.subject
    "Diese vorvertraglichen Informationen sind nach dem gesondert festgestellten Maßstab klar und verständlich."
    (.all [f.scope src, i.transmission.scope f src, i.packet.offer.scope f.offer, i.detailScope f src,
      .check "Die Verständlichkeitsprüfung bezieht sich auf die überlassene Informationsfassung"
        (i.transmission.document == i.packet.document),
      .fact "Klarheit und Verständlichkeit sind für diese konkreten vorvertraglichen Angaben bestimmt"
        i.clearAndUnderstandable [src]])

def clearInformationDutyRule (f : Negotiation) : Branch String :=
  branch "duty-to-provide-clear-and-understandable-information" clearInformationSource f.subject
    "Die vorvertraglichen Informationen müssen klar und verständlich sein." (f.scope clearInformationSource)

structure Advertisement where
  offer : OfferRef
  id : String
  published : Occurrence
  legallyAdvertisingThisOffer : Evidence := .unknown
  mentionsInformationIsObtainable : Evidence := .unknown
  indicatesWhereToObtainInformation : Evidence := .unknown
  deriving Repr

def Advertisement.scope (a : Advertisement) (f : MarketOffer) (src : String) : Guard := .all [
  f.scope src, a.offer.scope f, .check "Werbung ist konkret bezeichnet" !a.id.isEmpty,
  a.published.observed f.asOf "Konkrete Veröffentlichung oder Verbreitung der Werbung" [src],
  .fact "Geprüfte Äußerung ist Werbung für gerade dieses Vertragsangebot" a.legallyAdvertisingThisOffer [src]]

def advertisingNoticeDutyRule (f : MarketOffer) (a : Advertisement) : Branch String :=
  branch "advertisement-must-indicate-availability-and-place" advertisingSource (f.subject ++ ", " ++ a.id)
    "Jede Werbung für die bezeichnete Vertragsart muss auf die Erhältlichkeit der vorvertraglichen Informationen und die Anforderungsstelle hinweisen."
    (a.scope f advertisingSource)

def advertisingNoticeComplianceRule (f : MarketOffer) (a : Advertisement) : Branch String :=
  let src := advertisingSource
  branch "specified-advertisement-indicates-availability-and-place" src (f.subject ++ ", " ++ a.id)
    "In dieser Werbung sind Erhältlichkeit der vorvertraglichen Informationen und Stelle zur Anforderung angegeben."
    (.all [a.scope f src, .fact "Werbung sagt, dass vorvertragliche Informationen erhältlich sind"
      a.mentionsInformationIsObtainable [src],
      .fact "Werbung gibt an, wo genau die vorvertraglichen Informationen angefordert werden können"
        a.indicatesWhereToObtainInformation [src]]) (some a.published.atTime)

structure SalesGathering where
  offer : OfferRef
  id : String
  invitation : Occurrence
  organizer : String
  advertisingOrSalesEvent : Evidence := .unknown
  invitationLegallyFromSupplier : Evidence := .unknown
  commercialCharacterClearlyStated : Evidence := .unknown
  deriving Repr

def SalesGathering.scope (g : SalesGathering) (f : MarketOffer) (src : String) : Guard := .all [
  f.scope src, g.offer.scope f,
  .check "Veranstaltung und Einladender sind bestimmt" (!g.id.isEmpty && !g.organizer.isEmpty),
  .fact "Es handelt sich für dieses Angebot um eine konkrete Werbe- oder Verkaufsveranstaltung"
    g.advertisingOrSalesEvent [src]]

def SalesGathering.invitationGuard (g : SalesGathering) (f : MarketOffer) : Guard := .all [
  g.scope f invitationSource, g.invitation.observed f.asOf "Einladung zur bezeichneten Veranstaltung" [invitationSource],
  .fact "Die konkrete Einladung stammt vom Unternehmer oder ist ihm rechtlich zurechenbar"
    g.invitationLegallyFromSupplier [invitationSource]]

def commercialCharacterDutyRule (f : MarketOffer) (g : SalesGathering) : Branch String :=
  branch "invitation-must-identify-commercial-character" invitationSource (f.subject ++ ", " ++ g.id)
    "Bei dieser Einladung muss der Unternehmer deutlich auf den gewerblichen Charakter der Veranstaltung hinweisen."
    (g.invitationGuard f)

def commercialCharacterComplianceRule (f : MarketOffer) (g : SalesGathering) : Branch String :=
  branch "invitation-clearly-identifies-commercial-character" invitationSource (f.subject ++ ", " ++ g.id)
    "Die auf diese Veranstaltung bezogene Einladung bezeichnet den gewerblichen Charakter deutlich."
    (.all [g.invitationGuard f, .fact "Gewerblicher Charakter der Veranstaltung ist in der konkreten Einladung deutlich bezeichnet"
      g.commercialCharacterClearlyStated [invitationSource]]) (some g.invitation.atTime)

structure GatheringInformation where
  eventId : String
  consumer : String
  packet : AnnexPacket
  started : Occurrence
  ended : Occurrence
  availabilityThroughout : Evidence := .unknown
  deriving Repr

def eventInformationDutyRule (f : Negotiation) (g : SalesGathering) : Branch String :=
  let src := availabilitySource
  branch "consumer-must-have-information-access-throughout-event" src (f.subject ++ ", " ++ g.id)
    "Dem konkret erfassten Verbraucher sind die vorvertraglichen Informationen auf dieser Veranstaltung jederzeit zugänglich zu machen."
    (.all [f.scope src, g.scope f.offer src])

def eventInformationComplianceRule (f : Negotiation) (g : SalesGathering) (p : GatheringInformation) : Branch String :=
  let src := availabilitySource
  branch "consumer-had-access-throughout-event" src (f.subject ++ ", " ++ g.id)
    "Der Verbraucher hatte während der gesamten konkreten Veranstaltung Zugang zu den vorvertraglichen Informationen."
    (.all [f.scope src, g.scope f.offer src, p.packet.scope f.offer,
      .check "Zugangsprüfung betrifft genau diesen Verbraucher und diese Veranstaltung"
        (p.eventId == g.id && p.consumer == f.parties.customer && p.started.atTime ≤ p.ended.atTime),
      p.started.observed f.offer.asOf "Beginn der Veranstaltung" [src],
      p.ended.observed f.offer.asOf "Ende der Veranstaltung" [src],
      .fact "Informationen waren während der ganzen Veranstaltung für diesen Verbraucher zugänglich"
        p.availabilityThroughout [src]])

inductive InvestmentAct where
  | advertising | sale
  deriving Repr

def InvestmentAct.source : InvestmentAct → String
  | .advertising => investmentAdvertisingSource | .sale => investmentSaleSource

def InvestmentAct.description : InvestmentAct → String
  | .advertising => "Bewerbung" | .sale => "Verkauf"

structure InvestmentPosition where
  offer : OfferRef
  occurrence : Occurrence
  actor : String
  kind : InvestmentAct
  actionLegallyOfThisActorForThisOffer : Evidence := .unknown
  characterisedAsInvestment : Evidence := .unknown
  deriving Repr

def MarketOffer.investmentScope (f : MarketOffer) (src : String) : Guard := .all [f.scope src,
  f.classGuard (fun kind => kind == .timeshare || kind == .longTermHoliday) src
    "Gegenstand ist ein Teilzeit-Wohnrecht oder ein Recht aus einem Vertrag über ein langfristiges Urlaubsprodukt"]

def investmentMarketingProhibitionRule (f : MarketOffer) (kind : InvestmentAct) : Branch String :=
  branch "prohibition-of-representing-covered-right-as-investment" kind.source f.subject
    s!"Für dieses Recht besteht ein Verbot der {kind.description} als Geldanlage." (f.investmentScope kind.source)

def prohibitedInvestmentActRule (f : MarketOffer) (p : InvestmentPosition) : Branch String :=
  let src := p.kind.source
  branch "proved-prohibited-investment-act" src (f.subject ++ ", " ++ p.actor)
    s!"Die konkret festgestellte {p.kind.description} dieses Rechts als Geldanlage ist verboten."
    (.all [f.investmentScope src, p.offer.scope f, .check "Handelnde Person ist bestimmt" !p.actor.isEmpty,
      p.occurrence.observed f.asOf "Konkret zugeordnete Veröffentlichung oder Verkauf" [src],
      .fact "Dieser Person ist die Werbung oder der rechtliche Verkauf gerade dieses Vertragsrechts zugeordnet"
        p.actionLegallyOfThisActorForThisOffer [src],
      .fact "Die bezeichnete Handlung behandelt dieses Recht in rechtlicher Hinsicht als Geldanlage"
        p.characterisedAsInvestment [src]]) (some p.occurrence.atTime)

structure WithdrawalNotice where
  transmission : Transmission
  informsAboutRight : Evidence := .unknown
  informsAboutLegallyApplicableDeadline : Evidence := .unknown
  informsAboutSection486AdvancePaymentBan : Evidence := .unknown
  orderAtSharedStamp : RelativeOrder := .unknown
  deriving Repr

def withdrawalNoticeDutyRule (f : Negotiation) : Branch String :=
  branch "duty-to-inform-about-withdrawal-and-payments" withdrawalNoticeSource f.subject
    "Vor Vertragsschluss muss der Unternehmer den Verbraucher in Textform über Widerrufsrecht, Widerrufsfrist und Anzahlungsverbot nach § 486 unterrichten."
    (f.scope withdrawalNoticeSource)

def withdrawalNoticeComplianceRule (f : Negotiation) (c : Conclusion) (w : WithdrawalNotice) : Branch String :=
  let src := withdrawalNoticeSource
  branch "withdrawal-and-advance-payment-ban-notified-before-conclusion" src f.subject
    "Der Verbraucher ist vor Abschluss des konkreten Vertrags in Textform über Widerrufsrecht, Widerrufsfrist und einschlägiges Anzahlungsverbot informiert."
    (.all [f.scope src, c.scope f, w.transmission.scope f src, w.transmission.textForm,
      RelativeOrder.strictlyBefore w.transmission.available.atTime c.occurred.atTime w.orderAtSharedStamp src
        "Widerrufsbelehrung war vor Vertragsschluss verfügbar",
      .fact "Belehrung weist auf das zugeordnete Widerrufsrecht hin" w.informsAboutRight [src],
      .fact "Belehrung weist auf die rechtlich maßgebliche Widerrufsfrist hin" w.informsAboutLegallyApplicableDeadline [src],
      .fact "Belehrung weist auf das konkret einschlägige Anzahlungsverbot nach § 486 hin"
        w.informsAboutSection486AdvancePaymentBan [src]]) (some w.transmission.available.atTime)

structure ReceivedTerms where
  transmission : Transmission
  containsContractualWithdrawalTerms : Evidence := .unknown
  deriving Repr

def ReceivedTerms.scope (r : ReceivedTerms) (f : Negotiation) : Guard :=
  let src := writtenConfirmationSource
  .all [r.transmission.scope f src,
    .fact "Das konkret erhaltene Dokument enthält die Vertragsbestimmungen über Widerrufsrecht, Widerrufsfrist und Anzahlungsverbot"
      r.containsContractualWithdrawalTerms [src]]

structure WrittenAcknowledgment where
  negotiation : NegotiationRef
  documentConfirmed : String
  issuer : String
  recipient : String
  occurred : Occurrence
  orderAtSharedStamp : RelativeOrder := .unknown
  actuallyConfirmsThisReceipt : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

def acknowledgmentDutyRule (f : Negotiation) (r : ReceivedTerms) : Branch String :=
  branch "consumer-must-acknowledge-received-terms-in-writing" writtenConfirmationSource f.subject
    "Der Verbraucher muss den Erhalt der konkret bezeichneten entsprechenden Vertragsbestimmungen schriftlich bestätigen."
    (.all [f.scope writtenConfirmationSource, r.scope f])

def acknowledgmentComplianceRule (f : Negotiation) (r : ReceivedTerms) (w : WrittenAcknowledgment) : Branch String :=
  let src := writtenConfirmationSource
  branch "consumer-has-written-acknowledgment-of-these-terms" src f.subject
    "Der Verbraucher hat den Erhalt genau dieser entsprechenden Vertragsbestimmungen nachweislich schriftlich bestätigt."
    (.all [f.scope src, r.scope f, w.negotiation.scope f,
      .check "Bestätigung stammt von diesem Verbraucher, richtet sich an diesen Unternehmer und betrifft dasselbe Dokument"
        (w.issuer == f.parties.customer && w.recipient == f.offer.supplier && w.documentConfirmed == r.transmission.document),
      w.occurred.observed f.offer.asOf "Erklärung der Bestätigung über den Erhalt dieser Vertragsbestimmungen" [src],
      RelativeOrder.strictlyBefore r.transmission.available.atTime w.occurred.atTime w.orderAtSharedStamp src
        "Die Bestätigung folgt auf den Erhalt der Vertragsbestimmungen",
      .fact "Die konkret bezeichnete schriftliche Erklärung bestätigt diesen Erhalt" w.actuallyConfirmsThisReceipt [src],
      .check "Geprüfte Formerfüllung bezieht sich auf die einseitige Bestätigung des Verbrauchers"
        !w.form.declarations.isContract,
      Form.writtenForm w.form])
    (some w.occurred.atTime)

structure JoinedWithdrawalForm where
  negotiation : NegotiationRef
  id : String
  joinedToThisContract : Evidence := .unknown
  usesAnnexVForm : Evidence := .unknown
  inProperLanguageAccordingTo483 : Evidence := .unknown
  clearlyStatesSpecificWithdrawalInformation : Evidence := .unknown
  deriving Repr

def withdrawalDetailsDutyRule (f : Negotiation) : Branch String :=
  branch "withdrawal-information-details-governed-by-egbgb" withdrawalFormSource f.subject
    "Bei diesem Vertrag sind die Einzelheiten für das beizufügende Widerrufsformblatt nach Art. 242 § 2 EGBGB maßgeblich."
    (f.scope withdrawalFormSource)

def joinedWithdrawalFormRule (f : Negotiation) (c : Conclusion) (p : JoinedWithdrawalForm) : Branch String :=
  let src := withdrawalFormSource
  branch "this-contract-has-corresponding-annex-v-form" src f.subject
    "Dem konkret bezeichneten Vertrag ist ein Formblatt nach Anhang V in der nach § 483 zulässigen Sprache mit deutlichen und verständlichen Widerrufsinformationen beigefügt."
    (.all [f.scope src, c.scope f, p.negotiation.scope f, .check "Konkretes Formular ist bezeichnet" !p.id.isEmpty,
      .fact "Das Formblatt ist genau diesem Vertrag beigefügt" p.joinedToThisContract [src],
      .fact "Gewähltes Formblatt entspricht dem Muster des Anhangs V der Richtlinie 2008/122/EG" p.usesAnnexVForm [src],
      .fact "Das Formblatt ist in der für diesen Verbraucher rechtlich zutreffenden Sprache nach § 483 Abs. 1 abgefasst"
        p.inProperLanguageAccordingTo483 [src],
      .fact "Die für den konkreten Vertrag einschlägigen Widerrufsinformationen sind deutlich und verständlich eingefügt"
        p.clearlyStatesSpecificWithdrawalInformation [src]])

private def offer : MarketOffer := ⟨"Geschäft W", "Übernachtungsrecht P", "Unternehmer M", .timeshare, 40, .yes, .yes, .yes, none⟩
private def prospect : Negotiation := ⟨offer, ⟨offer.id, "Verbraucherin N", offer.supplier, 25, .unknown, .unknown,
  .given .yes, .given .yes, .yes⟩, .yes⟩
private def classifiedContract : Negotiation := { prospect with parties := { prospect.parties with concluded := .yes } }
private def offerRef := OfferRef.from offer
private def reference := NegotiationRef.from prospect
private def consumerAct : ConsumerDeclaration := ⟨reference, ⟨"Verbraucherin gibt Angebot ab", 20, .yes⟩, .yes⟩
private def formed : Conclusion := ⟨reference, ⟨"Wirksame Annahme durch Unternehmer", 25, .yes⟩, .yes⟩

private def textEvidence : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes
}

private def sent : Transmission := ⟨reference, "Formblatt I", offer.supplier, prospect.parties.customer,
  ⟨"Formblatt ist der Verbraucherin verfügbar", 10, .yes⟩, .yes, .yes, textEvidence⟩
private def annex : AnnexPacket := ⟨offerRef, .timeshareI, sent.document, .yes, .yes, .inForm .yes⟩
private def prior : PriorInformation := ⟨sent, annex, none, .yes, .yes, .unknown, .unknown⟩
private def later := { prior with transmission := { sent with available := ⟨"Formblatt erst nach Antrag", 22, .yes⟩ } }
private def equallyStamped := { prior with transmission := { sent with available := ⟨"Formblatt bei gleicher Zeitmarke", 20, .yes⟩ } }
private def separately : PriorInformation := { prior with
  packet := { annex with details := .otherwiseProvided "Gesonderter Teil 3" .yes .yes }
  separatelyTransmittedDetails := some { sent with
    document := "Gesonderter Teil 3"
    available := ⟨"Zugeordneter Teil 3 ist der Verbraucherin verfügbar", 14, .yes⟩ } }
private def separatelyTooLate : PriorInformation := { separately with
  separatelyTransmittedDetails := separately.separatelyTransmittedDetails.map (fun d => { d with
    available := ⟨"Teil 3 erst nach Abgabe verfügbar", 22, .yes⟩ }) }
private def wrongDetailedDocument : PriorInformation := { separately with
  separatelyTransmittedDetails := separately.separatelyTransmittedDetails.map
    (fun d => { d with document := "Früher separater Werbeflyer" }) }
private def noRead := { prior with transmission := { sent with form := { textEvidence with readable := .no } } }

private def publication : Advertisement := ⟨offerRef, "Anzeige A", ⟨"Anzeige wurde verbreitet", 5, .yes⟩, .yes, .yes, .yes⟩
private def meeting : SalesGathering := ⟨offerRef, "Verkaufsveranstaltung B", ⟨"Einladung ausgesandt", 6, .yes⟩, offer.supplier, .yes, .yes, .yes⟩
private def onSite : GatheringInformation := ⟨meeting.id, prospect.parties.customer, annex,
  ⟨"Veranstaltung beginnt", 12, .yes⟩, ⟨"Veranstaltung endet", 16, .yes⟩, .yes⟩
private def invest : InvestmentPosition := ⟨offerRef, ⟨"Konkrete Werbung als Geldanlage", 7, .yes⟩, offer.supplier, .advertising, .yes, .yes⟩
private def investSale : InvestmentPosition := { invest with kind := .sale, occurrence := ⟨"Recht als Geldanlage verkauft", 25, .yes⟩ }

private def warning : WithdrawalNotice := ⟨{ sent with
  document := "Widerrufsbelehrung A"
  available := ⟨"Widerrufsbelehrung nach Verbrauchererklärung, vor Annahme verfügbar", 22, .yes⟩ },
  .yes, .yes, .yes, .unknown⟩
private def conflictingClosure := { formed with occurred := ⟨"Abweichende positive Abschlusszeit derselben Akte", 27, .yes⟩ }
private def contractualTerms : ReceivedTerms :=
  ⟨{ sent with document := "Vertragsbestimmungen V", available := ⟨"Zugeordnete Vertragsbestimmungen erhalten", 25, .yes⟩ }, .yes⟩
private def signedReceipt : WrittenAcknowledgment := {
  negotiation := reference, documentConfirmed := contractualTerms.transmission.document, issuer := prospect.parties.customer,
  recipient := offer.supplier, occurred := ⟨"Schriftliche Erhaltsbestätigung", 26, .yes⟩,
  actuallyConfirmsThisReceipt := .yes,
  form := { declarations := .single { actualDocument := .yes, handwrittenNameSignature := .yes } }
}
private def unsignedReceipt : WrittenAcknowledgment := { signedReceipt with form := {
  declarations := .single { textEvidence with
    actualDocument := .no
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no },
  electronicReplacementExcluded := .no, jointNotarialRecording := .no, judicialSettlement := .no } }
private def joined : JoinedWithdrawalForm := ⟨reference, "Formblatt nach Anhang V", .yes, .yes, .yes, .yes⟩

private def derivedHoliday (duration : HolidayRightsContracts.PeriodMeasure) : Negotiation :=
  let date : AvoidanceGrounds.Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 10 2, 0⟩
  let t := date.tick?.getD 0
  let c : Contract := ⟨"Geschäft U", "Verbraucherin N", "Unternehmer M", t, .unknown, .unknown, .given .yes, .given .yes, .yes⟩
  let obj := "Längerfristiges Recht auf Unterkunftsvorteile"
  let proof : HolidayRightsContracts.Facts := {
    context := ⟨c, t + 10, some ⟨⟨"Vertragliches Leistungsangebot am zugeordneten Kalendertag", t, .yes⟩, date, .yes⟩⟩
    obligation := obj
    terms := .longTermHolidayProduct ⟨⟨c.id, c.customer, .yes⟩, .promised .yes, ⟨duration, [], .yes⟩,
      ⟨"Vorteil K", .priceDiscount, "Hotel U", .yes, .yes, .yes⟩⟩
  }
  ⟨⟨c.id, obj, c.business, .longTermHoliday, t + 10, .yes, .unknown, .yes,
    some ⟨proof, .longTermHolidayProduct⟩⟩, c, .yes⟩

private def qualifyingHoliday := derivedHoliday (.legalMonths 18 .yes)
private def shortHoliday := derivedHoliday (.legalMonths 12 .yes)
private def uncertainHoliday := derivedHoliday .unknown

private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem definitionBridgeEstablishesAnAnnexAndDutyBeforeConclusion :
    (annexForOfferRule qualifyingHoliday.offer).supported = true ∧
    (priorInformationDutyRule qualifyingHoliday).supported = true ∧
    (priorInformationDutyRule shortHoliday).guard.established false = true ∧
    isOpen (priorInformationDutyRule uncertainHoliday) = true ∧
    (priorInformationDutyRule { qualifyingHoliday with parties := { qualifyingHoliday.parties with
      customer := "Andere Person" } }).guard.established false = true ∧
    (priorInformationDutyRule { qualifyingHoliday with parties := { qualifyingHoliday.parties with
      atTime := qualifyingHoliday.parties.atTime + 1 } }).guard.established false = true ∧
    (annexForOfferRule { qualifyingHoliday.offer with object := "Andere Vertragsleistung" }).guard.established false = true := by decide

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem priorInformationUsesTheCorrectAnnexAndTimingBeforeTheConsumerStatement :
    (priorInformationDutyRule prospect).supported = true ∧
    (annexForOfferRule offer).supported = true ∧
    ContractClass.annex .longTermHoliday = some .holidayII ∧
    ContractClass.annex .intermediation = some .intermediationIII ∧
    ContractClass.annex .exchangeSystem = some .exchangeIV ∧
    (priorInformationGivenRule prospect consumerAct prior).eventAt = some 10 ∧
    (priorInformationGivenRule prospect consumerAct separately).eventAt = some 14 ∧
    (priorInformationGivenRule prospect consumerAct separatelyTooLate).guard.established false = true ∧
    isOpen (priorInformationGivenRule prospect consumerAct { separately with separatelyTransmittedDetails := none }) = true ∧
    (priorInformationGivenRule prospect consumerAct wrongDetailedDocument).guard.established false = true ∧
    (priorInformationGivenRule prospect consumerAct { separately with
      packet := { annex with details := .otherwiseProvided "Gesonderter Teil 3" .yes .no } }).guard.established false = true ∧
    (priorInformationGivenRule prospect consumerAct { prior with
      packet := { annex with annex := .exchangeIV } }).guard.established false = true ∧
    (priorInformationGivenRule prospect consumerAct later).guard.established false = true ∧
    isOpen (priorInformationGivenRule prospect consumerAct equallyStamped) = true ∧
    (priorInformationGivenRule prospect consumerAct { equallyStamped with orderAtSharedStamp := .before }).supported = true ∧
    (priorInformationGivenRule prospect consumerAct noRead).guard.established false = true ∧
    (clearInformationDutyRule prospect).supported = true ∧
    (clearInformationRule prospect { prior with clearAndUnderstandable := .no }).guard.established false = true ∧
    (priorInformationGivenRule prospect consumerAct { prior with clearAndUnderstandable := .no }).supported = true := by decide

set_option maxHeartbeats 2700000 in
theorem advertisingInvitationAndEventAccessRemainIndependent :
    (advertisingNoticeDutyRule offer publication).supported = true ∧
    (advertisingNoticeComplianceRule offer publication).supported = true ∧
    (advertisingNoticeComplianceRule offer { publication with indicatesWhereToObtainInformation := .no }).guard.established false = true ∧
    (commercialCharacterDutyRule offer meeting).supported = true ∧
    (commercialCharacterComplianceRule offer meeting).supported = true ∧
    (commercialCharacterComplianceRule offer { meeting with commercialCharacterClearlyStated := .no }).guard.established false = true ∧
    (eventInformationDutyRule prospect { meeting with commercialCharacterClearlyStated := .no }).supported = true ∧
    (eventInformationComplianceRule prospect meeting onSite).supported = true ∧
    isOpen (eventInformationComplianceRule prospect meeting { onSite with availabilityThroughout := .unknown }) = true ∧
    (eventInformationComplianceRule prospect meeting { onSite with consumer := "Unbeteiligte Person" }).guard.established false = true := by decide

set_option maxHeartbeats 2500000 in
theorem investmentProhibitionDistinguishesActAndAgreementType :
    (investmentMarketingProhibitionRule offer .advertising).supported = true ∧
    (prohibitedInvestmentActRule offer invest).eventAt = some 7 ∧
    (investmentMarketingProhibitionRule { offer with contractClass := .longTermHoliday } .sale).supported = true ∧
    (prohibitedInvestmentActRule { offer with contractClass := .longTermHoliday } investSale).eventAt = some 25 ∧
    (prohibitedInvestmentActRule offer { invest with characterisedAsInvestment := .no }).guard.established false = true ∧
    (prohibitedInvestmentActRule { offer with contractClass := .intermediation } invest).guard.established false = true ∧
    (advertisingNoticeDutyRule { offer with contractClass := .intermediation } publication).supported = true ∧
    isOpen (prohibitedInvestmentActRule { offer with contractClass := .other, classifiedForThisOffer := .unknown } invest) = true := by decide

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem withdrawalNotificationReceiptAndLanguageHaveDistinctProofs :
    (withdrawalNoticeDutyRule prospect).supported = true ∧
    (withdrawalNoticeComplianceRule classifiedContract formed warning).eventAt = some 22 ∧
    isOpen (withdrawalNoticeComplianceRule classifiedContract conflictingClosure warning) = true ∧
    ((withdrawalNoticeComplianceRule classifiedContract conflictingClosure warning).guard.gaps.any
      (fun p => p.evidence == .disputed)) = true ∧
    (withdrawalNoticeComplianceRule classifiedContract formed { warning with
      informsAboutSection486AdvancePaymentBan := .no }).guard.established false = true ∧
    isOpen (withdrawalNoticeComplianceRule classifiedContract formed { warning with
      informsAboutLegallyApplicableDeadline := .unknown }) = true ∧
    (withdrawalNoticeComplianceRule classifiedContract formed { warning with
      transmission := { warning.transmission with available := ⟨"Belehrung erst nach Abschluss", 27, .yes⟩ } }).guard.established false = true ∧
    (acknowledgmentDutyRule classifiedContract contractualTerms).supported = true ∧
    (acknowledgmentComplianceRule classifiedContract contractualTerms signedReceipt).eventAt = some 26 ∧
    (acknowledgmentComplianceRule classifiedContract contractualTerms unsignedReceipt).guard.established false = true ∧
    (acknowledgmentComplianceRule classifiedContract contractualTerms { signedReceipt with
      documentConfirmed := "Fremde Bestimmungen" }).guard.established false = true ∧
    (withdrawalDetailsDutyRule prospect).supported = true ∧
    (joinedWithdrawalFormRule classifiedContract formed joined).supported = true ∧
    (joinedWithdrawalFormRule classifiedContract formed { joined with usesAnnexVForm := .no }).guard.established false = true ∧
    isOpen (joinedWithdrawalFormRule classifiedContract formed { joined with inProperLanguageAccordingTo483 := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"UI-" ++ id, description, findings, some offer.asOf, [], issues⟩

private def definitionCases : List PackageCase := [
  ⟨"UI-481A-BEGRIFF-TRAEGT-ANHANG-ZWEI",
    "Die konkrete Unterkunftsvergünstigung ist gegen einen Gesamtpreis für 18 Monate versprochen. Die Klassifikation nach § 481a ergibt sich aus der verknüpften Vertragsakte schon bei Anbahnung.",
    [annexForOfferRule qualifyingHoliday.offer, priorInformationDutyRule qualifyingHoliday], some qualifyingHoliday.offer.asOf, [], []⟩,
  ⟨"UI-481A-KURZE-DAUER-ALS-GEGENFALL",
    "Das konkret bezeichnete Urlaubsprodukt läuft nur zwölf Monate. Sämtliche vertraglichen Verlängerungsmöglichkeiten sind geprüft.",
    [annexForOfferRule shortHoliday.offer, priorInformationDutyRule shortHoliday], some shortHoliday.offer.asOf, [], []⟩,
  ⟨"UI-481A-DAUER-OFFEN",
    "Ob die rechtlich erhebliche Dauer des vorgesehenen Geschäfts ein Jahr überschreitet, bleibt ungeklärt.",
    [annexForOfferRule uncertainHoliday.offer, priorInformationDutyRule uncertainHoliday], some uncertainHoliday.offer.asOf, [], []⟩]

private def priorCases : List PackageCase := [
  demo "VORVERTRAGLICHE-INFORMATION-RECHTZEITIG" "Passendes Formblatt und alle Angaben sind der Verbraucherin vor Abgabe ihrer Erklärung in Textform rechtzeitig verfügbar."
    [priorInformationDutyRule prospect, annexForOfferRule offer, priorInformationGivenRule prospect consumerAct prior,
      clearInformationDutyRule prospect, clearInformationRule prospect prior],
  demo "TEIL-DREI-GESONDERT" "Das zutreffende Formblatt bezeichnet den Fundort für Teil 3. Die Angaben sind der Verbraucherin gesondert in Textform vor Abgabe ihrer Erklärung verfügbar."
    [priorInformationGivenRule prospect consumerAct separately],
  demo "TEIL-DREI-ERST-NACH-ERKLAERUNG" "Das Formular liegt rechtzeitig vor. Die gesonderten Angaben aus Teil 3 sind erst nach Abgabe der Verbrauchererklärung zugänglich."
    [priorInformationGivenRule prospect consumerAct separatelyTooLate],
  demo "ORT-VON-TEIL-DREI-FEHLT" "Alle gesonderten Angaben sind angegeben. Das Formblatt weist ausdrücklich nicht darauf hin, wo sie zu finden sind."
    [priorInformationGivenRule prospect consumerAct { separately with
      packet := { annex with details := .otherwiseProvided "Gesonderter Teil 3" .yes .no } }],
  demo "FREMDER-FLYER-ZUM-GLEICHEN-ANGEBOT" "Das Formblatt verweist auf eine konkret benannte Anlage für Teil 3. Frühzeitig überlassen wurde daneben nur ein anderes Dokument zum selben Angebot. Es belegt keine Bereitstellung der bezeichneten Anlage."
    [priorInformationGivenRule prospect consumerAct wrongDetailedDocument],
  demo "FALSCHES-FORMBLATT" "Ein Formblatt gemäß Anhang IV wurde für ein Teilzeit-Wohnrecht benutzt. Art. 242 § 1 EGBGB weist diesem Vertrag Anhang I zu."
    [annexForOfferRule offer, priorInformationGivenRule prospect consumerAct { prior with packet := { annex with annex := .exchangeIV } }],
  demo "ANHAENGE-FUER-WEITERE-VERTRAGSARTEN" "Die Angebote zum langfristigen Urlaubsprodukt, zum Vermittlungsvertrag und zum Tauschsystemvertrag werden den in Art. 242 § 1 EGBGB genannten Anhängen zugeordnet."
    [annexForOfferRule { offer with id := "Langfristiges Urlaubsprodukt II", contractClass := .longTermHoliday },
      annexForOfferRule { offer with id := "Vermittlung III", contractClass := .intermediation },
      annexForOfferRule { offer with id := "Tauschsystem IV", contractClass := .exchangeSystem }],
  demo "REIHENFOLGE-BEI-GLEICHER-MARKE-OFFEN" "Die Ereignisse sind bei gleicher Zeitmarke gebucht. Ein Beleg dafür, welches Ereignis rechtlich vorher liegt, fehlt."
    [priorInformationGivenRule prospect consumerAct equallyStamped],
  demo "TEXTFORM-NICHT-LESBAR" "Bereitstellung und richtige Formblattwahl sind belegt. Die betreffende Erklärung ist ausdrücklich nicht lesbar."
    [priorInformationGivenRule prospect consumerAct noRead],
  demo "KLARHEIT-EIGENSTAENDIG" "Pflichtangaben, Zeitpunkt und Textform sind nachgewiesen. Die vorvertraglichen Informationen sind laut Fall rechtlich unverständlich."
    [priorInformationGivenRule prospect consumerAct { prior with clearAndUnderstandable := .no },
      clearInformationDutyRule prospect, clearInformationRule prospect { prior with clearAndUnderstandable := .no }]]

private def marketingCases : List PackageCase := [
  demo "WERBUNG-NENNT-VERFUEGBARKEIT-UND-ANFORDERUNGSSTELLE" "Die veröffentlichte Werbung gibt an, dass vorvertragliche Informationen erhältlich sind, und wo sie angefordert werden können."
    [advertisingNoticeDutyRule offer publication, advertisingNoticeComplianceRule offer publication],
  demo "WERBUNG-OHNE-ANFORDERUNGSSTELLE" "Die Anzeige bezeichnet die Verfügbarkeit, nennt aber ausdrücklich keine Anforderungsstelle."
    [advertisingNoticeComplianceRule offer { publication with indicatesWhereToObtainInformation := .no }],
  demo "EINLADUNG-MIT-GEWERBLICHEM-HINWEIS" "Der Unternehmer lädt zu seiner konkreten Verkaufsveranstaltung ein. Die Einladung nennt ihren gewerblichen Charakter deutlich."
    [commercialCharacterDutyRule offer meeting, commercialCharacterComplianceRule offer meeting],
  demo "EINLADUNG-OHNE-HINWEIS-ABER-ZUGANG" "In der Einladung fehlt der Hinweis auf den gewerblichen Charakter. Auf der tatsächlich durchgeführten Veranstaltung hat die Verbraucherin jederzeit Zugang zu den vollständigen Angaben."
    [commercialCharacterDutyRule offer meeting,
      commercialCharacterComplianceRule offer { meeting with commercialCharacterClearlyStated := .no },
      eventInformationDutyRule prospect meeting, eventInformationComplianceRule prospect meeting onSite],
  demo "ZUGANG-WAEHREND-DER-VERANSTALTUNG-OFFEN" "Die Veranstaltung hat stattgefunden. Der zeitweise Zugang ist von einem noch unbelegten Zugang über ihre gesamte Dauer zu unterscheiden."
    [eventInformationDutyRule prospect meeting, eventInformationComplianceRule prospect meeting { onSite with availabilityThroughout := .unknown }],
  demo "WOHNRECHT-ALS-GELDANLAGE-BEWORBEN" "Der konkret bezeichnete Anbieter bewirbt das Teilzeit-Wohnrecht als Geldanlage. Diese rechtliche Einordnung der Werbung ist ausdrücklich festgestellt."
    [investmentMarketingProhibitionRule offer .advertising, prohibitedInvestmentActRule offer invest],
  demo "LANGFRISTIGES-URLAUBSRECHT-ALS-GELDANLAGE-VERKAUFT" "Der bezeichnete Unternehmer verkauft ein Recht aus einem langfristigen Urlaubsprodukt als Geldanlage."
    [investmentMarketingProhibitionRule { offer with contractClass := .longTermHoliday } .sale,
      prohibitedInvestmentActRule { offer with contractClass := .longTermHoliday } investSale],
  demo "VERMITTLUNGSANGEBOT-EIGENSTAENDIG" "Die rechtlich benannte Werbung betrifft den Vermittlungsvertrag selbst. Die allgemeine Werbehinweispflicht wird für dieses Angebot getrennt vom Verbot für die dort genannten Rechte beurteilt."
    [advertisingNoticeDutyRule { offer with contractClass := .intermediation } publication,
      prohibitedInvestmentActRule { offer with contractClass := .intermediation } invest],
  demo "GELDANLAGEEINORDNUNG-OFFEN" "Ob die Bewerbung des konkret bezeichneten Wohnrechts rechtlich die Darstellung als Geldanlage erreicht, ist ungeklärt."
    [investmentMarketingProhibitionRule offer .advertising, prohibitedInvestmentActRule offer { invest with characterisedAsInvestment := .unknown }]]

private def withdrawalCases : List PackageCase := [
  demo "BELEHRUNG-VOR-ABSCHLUSS-DOPPELTE-ZEITSCHWELLE" "Die Verbraucherin erklärt ihr Angebot bei t20. Beide Informationen waren bei t22 verfügbar. Der Unternehmer schließt den Vertrag durch Annahme bei t25."
    [priorInformationGivenRule classifiedContract consumerAct later, withdrawalNoticeDutyRule classifiedContract,
      withdrawalNoticeComplianceRule classifiedContract formed warning],
  demo "ANZAHLUNGSVERBOT-FEHLT" "Die Belehrung nennt das Widerrufsrecht und seine Frist. Auf das einschlägige Verbot nach § 486 wurde im konkreten Dokument ausdrücklich nicht hingewiesen."
    [withdrawalNoticeComplianceRule classifiedContract formed { warning with informsAboutSection486AdvancePaymentBan := .no }],
  demo "WIDERRUFSFRIST-RECHTLICH-OFFEN" "Die Form und tatsächliche Bereitstellung sind belegt. Ob die bezeichnete Frist dem konkreten Fall rechtlich entspricht, bleibt offen."
    [withdrawalNoticeComplianceRule classifiedContract formed { warning with informsAboutLegallyApplicableDeadline := .unknown }],
  demo "ZWEI-BELEGTE-ABSCHLUSSZEITEN-STREITIG" "Dieselbe Vertragsakte bezeichnet t25 und t27 jeweils durch einen positiven Abschlussbeleg. Der Bezug zur vorherigen Belehrung bleibt bei strittiger Abschlusszeit offen."
    [withdrawalNoticeComplianceRule classifiedContract conflictingClosure warning],
  demo "SCHRIFTLICHE-ERHALTSBESTAETIGUNG" "Die Verbraucherin hat die bezeichneten Vertragsbestimmungen tatsächlich erhalten. Anschließend unterzeichnet sie die genau darauf bezogene Bestätigung eigenhändig."
    [acknowledgmentDutyRule classifiedContract contractualTerms,
      acknowledgmentComplianceRule classifiedContract contractualTerms signedReceipt],
  demo "BESTAETIGUNG-NUR-IN-TEXTFORM" "Die Verbraucherin bestätigt den Empfang durch einfache E-Mail. Die fallbezogene Prüfung schließt schriftliche, qualifiziert elektronische und andere zugelassene Formen aus."
    [acknowledgmentDutyRule classifiedContract contractualTerms,
      acknowledgmentComplianceRule classifiedContract contractualTerms unsignedReceipt],
  demo "WIDERRUFSFORMULAR-PASSEND" "Dem Vertrag ist das Formblatt nach Anhang V in der für diese Verbraucherin rechtlich bestimmten Sprache mit den einschlägigen deutlichen Angaben beigefügt."
    [withdrawalDetailsDutyRule classifiedContract, joinedWithdrawalFormRule classifiedContract formed joined],
  demo "SPRACHE-DES-WIDERRUFSFORMULARS-OFFEN" "Die passende Form und die Anlagenzuordnung sind belegt. Die rechtlich richtige Sprache nach § 483 für diesen Verbraucher ist ungeklärt."
    [withdrawalDetailsDutyRule classifiedContract,
      joinedWithdrawalFormRule classifiedContract formed { joined with inProperLanguageAccordingTo483 := .unknown }]]

def package : Package := {
  id := "holiday-consumer-information"
  title := "Vorvertragliche Informationen und Widerrufsbelehrung für Urlaubsverträge (§§ 482, 482a BGB)"
  cases := definitionCases ++ priorCases ++ marketingCases ++ withdrawalCases
}

end GermanLegalLean.BGB.HolidayConsumerInformation
