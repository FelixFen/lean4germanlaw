import GermanLegalLean.Statutes.BGB.PaymentInformationRoles

namespace GermanLegalLean.BGB.PaymentInformationCharges

open PaidBusinessManagement (fact gap ordered chronology)
open PaymentInformationRoles (Inquiry ProviderRole)
open PaymentServiceScope (Reference)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev requestSource := "bgb.675d.4.1.provider-information-fee-only-for-requested-provision"
abbrev frequencySource := "bgb.675d.4.1.1.more-frequent-than-statutory"
abbrev extraSource := "bgb.675d.4.1.2.beyond-statutory-information"
abbrev channelSource := "bgb.675d.4.1.3.communication-method-differs-from-framework-agreement"
abbrev appropriateSource := "bgb.675d.4.2.appropriate-amount-oriented-to-actual-cost"
abbrev othersSource := "bgb.675d.5.1.payee-cash-withdrawal-provider-or-third-party-information"
abbrev priorTotalSource := "bgb.675d.5.2.payer-owes-specified-charge-only-after-prior-full-disclosure"

structure ProvidedInformation where
  scope : Reference
  payment : String
  item : String
  provider : String
  customer : String
  provided : Occurrence
  actuallyMadeAvailableToThisUser : Evidence := .unknown
  deriving Repr

def ProvidedInformation.bound (p : ProvidedInformation) (q : Inquiry) : Guard := .all [
  q.bound,
  q.ctx.subtitleApplies .remainingPaymentSubtitle,
  q.ctx.informationPermittedByTerritory .rest,
  .check "Angebot und tatsächlich erbrachte Unterrichtung betreffen die bezeichnete Zahlung, den Dienstleister und den Nutzer"
    (p.scope == q.ctx.contract.ref && p.payment == q.ctx.payment && p.provider == q.ctx.contract.ref.serviceProvider &&
      p.customer == q.ctx.contract.ref.user && !p.item.isEmpty && !p.provided.name.isEmpty),
  p.provided.observed q.ctx.contract.asOf "Die bezeichnete zusätzliche Information wurde erbracht" [requestSource],
  fact requestSource "Mitteilung wurde genau diesem Nutzer tatsächlich bereitgestellt" p.actuallyMadeAvailableToThisUser]

structure Request where
  scope : Reference
  item : String
  sender : String
  requested : Occurrence
  askedForExactlyThisProvision : Evidence := .unknown
  beforeProvisionAtSharedMarker : Evidence := .unknown
  deriving Repr

def Request.partOf (r : Request) (p : ProvidedInformation) (q : Inquiry) : Guard := .all [
  .check "Das Verlangen dieses Nutzers betrifft exakt die bereitgestellte Information"
    (r.scope == p.scope && r.item == p.item && r.sender == p.customer && !r.requested.name.isEmpty),
  r.requested.observed q.ctx.contract.asOf "Zahlungsdienstnutzer hat diese Information tatsächlich verlangt" [requestSource],
  ordered requestSource "Das konkrete Verlangen des Nutzers geht der Leistung voraus"
    r.requested p.provided r.beforeProvisionAtSharedMarker,
  fact requestSource "Bereitstellung erfolgte aufgrund genau dieses Verlangens" r.askedForExactlyThisProvision]

structure CommunicationReview where
  scope : Reference
  item : String
  agreedMethod : String
  actualMethod : String
  frameworkAgreementActuallyControlsThisInformation : Evidence := .unknown
  methodNamesCorrectlyIdentifyTheDifferentMethods : Evidence := .unknown
  deriving Repr

def CommunicationReview.different (m : CommunicationReview) (p : ProvidedInformation) : Guard := .all [
  .check "Die Methodenprüfung betrifft genau diese Informationsposition und deren Rahmenvertrag"
    (m.scope == p.scope && m.item == p.item && !m.agreedMethod.isEmpty && !m.actualMethod.isEmpty),
  fact channelSource "Die Kommunikation ist für diese Information im konkret bezeichneten Rahmenvertrag wirksam vereinbart"
    m.frameworkAgreementActuallyControlsThisInformation,
  fact channelSource "Die bezeichneten Methoden beschreiben tatsächlich die vereinbarte und die verwendete Kommunikation"
    m.methodNamesCorrectlyIdentifyTheDifferentMethods,
  .check "Tatsächlich verwendetes Kommunikationsmittel weicht vom vereinbarten ab"
    (m.actualMethod != m.agreedMethod)]

structure Reasons where
  scope : Reference
  item : String
  moreFrequentThanArticle248Requires : Evidence := .unknown
  goesBeyondArticle248 : Evidence := .unknown
  differentCommunication : Datum (Option CommunicationReview) := .unknown
  deriving Repr

def Reasons.specialService (r : Reasons) (p : ProvidedInformation) : Guard := .all [
  .check "Einschlägige Sonderleistung ist genau diesem Auskunftsvorgang zugeordnet" (r.scope == p.scope && r.item == p.item),
  .any [
    fact frequencySource "Diese Information wird für diesen Nutzer häufiger als gesetzlich vorgegeben erbracht"
      r.moreFrequentThanArticle248Requires,
    fact extraSource "Inhalt dieser Information geht über die konkret einschlägigen gesetzlichen Angaben hinaus"
      r.goesBeyondArticle248,
    r.differentCommunication.checked "Abweichend vom Rahmenvertrag verwendetes Kommunikationsmittel" [channelSource] fun
      | none => fact channelSource "Für diese Information wird ein vom Rahmenvertrag abweichendes Kommunikationsmittel verwendet" .no
      | some m => m.different p]]

structure InformationFee where
  scope : Reference
  item : String
  agreement : Occurrence
  specificallyAgreedWithThisUser : Evidence := .unknown
  amountCents : Datum Nat := .unknown
  actualCostsCents : Datum Nat := .unknown
  reasonableForThisService : Evidence := .unknown
  alignedWithActualCostsForThisService : Evidence := .unknown
  deriving Repr

def InformationFee.agreedFor (f : InformationFee) (p : ProvidedInformation) (q : Inquiry) : Guard := .all [
  .check "Entgeltvereinbarung bezieht sich auf den konkreten Nutzer und genau diese Unterrichtung"
    (f.scope == p.scope && f.item == p.item && !f.agreement.name.isEmpty),
  f.agreement.observed q.ctx.contract.asOf "Vereinbarung zur konkreten Unterrichtung ist tatsächlich getroffen" [requestSource],
  chronology requestSource [f.agreement,p.provided],
  if f.amountCents.value? == some 0 then fact requestSource "Für diese Unterrichtung ist ein Entgelt vereinbart" .no else .top,
  fact requestSource "Die Parteien haben das Entgelt für genau den bezeichneten Vorgang wirksam vereinbart"
    f.specificallyAgreedWithThisUser]

def InformationFee.reasonable (f : InformationFee) : Guard := .all [
  f.amountCents.checked "Konkret vereinbarter Betrag für die Information" [appropriateSource]
    (fun amount => .check "Die Vereinbarung enthält ein positives Entgelt" (0 < amount)),
  f.actualCostsCents.checked "Tatsächliche zugeordnete Kosten des Zahlungsdienstleisters" [appropriateSource] fun _ => .top,
  fact appropriateSource "Das konkrete Entgelt für genau diese Unterrichtung ist angemessen" f.reasonableForThisService,
  fact appropriateSource "Dieses konkret vereinbarte Entgelt ist an den hierfür tatsächlich angefallenen Kosten ausgerichtet"
    f.alignedWithActualCostsForThisService]

def InformationFee.allowedFor (f : InformationFee) (p : ProvidedInformation) (r : Request) (reasons : Reasons)
    (q : Inquiry) : Guard :=
  .all [p.bound q,f.agreedFor p q,r.partOf p q,reasons.specialService p,f.reasonable]

def InformationFee.prohibitedFor (f : InformationFee) (p : ProvidedInformation) (r : Request) (reasons : Reasons)
    (q : Inquiry) : Guard :=
  .all [p.bound q,f.agreedFor p q,.deny (.all [r.partOf p q,reasons.specialService p,f.reasonable])]

inductive OtherActor where
  | payee | cashWithdrawalProvider | thirdPartyWhoCanInitiate
  deriving BEq, DecidableEq, Repr

inductive OtherTopic where
  | payeeCurrencyConversion | payeeChargeOrReduction | cashWithdrawalBefore | cashWithdrawalReceipt | thirdPartyCharge
  deriving BEq, DecidableEq, Repr

def OtherTopic.actor : OtherTopic → OtherActor
  | .payeeCurrencyConversion | .payeeChargeOrReduction => .payee
  | .cashWithdrawalBefore | .cashWithdrawalReceipt => .cashWithdrawalProvider
  | .thirdPartyCharge => .thirdPartyWhoCanInitiate

def OtherTopic.paymentCondition : OtherTopic → Bool
  | .payeeChargeOrReduction | .thirdPartyCharge => true
  | _ => false

structure OtherRequirement where
  scope : Reference
  payment : String
  identifier : String
  topic : OtherTopic
  actor : OtherActor
  actorId : String
  payerOrAffectedCustomer : String
  legallyTheActualActorForThisOperation : Evidence := .unknown
  eventTriggersThisExactArticle248Duty : Evidence := .unknown
  applicabilityInLightOfAnyValidDeparture : Evidence := .unknown
  deriving Repr

def OtherRequirement.owed (r : OtherRequirement) (c : PaymentInformationTerritory.Context) : Guard := .all [
  c.bound othersSource,c.subtitleApplies .remainingPaymentSubtitle,
  c.informationPermittedByTerritory .rest,
  .check "Information betrifft genau die bezeichnete Leistung und den dazu gehörenden Zahlungsvorgang"
    (r.scope == c.contract.ref && r.payment == c.payment && !r.payment.isEmpty && !r.identifier.isEmpty &&
      !r.actorId.isEmpty && !r.payerOrAffectedCustomer.isEmpty && r.actorId != r.payerOrAffectedCustomer),
  .check "Die bezeichnete Information ist gerade dieser gesetzlichen Rolle zugeordnet" (r.topic.actor == r.actor),
  fact othersSource "Die konkret bezeichnete Person ist Zahlungsempfänger, Bargeldabhebungsdienstleister oder einschlägiger Dritter"
    r.legallyTheActualActorForThisOperation,
  fact othersSource "Das konkrete Verhalten löst die bezeichnete Informationspflicht nach Art. 248 § 17, § 17a oder § 18 EGBGB aus"
    r.eventTriggersThisExactArticle248Duty,
  fact othersSource "Pflicht zur konkret geforderten Information gilt in ihrem Umfang unter Berücksichtigung einer wirksamen abweichenden Vereinbarung"
    r.applicabilityInLightOfAnyValidDeparture]

inductive OtherReferenceTime where
  | initiation | cashWithdrawal | cashReceived
  deriving BEq, DecidableEq, Repr

structure OtherNotice where
  scope : Reference
  payment : String
  forRequirement : String
  actor : String
  recipient : String
  provided : Occurrence
  referenceTime : Occurrence
  referenceKind : OtherReferenceTime
  referenceIsLegallyCorrectAndAssigned : Evidence := .unknown
  actuallyProvidedToThisRecipient : Evidence := .unknown
  fullRequiredInformation : Evidence := .unknown
  atCorrectSharedSequence : Evidence := .unknown
  amountDisclosedCents : Datum Nat := .unknown
  deriving Repr

def OtherNotice.admitted (n : OtherNotice) (r : OtherRequirement)
    (c : PaymentInformationTerritory.Context) : Guard := .all [
  r.owed c,
  .check "Mitteilung und Bezugsereignis betreffen genau dieselbe Pflicht dieses anderen Akteurs"
    (n.scope == r.scope && n.payment == r.payment && n.forRequirement == r.identifier && n.actor == r.actorId &&
      n.recipient == r.payerOrAffectedCustomer && !n.provided.name.isEmpty && !n.referenceTime.name.isEmpty),
  n.provided.observed c.contract.asOf "Konkrete Auskunft wurde erteilt" [othersSource],
  n.referenceTime.observed c.contract.asOf "Maßgeblicher Zahlungsvorgang oder Bargeldempfang ist tatsächlich festgestellt"
    [othersSource],
  fact othersSource "Bezugsereignis gehört nach eigenständiger Prüfung zu genau dieser Auslösung oder Abhebung"
    n.referenceIsLegallyCorrectAndAssigned,
  fact othersSource "Inhalt steht dem gesetzlich bestimmten Adressaten nachweislich zur Verfügung"
    n.actuallyProvidedToThisRecipient,
  fact othersSource "Die Auskunft enthält alle für diese Position erforderlichen Angaben" n.fullRequiredInformation,
  if r.topic == .cashWithdrawalReceipt then .all [
    .check "Quittung wird nach dem konkreten Erhalt des Bargelds beurteilt" (n.referenceKind == .cashReceived),
    ordered othersSource "Quittung folgt auf den Erhalt des Bargelds" n.referenceTime n.provided n.atCorrectSharedSequence]
  else .all [
    .check "Angaben werden am für die Pflicht bestimmten Zeitpunkt der Auslösung oder tatsächlichen Abhebung gemessen"
      (n.referenceKind == (if r.topic == .cashWithdrawalBefore then .cashWithdrawal else .initiation)),
    ordered othersSource "Konkrete Unterrichtung war vor der Auslösung des Zahlungsvorgangs oder der Abhebung verfügbar"
      n.provided n.referenceTime n.atCorrectSharedSequence]]

structure ClaimedPayerCharge where
  scope : Reference
  payment : String
  forRequirement : String
  chargeHolder : String
  amountCents : Datum Nat := .unknown
  entitlementUnderOtherApplicableRules : Evidence := .unknown
  deriving Repr

def ClaimedPayerCharge.priorFullInformation (f : ClaimedPayerCharge) (n : OtherNotice) (r : OtherRequirement)
    (c : PaymentInformationTerritory.Context) : Guard := .all [
  .check "Die Zahlungsvoraussetzung betrifft den Entgeltzweig des Art. 248 § 17 Abs. 2 oder § 18"
    r.topic.paymentCondition,
  .check "Verlangtes Entgelt gehört exakt zu der geprüften Auskunft und der konkret anspruchstellenden Person"
    (f.scope == r.scope && f.payment == r.payment && f.forRequirement == r.identifier && f.chargeHolder == r.actorId),
  n.admitted r c,
  f.amountCents.checked "Vollständiges geltend gemachtes Instrumententgelt" [priorTotalSource] fun amount =>
    n.amountDisclosedCents.checked "Die nachweisbar vorher bekannt gemachte volle Höhe" [priorTotalSource]
      (fun announced => .check "Erhobenes Entgelt und zuvor vollständig bekannt gemachte Höhe stimmen überein"
        (0 < amount && amount == announced))]

def ClaimedPayerCharge.owed (f : ClaimedPayerCharge) (n : OtherNotice) (r : OtherRequirement)
    (c : PaymentInformationTerritory.Context) : Guard := .all [
  f.priorFullInformation n r c,
  fact priorTotalSource "Anspruchsgrund und Zulässigkeit des Entgelts sind nach den daneben geltenden Regeln tatsächlich festgestellt"
    f.entitlementUnderOtherApplicableRules]

end GermanLegalLean.BGB.PaymentInformationCharges
