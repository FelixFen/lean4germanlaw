import GermanLegalLean.Statutes.BGB.PaymentInformationCharges

namespace GermanLegalLean.BGB.PaymentServiceAgreements

open PaidBusinessManagement (RuleSection fact gap chronology)
open PaymentServiceScope (Contract Reference)
open PaymentInformationTerritory (TimeRegime)
open PaymentInformationCharges (InformationFee ProvidedInformation Request Reasons)
open PaymentInformationRoles (Inquiry)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev singleSource := "bgb.675f.1.1.single-payment-contract"
abbrev userSource := "bgb.675f.1.1.payer-payee-or-both"
abbrev frameworkSource := "bgb.675f.2.1.framework-duty-to-execute-payments"
abbrev accountSource := "bgb.675f.2.1.framework-duty-to-maintain-specified-payment-account"
abbrev connectedSource := "bgb.675f.2.2.framework-contract-within-or-linked-to-other-contract"
abbrev outsideServiceSource := "bgb.675f.3.1.right-to-use-initiation-or-account-information"
abbrev onlineSource := "bgb.675f.3.1.exception-for-account-without-user-online-access"
abbrev noProviderContractSource := "bgb.675f.3.2.no-third-party-provider-contract-as-condition"
abbrev paymentSource := "bgb.675f.4.1.payment-event-separate-from-underlying-relationship"
abbrev orderSource := "bgb.675f.4.2.payment-order-from-payer-to-provider"
abbrev feesSource := "bgb.675f.5.1.agreed-payment-service-fee"
abbrev ancillarySource := "bgb.675f.5.2.only-permitted-and-agreed-ancillary-fee"
abbrev costsSource := "bgb.675f.5.2.reasonable-fee-oriented-to-actual-costs"
abbrev incentiveSource := "bgb.675f.6.1.cannot-exclude-payee-reductions-or-incentives"

structure DatedEvent where
  event : Occurrence
  localTime : Datum Moment
  deriving Repr

def DatedEvent.sameClock (d : DatedEvent) (source : String) : Guard :=
  d.localTime.checked "Zeitmarke des konkreten Ereignisses im örtlichen Kalender" [source] fun localTime =>
    match localTime.tick? with
    | none => gap source "Örtliche Zeitmarke wird vom unterstützten Kalender nicht abgebildet"
    | some tick => .check "Kalenderzeit ist dem konkret belegten Ereignis zugeordnet" (tick == d.event.atTime)

def DatedEvent.observed (d : DatedEvent) (asOf : Tick) (label source : String) : Guard := .all [
  .check "Ereigniskennung ist angegeben" !d.event.name.isEmpty,
  d.event.observed asOf label [source],
  d.sameClock source]

def ordered (earlier later : Occurrence) (sameMark : Evidence) (description source : String) : Guard :=
  if earlier.name.isEmpty || later.name.isEmpty then gap source (description ++ " – Ereigniskennungen fehlen")
  else if earlier.name == later.name && earlier.atTime != later.atTime then
    fact source (description ++ " – dieselbe Ereigniskennung trägt unterschiedliche Zeiten") .disputed
  else if earlier.atTime == later.atTime then fact source (description ++ " – Reihenfolge bei gleicher Marke") sameMark
  else .check description (earlier.atTime < later.atTime)

inductive UserRole where
  | payer | payee | both | other | unknown | disputed
  deriving BEq, Repr

def UserRole.qualifies (r : UserRole) : Guard :=
  fact userSource "Person nutzt den konkreten Zahlungsdienst als Zahler, Zahlungsempfänger oder in beiden Eigenschaften"
    (match r with | .payer | .payee | .both => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)

def UserRole.isPayee (r : UserRole) (source : String) : Guard :=
  fact source "Zahlungsdienstnutzer ist im geprüften Vertragsbestandteil Zahlungsempfänger"
    (match r with | .payee | .both => .yes | .payer | .other => .no | .unknown => .unknown | .disputed => .disputed)

inductive Integration where
  | independent
  | partOf (principalContract : String) (componentSeparatelyIdentifiable : Evidence)
  | tiedTo (otherContract : String) (legallyConnected : Evidence)
  | unknown | disputed
  deriving Repr

structure Account where
  scope : Reference
  id : String
  namedHolders : List String
  paymentAccountWithinTerms : Evidence := .unknown
  deriving Repr

def Account.belongs (a : Account) (r : Reference) (source : String) : Guard :=
  if a.scope != r then gap source "Zahlungskontobeurteilung für genau diesen Dienst und Vertrag"
  else .all [
    .check "Zahlungskonto und sämtliche bezeichneten Kontoinhaber sind identifiziert"
      (!a.id.isEmpty && a.namedHolders.Nodup && a.namedHolders.all (fun name => !name.isEmpty)),
    .check "Zahlungskonto lautet allein oder gemeinsam auf den konkret geprüften Nutzer" (a.namedHolders.contains r.user),
    fact source "Das bezeichnete Konto ist ein zu diesem Zahlungsdienst gehöriges Zahlungskonto"
      a.paymentAccountWithinTerms]

structure FrameworkTerms where
  recurringTransactions : Evidence
  account : Datum (Option Account)
  integration : Integration
  deriving Repr

inductive Agreement where
  | single (payment : String) (onlyThisTransaction : Evidence)
  | framework (terms : FrameworkTerms)
  | other | unknown | disputed
  deriving Repr

structure Context where
  contract : Contract
  role : UserRole
  agreement : Agreement
  evaluated : Moment
  temporal : TimeRegime
  applicableGermanLaw : Evidence := .unknown
  agreementClassifiedForThisComponent : Evidence := .unknown
  deriving Repr

def Context.scope (c : Context) : Reference := c.contract.ref

private def Context.contractVersion (c : Context) (source : String) : Guard :=
  match c.temporal with
  | .underArticle229Section45 _ _ (.thisPayment ..) =>
    gap source "Die zeitliche Normzuordnung des Vertrags selbst ist aus der einer Einzelzahlung nicht ableitbar"
  | _ => c.temporal.current "" c.evaluated source

private def Context.singleVersion (c : Context) (payment source : String) : Guard :=
  c.temporal.current payment c.evaluated source

private def Context.thirdPartyRightsVersion (c : Context) (source : String) : Guard :=
  c.temporal.currentForThirdPartyAccountAccess "" c.evaluated source

private def Context.correctClock (c : Context) (source : String) : Guard :=
  match c.evaluated.tick? with
  | none => gap source "Bewertungszeitpunkt im unterstützten örtlichen Kalender"
  | some tick => .check "Zeitbezug der Vertragsakte stimmt mit dem Bewertungszeitpunkt überein" (tick == c.contract.asOf)

def Context.common (c : Context) (source : String) : Guard := .all [
  fact source "Für diesen Vertragsbestandteil gilt das deutsche Zahlungsdienstrecht" c.applicableGermanLaw,
  c.contract.subtitleApplies .remainingPaymentSubtitle,
  c.correctClock source,
  c.role.qualifies,
  fact source "Einzelzahlungs- und Rahmenverhältnis wurden für den tatsächlich bezeichneten Vertragsbestandteil unterschieden"
    c.agreementClassifiedForThisComponent]

def Context.bound (c : Context) (source : String) : Guard :=
  .all [c.common source,c.contractVersion source]

def Context.framework (c : Context) (source : String) : Guard := .all [
  c.bound source,
  match c.agreement with
  | .framework terms => fact source "Der konkret bezeichnete Rahmen umfasst einzelne und aufeinanderfolgende Zahlungen"
    terms.recurringTransactions
  | .single .. | .other => fact source "Der bezeichnete Vertrag ist ein Zahlungsdiensterahmenvertrag" .no
  | .unknown => gap source "Beurteilung als Zahlungsdiensterahmenvertrag"
  | .disputed => fact source "Einordnung als Zahlungsdiensterahmenvertrag ist streitig" .disputed]

def Context.mustExecuteSingle (c : Context) (payment : String) : Guard := .all [
  c.common singleSource,c.singleVersion payment singleSource,
  match c.agreement with
  | .single chosen onlyThis => .all [
      .check "Die konkret geprüfte Zahlung ist die im Einzelzahlungsvertrag festgelegte Transaktion"
        (!chosen.isEmpty && chosen == payment),
      fact singleSource "Genau ein Zahlungsvorgang wurde vereinbart" onlyThis]
  | .framework _ | .other => fact singleSource "Eine Ausführungspflicht für genau eine Zahlung entsteht aus Einzelzahlungsvertrag" .no
  | .unknown => gap singleSource "Einzelzahlungsvertrag für genau den Zahlungsvorgang"
  | .disputed => fact singleSource "Einordnung des Vertrags als Einzelzahlungsvertrag ist streitig" .disputed]

def Context.mustExecuteFramework (c : Context) : Guard := c.framework frameworkSource

def Context.mustMaintainAccount (c : Context) (account : String) : Guard := .all [
  c.framework accountSource,
  match c.agreement with
  | .framework terms => terms.account.checked "Zahlungskonto im Vertragsrahmen" [accountSource] fun configured =>
    match configured with
    | none => fact accountSource "Vertragsrahmen umfasst die Führung eines Zahlungskontos" .no
    | some a => .all [a.belongs c.scope accountSource,
      .check "Die Pflicht betrifft dieses konkrete Zahlungskonto" (a.id == account)]
  | .single .. | .other => .bottom
  | .unknown => gap accountSource "Konto-Pflicht im konkret vereinbarten Vertragsrahmen"
  | .disputed => fact accountSource "Konto-Pflicht im Vertragsrahmen ist streitig" .disputed]

def Context.connectedFramework (c : Context) (otherContract : String) : Guard := .all [
  c.framework connectedSource,
  match c.agreement with
  | .framework terms => match terms.integration with
    | .partOf other separate | .tiedTo other separate => .all [
        .check "Sonstiger Vertrag ist vollständig bezeichnet, rechtlich zugeordnet und vom Zahlungsdienstverhältnis unterscheidbar"
          (!other.isEmpty && other == otherContract && other != c.scope.contract),
        fact connectedSource "Bestandteil oder vertraglicher Zusammenhang ist für genau diese Verträge rechtlich festgestellt" separate]
    | .independent => fact connectedSource "Rahmenvertrag ist Bestandteil oder steht in Verbindung mit einem sonstigen Vertrag" .no
    | .unknown => gap connectedSource "Verbindung dieses Rahmens zu einem sonstigen Vertrag"
    | .disputed => fact connectedSource "Verbindung zum sonstigen Vertrag ist streitig" .disputed
  | _ => gap connectedSource "Verbindung des Zahlungsdiensterahmens zu einem bezeichneten Vertrag"]

inductive ExternalService where
  | initiation | accountInformation | other | unknown | disputed
  deriving Repr

def ExternalService.qualifies (service : ExternalService) : Guard :=
  fact outsideServiceSource "Konkret bezeichneter Drittdienst ist ein nach § 675c Abs. 3 und ZAG eingeordneter Zahlungsauslöse- oder Kontoinformationsdienst"
    (match service with | .initiation | .accountInformation => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure Access where
  account : Account
  requestedService : String
  externalProvider : String
  serviceKind : ExternalService
  exactServiceAndAccountLegallyPaired : Evidence := .unknown
  holdingProviderOperatesThisUsersAccount : Evidence := .unknown
  onlineActuallyAccessibleToTheUser : Evidence := .unknown
  deriving Repr

def Access.relevant (a : Access) (c : Context) (source : String) : Guard := .all [
  c.common source,c.thirdPartyRightsVersion source,a.account.belongs c.scope source,
  a.serviceKind.qualifies,
  .check "Drittdienst und sein vom Kontoführer verschiedener Anbieter sind identifiziert"
    (!a.requestedService.isEmpty && !a.externalProvider.isEmpty && a.externalProvider != c.scope.serviceProvider),
  fact source "Dieser konkrete Dienst soll rechtlich zugeordnet gerade für dieses Nutzerkonto verwendet werden"
    a.exactServiceAndAccountLegallyPaired,
  fact source "Gerade der im Vertrag bezeichnete Kontoführer führt dieses Nutzerkonto"
    a.holdingProviderOperatesThisUsersAccount]

def Access.available (a : Access) (c : Context) : Guard := .all [
  a.relevant c outsideServiceSource,
  fact onlineSource "Das konkrete Konto ist für diesen Nutzer zum Bewertungszeitpunkt online zugänglich"
    a.onlineActuallyAccessibleToTheUser]

def Access.blockedByOfflineAccount (a : Access) (c : Context) : Guard := .all [
  a.relevant c onlineSource,
  .deny (fact onlineSource "Konto ist für diesen Nutzer online zugänglich" a.onlineActuallyAccessibleToTheUser)]

def Access.providerBearsOfflineExceptionProof (a : Access) (c : Context) : Guard :=
  .all [a.relevant c onlineSource,
    fact onlineSource "Die gesetzgeberische Begründung ordnet den Nachweis fehlenden Online-Zugangs dem Kontoführer zu" .yes]

structure ProviderCondition where
  scope : Reference
  account : String
  externalProvider : String
  request : String
  setByHoldingProvider : Evidence := .unknown
  demandsSeparateContractWithThisServiceForAccess : Evidence := .unknown
  deriving Repr

def ProviderCondition.prohibited (p : ProviderCondition) (a : Access) (c : Context) : Guard := .all [
  a.available c,
  .check "Geforderter Vertrag betrifft denselben Dienstleister, dieselbe Nutzung und dasselbe Nutzerkonto"
    (p.scope == c.scope && p.account == a.account.id && p.externalProvider == a.externalProvider &&
      p.request == a.requestedService),
  fact noProviderContractSource "Abhängigkeit wird gerade vom kontoführenden Zahlungsdienstleister gesetzt" p.setByHoldingProvider,
  fact noProviderContractSource "Kontoführer macht Nutzung von einem Vertrag mit dem fremden Dienstleister zu eben diesem Zweck abhängig"
    p.demandsSeparateContractWithThisServiceForAccess]

inductive Movement where
  | provides | transmits | withdraws | other | unknown | disputed
  deriving Repr

structure Transaction where
  id : String
  payer : String
  payee : String
  movement : Movement
  aboutMoney : Evidence := .unknown
  underlyingRelation : Datum String := .unknown
  movementOccurred : Evidence := .unknown
  deriving Repr

def Transaction.identifiedMovement (t : Transaction) : Guard := .all [
  .check "Vorgang, Zahler und Zahlungsempfänger sind individuell bezeichnet"
    (!t.id.isEmpty && !t.payer.isEmpty && !t.payee.isEmpty),
  fact paymentSource "Die Art der bezeichneten Bewegung ist Bereitstellung, Übermittlung oder Abhebung"
    (match t.movement with | .provides | .transmits | .withdraws => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)]

def Transaction.qualifies (t : Transaction) : Guard := .all [
  t.identifiedMovement,
  fact paymentSource "Tatsächlich bewirkte Handlung betrifft einen Geldbetrag" t.aboutMoney,
  fact paymentSource "Die bezeichnete Bewegung ist tatsächlich bewirkt worden" t.movementOccurred]

inductive Route where
  | direct (addressee : String)
  | throughInitiation (provider : String) (isQualifyingInitiationService : Evidence)
  | throughPayee (payee : String)
  | other | unknown | disputed
  deriving Repr

structure Order where
  scope : Reference
  id : String
  payment : String
  issuer : String
  addressedToPayersProvider : String
  issued : Occurrence
  route : Route
  instructionToExecuteTheseFunds : Evidence := .unknown
  reviewedProviderActsForThisPayer : Evidence := .unknown
  deriving Repr

def Order.qualifies (o : Order) (t : Transaction) (c : Context) : Guard := .all [
  c.scope.identified,c.correctClock orderSource,c.singleVersion t.id orderSource,t.identifiedMovement,
  fact orderSource "Deutsches Zahlungsdienstrecht gilt für den konkret geprüften Auftrag" c.applicableGermanLaw,
  .check "Zahlungsauftrag stammt vom bezeichneten Zahler und ist an seinen bezeichneten Dienstleister gerichtet"
    (o.scope == c.scope && !o.id.isEmpty && o.payment == t.id && o.issuer == t.payer &&
      o.addressedToPayersProvider == c.scope.serviceProvider),
  fact orderSource "Adressierter Zahlungsdienstleister handelt für diesen Zahler bei der konkreten Zahlung"
    o.reviewedProviderActsForThisPayer,
  o.issued.observed c.contract.asOf "Zahlungsauftrag wurde tatsächlich erteilt" [orderSource],
  fact orderSource "Der Auftrag weist die konkrete Ausführung dieses Geldvorgangs an" o.instructionToExecuteTheseFunds,
  match o.route with
  | .direct receiver => .check "Zahler hat seinen Zahlungsdienstleister unmittelbar adressiert" (receiver == o.addressedToPayersProvider)
  | .throughInitiation provider qualified => .all [
      .check "Der vermittelnde Zahlungsauslösedienstleister ist bestimmt und nicht der Adressat"
        (!provider.isEmpty && provider != o.addressedToPayersProvider),
      fact orderSource "Bezeichneter Mittler ist konkreter Zahlungsauslösedienstleister" qualified]
  | .throughPayee person => .check "Die mittelbare Anweisung betrifft den Zahlungsempfänger genau dieses Vorgangs" (person == t.payee)
  | .other => fact orderSource "Konkreter Übermittlungsweg gehört zu einer der gesetzlichen Auftragsvarianten" .no
  | .unknown => gap orderSource "Unmittelbarer oder gesetzlich erfasster mittelbarer Auftragsweg"
  | .disputed => fact orderSource "Der Übermittlungsweg des Auftrags ist streitig" .disputed]

inductive AncillaryStatute where
  | replacementOfInstrument | lawfulRejection | processingLateRevocation | recoveringFromWrongIdentifier
  deriving BEq, Repr

def AncillaryStatute.citation : AncillaryStatute → String
  | .replacementOfInstrument => "§ 675l Abs. 1 Satz 3 BGB"
  | .lawfulRejection => "§ 675o Abs. 1 Satz 4 BGB"
  | .processingLateRevocation => "§ 675p Abs. 4 Satz 3 BGB"
  | .recoveringFromWrongIdentifier => "§ 675y Abs. 5 Satz 5 BGB"

structure AncillaryAssessment where
  scope : Reference
  item : String
  statute : AncillaryStatute
  trigger : Occurrence
  exactActMeetsLegalRequirementsOfThatProvision : Evidence := .unknown
  directReplacementCosts : Datum Nat := .unknown
  deriving Repr

inductive AncillaryPermission where
  | section675d (fee : InformationFee) (information : ProvidedInformation) (request : Request) (reasons : Reasons) (inquiry : Inquiry)
  | specificallyAssessed (assessment : AncillaryAssessment)
  | excludedPurportedReference (rule : RuleSection) (position : String)
  | disallowed | unknown | disputed
  deriving Repr

inductive FeeBasis where
  | mainService
  | ancillary (permission : AncillaryPermission)
  | other | unknown | disputed
  deriving Repr

structure Fee where
  scope : Reference
  item : String
  agreement : Occurrence
  basis : FeeBasis
  amountCents : Datum Nat
  actualCostsCents : Datum Nat := .unknown
  acceptedForThisExactServiceOrDuty : Evidence := .unknown
  mainOrAncillaryServiceExactlyIdentified : Evidence := .unknown
  reasonableAndOrientedToActualCosts : Evidence := .unknown
  deriving Repr

private def Fee.ordinary (f : Fee) (c : Context) (source : String) : Guard := .all [
  c.bound source,
  .check "Entgelt betrifft genau diesen Zahlungsdienst, seine Nutzerperson und den konkret bezeichneten Leistungsposten"
    (f.scope == c.scope && !f.item.isEmpty && !f.agreement.name.isEmpty),
  f.agreement.observed c.contract.asOf "Entgeltvereinbarung" [source],
  chronology source [c.contract.concluded,f.agreement],
  fact source "Entgelt wurde zwischen diesem Dienstleister und Nutzer für den bezeichneten Posten wirksam vereinbart"
    f.acceptedForThisExactServiceOrDuty,
  fact source "Erfasster Leistungsposten ist tatsächlich und rechtlich identifiziert" f.mainOrAncillaryServiceExactlyIdentified]

private def Fee.notExplicitlyUnpaid (f : Fee) (source : String) : Guard :=
  match f.amountCents with
  | .found 0 => fact source "Für den Posten ist ein zu entrichtendes Entgelt vereinbart" .no
  | .disputed => fact source "Entgeltabrede enthält widersprüchliche Betragsbelege" .disputed
  | _ => .top

def Fee.mainDuty (f : Fee) (c : Context) : Guard := .all [
  f.ordinary c feesSource,
  f.notExplicitlyUnpaid feesSource,
  match f.basis with
  | .mainService => fact feesSource "Preis ist als Gegenleistung für die Erbringung des genau bezeichneten Zahlungsdienstes vereinbart" .yes
  | .ancillary _ | .other => fact feesSource "Preis ist für die Zahlungsdienst-Hauptleistung vereinbart" .no
  | .unknown => gap feesSource "Abgrenzung zwischen der Zahlungsdienst-Hauptleistung und Nebenpflicht"
  | .disputed => fact feesSource "Art des vereinbarten Preises ist streitig" .disputed]

def Fee.ancillaryDuty (f : Fee) (c : Context) : Guard := .all [
  f.ordinary c ancillarySource,
  f.notExplicitlyUnpaid ancillarySource,
  f.actualCostsCents.checked "Tatsächliche Kosten des konkret geprüften Leistungspostens in Cent" [costsSource] fun amount =>
    fact costsSource s!"Angemessenheit und Ausrichtung am belegten Aufwand von {amount} Cent sind rechtlich geprüft"
      f.reasonableAndOrientedToActualCosts,
  match f.basis with
  | .ancillary (.section675d fee information request reasons inquiry) => .all [
      .check "Sonderentgelt nach § 675d Abs. 4 betrifft denselben Posten und dieselbe Entgeltvereinbarung"
        (fee.scope == f.scope && fee.item == f.item && fee.agreement.name == f.agreement.name &&
          fee.agreement.atTime == f.agreement.atTime && inquiry.ctx.contract.ref == c.scope &&
          inquiry.ctx.contract.asOf == c.contract.asOf),
      (match inquiry.ctx.phase with
      | .formed => .all [
        .check "Informationsakte und Gebührenakte gehören zum identischen rechtlich geprüften Vertragsschluss"
          (inquiry.ctx.contract.concluded.name == c.contract.concluded.name),
        chronology ancillarySource [c.contract.concluded,inquiry.ctx.contract.concluded,
          f.agreement,fee.agreement,information.provided,request.requested]]
      | .prospective proposal _ => chronology ancillarySource
        [c.contract.concluded,proposal,f.agreement,fee.agreement,information.provided,request.requested]),
      f.amountCents.checked "Vereinbarte Höhe des Sonderentgelts" [costsSource] fun mainAmount =>
        fee.amountCents.checked "Nach § 675d Abs. 4 geprüfter Betrag" [costsSource] fun tested =>
          .check "Die gesetzliche Zulässigkeitsprüfung betrifft dieselbe Gebührenhöhe" (tested == mainAmount),
      f.actualCostsCents.checked "Zum Gebührenposten gehöriger tatsächlicher Aufwand" [costsSource] fun mainCosts =>
        fee.actualCostsCents.checked "Nach § 675d Abs. 4 geprüfte tatsächliche Kosten" [costsSource] fun tested =>
          .check "Geschuldeter und zugelassener Posten beziehen sich auf denselben tatsächlichen Aufwand" (tested == mainCosts),
      fee.allowedFor information request reasons inquiry]
  | .ancillary (.specificallyAssessed review) => .all [
      .check "Tatsächlich geprüfte gesetzliche Zulassung betrifft genau diesen Vertrag und dieselbe Nebenpflicht"
        (review.scope == f.scope && review.item == f.item && !review.trigger.name.isEmpty),
      review.trigger.observed c.contract.asOf "Zulassung betrifft einen tatsächlich belegten Vorgang" [ancillarySource],
      chronology ancillarySource [c.contract.concluded,f.agreement,review.trigger],
      fact ancillarySource (review.statute.citation ++ " erfasst rechtlich den genau bezeichneten konkreten Vorgang")
        review.exactActMeetsLegalRequirementsOfThatProvision,
      if review.statute == .replacementOfInstrument then
        review.directReplacementCosts.checked "Ausschließlich und unmittelbar mit dem Ersatz verbundene Kosten" [costsSource] fun cap =>
          f.amountCents.checked "Vereinbartes Ersatzentgelt" [costsSource] fun amount =>
            .check "Ersatzentgelt übersteigt die ausschließlich und unmittelbar verbundenen Kosten nicht" (amount ≤ cap)
      else c.framework ancillarySource]
  | .ancillary (.excludedPurportedReference provision position) =>
    fact ancillarySource (provision.citation ++ " " ++ position ++ " ist kein eigenständiger Zulassungstatbestand für diese Nebenpflicht") .no
  | .ancillary .disallowed | .mainService | .other => fact ancillarySource "Eine gesetzliche Zulassung gerade dieses Nebenentgelts greift" .no
  | .ancillary .unknown | .unknown => gap ancillarySource "Einschlägige Zulassung für genau dieses Nebenpflichtentgelt im Zahlungsdiensteuntertitel"
  | .ancillary .disputed | .disputed => fact ancillarySource "Gesetzliche Zulassung des konkreten Nebenpflichtentgelts ist streitig" .disputed]

def Fee.amountOwed (f : Fee) (c : Context) : Guard × Option Nat :=
  let g := .all [
    .any [f.mainDuty c,f.ancillaryDuty c],
    f.amountCents.checked "Zu zahlender vereinbarter Betrag in Cent" [feesSource,ancillarySource] fun amount =>
      .check "Die konkret vereinbarte Gebühr ist positiv" (0 < amount)]
  (g,if g.established then f.amountCents.value? else none)

inductive Incentive where
  | reduction | otherBenefit | surcharge | unknown | disputed
  deriving Repr

structure IncentiveExclusion where
  scope : Reference
  clause : String
  payer : String
  instrument : String
  incentive : Incentive
  payeeEntitledToOfferToThisPayer : Evidence := .unknown
  excludesOfferingThisIncentive : Evidence := .unknown
  appliesToThisInstrument : Evidence := .unknown
  deriving Repr

def IncentiveExclusion.prohibited (x : IncentiveExclusion) (c : Context) : Guard := .all [
  c.framework incentiveSource,c.role.isPayee incentiveSource,
  .check "Klausel, Zahler und bestimmtes Zahlungsinstrument sind für genau diesen Rahmenvertrag bezeichnet"
    (x.scope == c.scope && !x.clause.isEmpty && !x.payer.isEmpty && !x.instrument.isEmpty),
  fact incentiveSource "Es handelt sich um eine Ermäßigung oder einen anderweitigen Anreiz"
    (match x.incentive with | .reduction | .otherBenefit => .yes | .surcharge => .no | .unknown => .unknown | .disputed => .disputed),
  fact incentiveSource "Der Zahlungsempfänger kann gerade diesem Zahler den Anreiz anbieten" x.payeeEntitledToOfferToThisPayer,
  fact incentiveSource "Der vertragliche Ausschluss betrifft dieses konkrete Angebot" x.excludesOfferingThisIncentive,
  fact incentiveSource "Ermäßigung oder Anreiz setzen Nutzung des bestimmten Instruments voraus" x.appliesToThisInstrument]

end GermanLegalLean.BGB.PaymentServiceAgreements
