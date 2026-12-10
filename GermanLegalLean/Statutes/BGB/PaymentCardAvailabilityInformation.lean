import GermanLegalLean.Statutes.BGB.PaymentInstrumentIssuerDuties

namespace GermanLegalLean.BGB.PaymentCardAvailabilityInformation

open PaidBusinessManagement (fact gap chronology)
open PaymentInstrument (InstrumentReference)
open PaymentServiceAgreements (Account ordered)
open PaymentServiceScope (Reference)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev infoSource := "bgb.675m.3.1.payer-may-demand-identity-of-card-issuer-and-answer"

structure IssuerInquiry where
  scope : Reference
  instrument : InstrumentReference
  id : String
  cardIssuer : String
  account : Account
  payment : String
  amountCents : Datum Nat
  arrivedAtAccountProvider : Occurrence
  requesterIssuesThisCardInstrument : Evidence := .unknown
  heldByThisPayersAccountProvider : Evidence := .unknown
  actualInquiryRequestsAvailabilityForThisCardTransaction : Evidence := .unknown
  requestAfterAccountRelationAtSharedMark : Evidence := .unknown
  deriving Repr

def IssuerInquiry.actual (q : IssuerInquiry) (c : PaymentServiceAgreements.Context) : Guard := .all [
  c.bound infoSource,q.account.belongs c.scope infoSource,q.instrument.valid,
  .check "Kartenzahlung, kartenausgebender Dienst und geprüftes Konto werden dem konkreten Zahler zugeordnet"
    (q.scope == c.scope && !q.id.isEmpty && !q.cardIssuer.isEmpty && !q.payment.isEmpty &&
      q.cardIssuer != c.scope.serviceProvider &&
      q.instrument.scope.user == c.scope.user && q.instrument.scope.serviceProvider == q.cardIssuer &&
      !q.arrivedAtAccountProvider.name.isEmpty && (c.role == .payer || c.role == .both)),
  q.arrivedAtAccountProvider.observed c.contract.asOf "Kartenausgeber hat tatsächlich beim Kontoführer angefragt" [infoSource],
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider],
  ordered c.contract.concluded q.arrivedAtAccountProvider q.requestAfterAccountRelationAtSharedMark
    "Beim Eingang des Ersuchens führt der konkrete Dienstleister das zugeordnete Zahlungskonto" infoSource,
  q.amountCents.checked "Das Ersuchen betrifft den konkret benötigten Betrag für diese kartengebundene Zahlung" [infoSource] fun amount =>
    fact infoSource s!"Tatsächlich wurde nach der Verfügbarkeit des zugeordneten Betrags von {amount} Cent für die konkrete Kartenzahlung gefragt"
      q.actualInquiryRequestsAvailabilityForThisCardTransaction,
  fact infoSource "Der fragende konkrete Dienst ist Ausgeber des genau bezeichneten kartengebundenen Zahlungsinstruments"
    q.requesterIssuesThisCardInstrument,
  fact infoSource "Der Empfänger der tatsächlichen Anfrage ist genau der kontoführende Dienstleister des Zahlers"
    q.heldByThisPayersAccountProvider]

inductive AnswerValue where
  | yes | no | unknown | disputed
  deriving BEq, Repr

def AnswerValue.known (answer : AnswerValue) : Guard :=
  match answer with
  | .yes => fact infoSource "Erteilte Antwort zur Geldbetragsverfügbarkeit lautet Ja" .yes
  | .no => fact infoSource "Erteilte Antwort zur Geldbetragsverfügbarkeit lautet Nein" .yes
  | .unknown => gap infoSource "Tatsächlich erteilte Ja- oder Nein-Antwort des Kontoführers"
  | .disputed => fact infoSource "Erteilte Ja- oder Nein-Antwort des Kontoführers ist streitig" .disputed

structure Answer where
  scope : Reference
  inquiry : String
  issuer : String
  given : Occurrence
  value : AnswerValue
  legallyTheResponseToThisExactInquiry : Evidence := .unknown
  afterInquiryAtSharedMark : Evidence := .unknown
  deriving Repr

def Answer.belongs (a : Answer) (q : IssuerInquiry) (c : PaymentServiceAgreements.Context) : Guard := .all [
  q.actual c,
  .check "Die Antwort gehört exakt zur Anfrage dieses Kartenausgebers"
    (a.scope == q.scope && a.inquiry == q.id && a.issuer == q.cardIssuer && !a.given.name.isEmpty),
  a.given.observed c.contract.asOf "Kapazitätsantwort auf das Ersuchen wurde tatsächlich erteilt" [infoSource],
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider,a.given],
  ordered q.arrivedAtAccountProvider a.given a.afterInquiryAtSharedMark
    "Antwort des Kontoführers folgt dem konkret zugeordneten Ersuchen" infoSource,
  fact infoSource "Belegte Antwort ist für genau diese Kartenanfrage erteilt" a.legallyTheResponseToThisExactInquiry]

structure PayerDemand where
  scope : Reference
  inquiry : String
  account : String
  payer : String
  addressedTo : String
  actualRequest : Occurrence
  sameMomentAfterInquiry : Evidence := .unknown
  asksForIssuerIdentification : Evidence := .unknown
  asksForAnswer : Evidence := .unknown
  deriving Repr

def PayerDemand.bound (p : PayerDemand) (q : IssuerInquiry) (c : PaymentServiceAgreements.Context) : Guard := .all [
  q.actual c,
  .check "Genau dieser Zahler ersucht seinen Kontoführer um Mitteilung für das konkret bezeichnete Ersuchen"
    (p.scope == q.scope && p.inquiry == q.id && p.account == q.account.id && p.payer == c.scope.user &&
      p.addressedTo == c.scope.serviceProvider && !p.actualRequest.name.isEmpty),
  p.actualRequest.observed c.contract.asOf "Verlangen des Zahlers geht beim konkreten Kontoführer ein" [infoSource],
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider,p.actualRequest],
  ordered q.arrivedAtAccountProvider p.actualRequest p.sameMomentAfterInquiry
    "Verlangen des Zahlers bezieht sich auf ein bereits tatsächlich eingegangenes Ersuchen" infoSource]

def PayerDemand.issuerIdentityOwed (p : PayerDemand) (q : IssuerInquiry) (c : PaymentServiceAgreements.Context) : Guard := .all [
  p.bound q c,
  fact infoSource "Zahler verlangt genau die Identifizierungsdaten dieses ersuchenden Kartenausgebers" p.asksForIssuerIdentification]

def PayerDemand.givenResponseOwed (p : PayerDemand) (q : IssuerInquiry) (c : PaymentServiceAgreements.Context) (a : Answer) : Guard := .all [
  p.bound q c,a.belongs q c,
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider,p.actualRequest,a.given],
  fact infoSource "Zahler verlangt gerade die auf das bezeichnete Ersuchen erteilte Antwort" p.asksForAnswer]

structure Disclosure where
  scope : Reference
  inquiry : String
  sourceProvider : String
  recipient : String
  delivered : Occurrence
  exactIssuerWasIdentified : Evidence := .unknown
  actualAnswerValueGiven : AnswerValue
  earlierPayerDemandAtSharedMark : Evidence := .unknown
  afterAnswerAtSharedMark : Evidence := .unknown
  deriving Repr

def Disclosure.belongs (d : Disclosure) (p : PayerDemand) (q : IssuerInquiry)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  .check "Mitteilung stammt vom zuständigen Kontoführer und betrifft dasselbe Ersuchen des zuständigen Nutzers"
    (d.scope == q.scope && d.inquiry == q.id && d.sourceProvider == p.addressedTo && d.recipient == p.payer &&
      !d.delivered.name.isEmpty),
  d.delivered.observed c.contract.asOf "Tatsächliche Auskunft hat den Zahler erreicht" [infoSource],
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider,p.actualRequest,d.delivered],
  ordered p.actualRequest d.delivered d.earlierPayerDemandAtSharedMark
    "Tatsächlich bereitgestellte Auskunft folgt auf das Verlangen des Zahlers" infoSource]

def Disclosure.suppliedIdentity (d : Disclosure) (p : PayerDemand) (q : IssuerInquiry)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  p.issuerIdentityOwed q c,d.belongs p q c,
  fact infoSource "Tatsächliche Auskunft weist die Identifizierungsdaten genau des ersuchenden Kartenausgebers aus"
    d.exactIssuerWasIdentified]

def Disclosure.suppliedAnswer (d : Disclosure) (p : PayerDemand) (q : IssuerInquiry)
    (c : PaymentServiceAgreements.Context) (a : Answer) : Guard := .all [
  p.givenResponseOwed q c a,d.belongs p q c,
  chronology infoSource [c.contract.concluded,q.arrivedAtAccountProvider,p.actualRequest,a.given,d.delivered],
  ordered a.given d.delivered d.afterAnswerAtSharedMark
    "Tatsächlich erteilte Antwort liegt bei ihrer Weitergabe an den Zahler bereits vor" infoSource,
  if a.value.known.established && d.actualAnswerValueGiven.known.established then
    .check "Dem Zahler wird die wirklich erteilte Ja- oder Nein-Antwort mitgeteilt" (d.actualAnswerValueGiven == a.value)
  else .all [a.value.known,d.actualAnswerValueGiven.known]]

end GermanLegalLean.BGB.PaymentCardAvailabilityInformation
