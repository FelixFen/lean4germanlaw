import GermanLegalLean.Statutes.BGB.LinkedTravelInstructions
import GermanLegalLean.Statutes.BGB.PackageTravelInsolvency

namespace GermanLegalLean.BGB.LinkedTravelProtection

open LinkedTravelServices (Case Route contractBound)
open LinkedTravelInstructions (PrecontractInformation)
open PackageTravelContracts (fact gap)
open LinkedOnlineTravel (ServiceContract evidenceTimeline)
open PackageTravelInsolvency (InsolvencyKind)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev coverageSource := "bgb.651w.3.1.protect-qualifying-travel-payments"
abbrev failureSource := "bgb.651w.3.1.1.travel-service-fails-in-insolvency-case"
abbrev demandSource := "bgb.651w.3.1.2.traveller-pays-unpaid-other-trader-for-delivered-service"
abbrev returnSource := "bgb.651w.3.2.own-carrier-secures-return-and-accommodation"
abbrev equivalentSource := "bgb.651w.3.3.insolvency-proceedings-and-dismissal-for-insufficient-assets"
abbrev referenceSource := "bgb.651w.3.4.corresponding-travel-security-rules"
abbrev protectionDefaultSource := "bgb.651w.4.1.extend-named-rights-after-information-or-security-breach"

inductive OutstandingService where
  | own (mediatorOwesThisService : Evidence)
  | otherProvider (providerPaymentClaimIsStillOutstanding : Evidence)
  | unknown | disputed
  deriving Repr

private def ownServiceConnection (d : ServiceContract) (r : Route) (c : Case) (source : String)
    (additionalOwnServiceAssigned : Evidence) : Guard :=
  let reported := fact source "Zusätzliche eigene Reiseleistung ist rechtlich genau dieser Vermittlung zugeordnet"
    additionalOwnServiceAssigned
  let involved := r.involves c d
  .all [r.qualified c,contractBound d c source,
    .check "Die vertragliche eigene Reiseleistung schuldet der Vermittler" (d.provider == c.mediator),
    if involved.established && additionalOwnServiceAssigned == .no then
      fact source "Eigene Leistung ist derselben Vermittlung widersprüchlich zugleich zugeordnet und entzogen" .disputed
    else .any [involved,reported]]

structure ReceivedPrice where
  contract : ServiceContract
  combination : String
  receiver : String
  bill : String
  receipt : Datum (Option Occurrence)
  priceForThisComponentCents : Datum Nat
  exactlyAllocatedToThisTravelService : Evidence := .unknown
  unpaidService : OutstandingService
  additionalOwnServiceAssigned : Evidence := .unknown
  deriving Repr

def ReceivedPrice.exposure (p : ReceivedPrice) (r : Route) (c : Case) : Guard := .all [
  .check "Zahlungsakte ordnet denselben Reisenden, den Vermittler als Empfänger und die bezeichnete Vergütungsposition zu"
    (p.combination == c.combination && p.receiver == c.mediator && !p.bill.isEmpty),
  p.receipt.checked "Tatsächlicher Empfang der konkreten Vergütung beim Vermittler oder belegtes Ausbleiben"
    [coverageSource] fun
      | none => .bottom
      | some receipt => .all [
        .check "Tatsächlicher Eingang ist bezeichnet" !receipt.name.isEmpty,
        receipt.observed c.trip.asOf "Vermittler hat die bezeichnete Zahlung des Reisenden empfangen" [coverageSource],
        evidenceTimeline [p.contract.concluded,receipt] coverageSource],
  fact coverageSource "Die empfangene Zahlung ist der genau bezeichneten Reiseleistung und dem Teilbetrag zugeordnet"
    p.exactlyAllocatedToThisTravelService,
  if p.priceForThisComponentCents.value? == some 0 then
    fact coverageSource "Die als tatsächlich gezahlt bestätigte Position ist zugleich mit null Cent ausgewiesen" .disputed
  else .top,
  match p.unpaidService with
  | .own assigned => .all [
    ownServiceConnection p.contract r c coverageSource p.additionalOwnServiceAssigned,
    fact coverageSource "Zu sichernde Leistung ist vom Vermittler selbst zu erbringen" assigned]
  | .otherProvider outstanding => .all [
    r.involves c p.contract,
    .check "Zu sichernder Anspruch steht dem konkret vermittelten anderen Anbieter zu" (p.contract.provider != c.mediator),
    fact coverageSource "Die betreffende Entgeltforderung des anderen Unternehmers ist noch zu erfüllen" outstanding]
  | .unknown => gap coverageSource "Eigene Leistungspflicht oder offene Entgeltforderung des anderen Unternehmers"
  | .disputed => fact coverageSource "Eigene Leistung und offene Entgeltforderung sind streitig" .disputed]

structure Insolvency where
  mediator : String
  combination : String
  event : Occurrence
  kind : InsolvencyKind
  deriving Repr

def Insolvency.qualifies (i : Insolvency) (c : Case) : Guard := .all [
  .check "Insolvenzbefund ist diesem Vermittler und dieser Zusammenstellung zugeordnet"
    (i.mediator == c.mediator && i.combination == c.combination && !i.event.name.isEmpty),
  i.event.observed c.trip.asOf "Zahlungsunfähigkeit oder gesetzlich gleichgestellter Vorgang" [equivalentSource],
  match i.kind with
  | .unableToPay => fact equivalentSource "Zahlungsunfähigkeit des konkreten Vermittlers ist eingetreten" .yes
  | .proceedingOpened => fact equivalentSource "Insolvenzverfahren über das Vermögen des Vermittlers ist eröffnet" .yes
  | .dismissedForInsufficientAssets => fact equivalentSource "Eröffnung ist mangels Masse abgewiesen" .yes
  | .applicationOnly | .other => .bottom
  | .unknown => gap equivalentSource "Zahlungsunfähigkeit, Eröffnung oder Abweisung mangels Masse"
  | .disputed => fact equivalentSource "Einordnung des Insolvenzvorgangs ist streitig" .disputed]

inductive LossTrigger where
  | serviceFails (loss : Occurrence) (failureOfThisPartInTheInsolvencyCase : Evidence)
      (lossUnreimbursedAtInsolvency : Evidence := .unknown)
  | fulfilsOtherDemand (otherTrader : String) (demand : Occurrence) (secondPayment : Occurrence)
      (paymentSatisfiesUnpaidClaimForPreviouslyDeliveredPart : Evidence)
      (paymentNeededBecauseOfInsolvency : Evidence)
      (actualAmountPaidCents : Datum Nat := .unknown)
  | unknown | disputed
  deriving Repr

def LossTrigger.qualifies (x : LossTrigger) (p : ReceivedPrice) (i : Insolvency) (c : Case) : Guard :=
  match x with
  | .serviceFails event related priorPosition => .all [
    .check "Bezeichneter Ausfall betrifft die bezahlte Reiseleistung" !event.name.isEmpty,
    event.observed c.trip.asOf "Tatsächlicher Ausfall des einschlägigen Leistungsteils" [failureSource],
    evidenceTimeline [event,i.event,p.contract.concluded] failureSource,
    .check "Geprüfter Ausfall liegt frühestens bei Abschluss des konkret zugeordneten Vertrags"
      (p.contract.concluded.atTime ≤ event.atTime),
    if event.atTime < i.event.atTime then
      fact failureSource "Für den bereits ausgefallenen Leistungsteil fehlt die konkrete Erstattung auch beim Insolvenzvorgang"
        priorPosition
    else .top,
    fact failureSource "Ausfall und ungedeckte Zahlung betreffen die konkret geschützte Position im Insolvenzfall" related]
  | .fulfilsOtherDemand creditor demand paid forThis defaulted _ => .all [
    .check "Zahlungsaufforderung und erfüllte Zahlung betreffen beide denselben anderen Unternehmer und seine konkrete Leistung"
      (creditor == p.contract.provider && creditor != c.mediator && !demand.name.isEmpty && !paid.name.isEmpty &&
        demand.name != paid.name),
    demand.observed c.trip.asOf "Zahlungsaufforderung des nicht befriedigten Leistungserbringers" [demandSource],
    paid.observed c.trip.asOf "Der Reisende kommt dieser Zahlungsaufforderung tatsächlich nach" [demandSource],
    p.receipt.checked "Erste Zahlung auf den Reisepreis, auf die sich die Zweitzahlung bezieht" [demandSource] fun
      | none => .bottom
      | some original => .all [
        evidenceTimeline [original,demand,paid,i.event,p.contract.concluded] demandSource,
        .check "Erstzahlung, auslösender Insolvenzvorgang und Zweitzahlung sind sachlich und zeitlich getrennt"
          (original.name != paid.name && original.atTime ≤ paid.atTime && i.event.atTime ≤ paid.atTime)],
    .check "Die Zahlungsaufforderung zur schon erbrachten Leistung folgt auf deren Vertragsschluss und liegt nicht nach der zweiten Zahlung"
      (p.contract.concluded.atTime ≤ demand.atTime && demand.atTime ≤ paid.atTime),
    fact demandSource "Beglichene Forderung betrifft den unbezahlten, bereits erbrachten Leistungsteil desselben Unternehmers"
      forThis,
    fact demandSource "Der Reisende muss die über den Vermittler zugeordnete Leistung infolge dessen Insolvenz nochmals bezahlen"
      defaulted]
  | .unknown => gap coverageSource "Ausfall der Reiseleistung oder Erfüllung der Zahlungsaufforderung eines nicht befriedigten Unternehmers"
  | .disputed => fact coverageSource "Ausfall und Insolvenzursächlichkeit sind streitig" .disputed

def ReceivedPrice.refund (p : ReceivedPrice) (r : Route) (c : Case) (i : Insolvency)
    (x : LossTrigger) : Guard × Option Nat :=
  let (payment,amount) : Guard × Option Nat := match x with
    | .fulfilsOtherDemand _ _ _ _ _ actual =>
      (actual.checked "Tatsächlich auf die zugeordnete zweite Zahlungsaufforderung geleisteter Centbetrag" [demandSource] fun
        | 0 => fact demandSource "Derselbe zweite Zahlungsvorgang ist zugleich mit dem Betrag null bestätigt" .disputed
        | _ => .top,
       do
         let received ← p.priceForThisComponentCents.value?
         let paid ← actual.value?
         return min received paid)
    | _ => (.top,p.priceForThisComponentCents.value?)
  let g := Guard.all [
    p.exposure r c,i.qualifies c,x.qualifies p i c,payment,
    p.priceForThisComponentCents.checked "Empfangener und von genau dieser Ausfall- oder Rückzahlungsposition betroffener Centbetrag"
      [coverageSource] (fun cents => .check "Empfangener Betrag der geschützten Position ist positiv" (0 < cents))]
  (g,if g.established then amount else none)

structure Carrier where
  contract : ServiceContract
  returnAsAgreed : String
  selfContractedForThisTraveller : Evidence := .unknown
  additionalOwnServiceAssigned : Evidence := .unknown
  deriving Repr

def Carrier.returnAndAccommodationOwed (p : Carrier) (r : Route) (c : Case) : Guard := .all [
  ownServiceConnection p.contract r c returnSource p.additionalOwnServiceAssigned,
  p.contract.performance.hasType c.trip .transport,
  .check "Vermittler hat den Beförderungsvertrag selbst geschlossen und die vereinbarte Rückbeförderung ist bezeichnet"
    (p.contract.provider == c.mediator && !p.returnAsAgreed.isEmpty),
  fact returnSource "Der Vermittler ist selbst vertraglich zur Beförderung des Reisenden verpflichtet"
    p.selfContractedForThisTraveller]

inductive SecurityReference where
  | fromSection651r (part : Nat)
  | protectionInOtherEeaState
  | conditionsForPaymentsAndReturn
  deriving Repr

def SecurityReference.included : SecurityReference → Bool
  | .fromSection651r n => 2 ≤ n && n ≤ 4
  | .protectionInOtherEeaState | .conditionsForPaymentsAndReturn => true

def securityCorresponds (r : Route) (c : Case) (target : SecurityReference) : Guard := .all [
  r.qualified c,
  .check "Geprüfte Teilregel liegt im sachlichen Verweis auf § 651r Abs. 2 bis 4, § 651s oder § 651t"
    target.included]

structure SecurityReview where
  combination : String
  allocatedToTheRequiredProtection : Evidence := .unknown
  correspondingProtectionProvided : Evidence := .unknown
  deriving Repr

def SecurityReview.breach (f : SecurityReview) (c : Case) (need : Guard) : Guard := .all [
  need,
  if f.combination == c.combination then .top
  else gap protectionDefaultSource "Sicherungsakte betrifft genau diese Vermittlung",
  fact protectionDefaultSource "Sicherungsakte bewertet rechtlich die ganze konkret entstandene Sicherungspflicht"
    f.allocatedToTheRequiredProtection,
  .deny (fact protectionDefaultSource "Die für genau diesen Fall erforderliche Sicherheit wurde entsprechend den verwiesenen Regeln geleistet"
    f.correspondingProtectionProvided)]

inductive BreachReferral where
  | withdrawalUnderSection312SixTwo | substitution651e | travelRights651hUntil651q
  | authorisedReceiptOfPerformanceStatements651vFour | anyOtherClaim
  deriving Repr

def BreachReferral.included : BreachReferral → Bool
  | .withdrawalUnderSection312SixTwo | .substitution651e | .travelRights651hUntil651q
  | .authorisedReceiptOfPerformanceStatements651vFour => true
  | .anyOtherClaim => false

structure Compliance where
  information : Datum (Option PrecontractInformation)
  receipts : List ReceivedPrice
  carrier : Datum (Option Carrier)
  exposuresExhaustivelyExamined : Evidence := .unknown
  security : SecurityReview
  deriving Repr

def Compliance.needSecurity (f : Compliance) (r : Route) (c : Case) : Guard :=
  .any (f.receipts.map (·.exposure r c) ++ [
    f.carrier.checked "Eigener Beförderungsvertrag dieses Vermittlers" [returnSource] fun
      | some trip => trip.returnAndAccommodationOwed r c
      | none => .bottom,
    fact coverageSource "Eine weitere sicherungsbedürftige Preisposition ist in den zugeordneten Akten festgestellt"
      (absentEvidence f.exposuresExhaustivelyExamined)])

def Compliance.informationBreach (f : Compliance) (r : Route) (c : Case) : Guard := .all [
  r.qualified c,
  .deny (f.information.checked "Tatsächliche Art.-251-Information für die entscheidende Erklärung" [protectionDefaultSource] fun
    | some notice => notice.fulfilled r c
    | none => .bottom)]

def Compliance.followOnRights (f : Compliance) (r : Route) (c : Case) (target : BreachReferral) : Guard := .all [
  r.qualified c,
  .check "Die betrachtete Vorschrift ist nach der gesetzlichen Verweisung entsprechend anwendbar" target.included,
  .any [f.informationBreach r c,f.security.breach c (f.needSecurity r c)]]

end GermanLegalLean.BGB.LinkedTravelProtection
