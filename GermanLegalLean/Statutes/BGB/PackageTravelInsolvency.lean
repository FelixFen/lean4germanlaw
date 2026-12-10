import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.PackageTravelInsolvency

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking orderedAfter)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev refundSource := "bgb.651r.1.1.organiser-must-guarantee-refund-of-paid-travel-price"
abbrev cancelledSource := "bgb.651r.1.1.1.travel-services-fall-through-in-insolvency"
abbrev vendorSource := "bgb.651r.1.1.2.traveller-pays-unpaid-providers-for-rendered-services"
abbrev returnSource := "bgb.651r.1.2.agreed-return-and-accommodation-until-return"
abbrev equivalentSource := "bgb.651r.1.3.opened-insolvency-or-dismissal-for-insufficient-assets"
abbrev fundSource := "bgb.651r.2.1.authorised-fund-from-november-2021"
abbrev smallOrganiserSource := "bgb.651r.2.2.alternatives-for-turnover-under-ten-million-euros"
abbrev insuranceSource := "bgb.651r.2.2.1.insurance-by-authorised-insurer"
abbrev bankSource := "bgb.651r.2.2.2.payment-promise-by-authorised-bank"
abbrev placesSource := "bgb.651r.2.3.independent-of-residence-departure-and-contract-location"

abbrev tenMillionEuroCents : Nat := 1_000_000_000
abbrev threeMillionEuroCents : Nat := 300_000_000
abbrev oneMillionEuroCents : Nat := 100_000_000

inductive Commencement where
  | statutoryDate (noLegalPostponement : Evidence)
  | laterDate (date : Moment) (confirmedLegalOrderUnderRsg23 : Evidence)
  | unknown | disputed
  deriving Repr

def Commencement.currentOn (c : Commencement) (concluded : Tick) (source : String) : Guard :=
  let statutory : Moment := ⟨date("2021-11-01"),0⟩
  let latest : Moment := ⟨date("2022-02-01"),0⟩
  match statutory.tick?, latest.tick? with
  | some start,some last =>
    if concluded < start then fact source "Abschluss unter altem § 651r. Art. 229 § 56 EGBGB verlangt eine getrennte Fassung." .no
    else match c with
      | .statutoryDate unshifted =>
        if last ≤ concluded then .top
        else fact source "Die Umstellung zum 1. November 2021 ist für diesen Randzeitraum rechtlich als unverändert belegt" unshifted
      | .laterDate replacement confirmed =>
        match replacement.tick? with
        | some date =>
          if date ≤ start || last < date then
            fact source "Angegebene Verschiebung liegt außerhalb der Ermächtigung in § 23 Abs. 4 RSG" .disputed
          else if last ≤ concluded then .top
          else .all [fact source "Die bezeichnete spätere Umstellung beruht auf einer wirksamen Verordnung nach § 23 Abs. 4 RSG" confirmed,
            .check "Der Reisepauschalvertrag wurde unter der Neuregelung geschlossen" (date ≤ concluded)]
        | none => gap source "Rechtlich maßgebliches kalendarisches Datum der behaupteten Verschiebung"
      | .unknown =>
        if last ≤ concluded then .top
        else gap source "Zeitliche Anwendbarkeit im engen Umstellungszeitraum nach Art. 229 § 56 EGBGB und § 23 Abs. 4 RSG"
      | .disputed =>
        if last ≤ concluded then .top else fact source "Umstellungstag ist streitig" .disputed
  | _,_ => gap source "Ausgabedatum der einschlägigen Versicherungsregelung"

structure Context where
  booking : Booking
  trip : Trip
  commencement : Commencement := .unknown
  deriving Repr

def Context.current (c : Context) (source : String) : Guard :=
  c.booking.withConclusion c.trip source (fun concluded => c.commencement.currentOn concluded.atTime source)

structure Exposure where
  contract : String
  obligationToProtectPaidPriceIsRelevant : Evidence := .unknown
  deriving Repr

def Exposure.mustProtect (e : Exposure) (c : Context) : Guard := .all [
  c.current refundSource,
  .check "Zu sicherndes Zahlungsrisiko betrifft genau diesen Pauschalreisevertrag" (e.contract == c.booking.contractId),
  fact refundSource "Die Buchung birgt ein für die Erstattung des gezahlten Reisepreises einschlägiges Zahlungsrisiko"
    e.obligationToProtectPaidPriceIsRelevant]

inductive InsolvencyKind where
  | unableToPay | proceedingOpened | dismissedForInsufficientAssets | applicationOnly | other | unknown | disputed
  deriving Repr

def InsolvencyKind.qualifies : InsolvencyKind → Guard
  | .unableToPay => fact refundSource "Zahlungsunfähigkeit des Veranstalters liegt vor" .yes
  | .proceedingOpened => fact equivalentSource "Insolvenzverfahren über Vermögen des Veranstalters ist eröffnet" .yes
  | .dismissedForInsufficientAssets => fact equivalentSource "Eröffnungsantrag mangels Masse abgewiesen" .yes
  | .applicationOnly => fact equivalentSource "Ein Antrag ist gestellt, eine qualifizierende Zahlungsunfähigkeit, Eröffnung oder Abweisung ist für diesen Befund ausdrücklich ausgeschlossen" .no
  | .other => fact equivalentSource "Bezeichneter Vorgang ist ein gleichstehender Insolvenzfall" .no
  | .unknown => gap equivalentSource "Zahlungsunfähigkeit, Verfahrenseröffnung oder Abweisung mangels Masse"
  | .disputed => fact equivalentSource "Einordnung als Insolvenzereignis ist streitig" .disputed

structure Insolvency where
  contract : String
  organiser : String
  event : Occurrence
  kind : InsolvencyKind
  legallyEstablishedForThisOrganiser : Evidence := .unknown
  deriving Repr

def Insolvency.recognised (i : Insolvency) (c : Context) : Guard := .all [
  c.current equivalentSource,
  .check "Zahlungsunfähigkeit oder Verfahren betrifft genau den Veranstalter dieser Reise"
    (i.contract == c.booking.contractId && i.organiser == c.booking.organiser && !i.event.name.isEmpty),
  i.event.observed c.trip.asOf "Zeitlich festgestelltes Insolvenzereignis" [equivalentSource],
  fact equivalentSource "Der konkret bezeichnete Insolvenztatbestand ist für diesen Veranstalter rechtlich festgestellt"
    i.legallyEstablishedForThisOrganiser,
  i.kind.qualifies]

structure PaidPrice where
  contract : String
  traveller : String
  portion : String
  payment : Occurrence
  amountCents : Datum Nat
  paidTravelPriceOfThisPortion : Evidence := .unknown
  deriving Repr

def PaidPrice.eligible (p : PaidPrice) (c : Context) : Guard := .all [
  .check "Zahlung des Reisepreises ist demselben Vertrag, dem Reisenden und einem genauen Leistungsteil zugeordnet"
    (p.contract == c.booking.contractId && p.traveller == c.trip.traveller && !p.portion.isEmpty && !p.payment.name.isEmpty),
  p.payment.observed c.trip.asOf "Der Reisepreisanteil wurde tatsächlich gezahlt" [refundSource],
  fact refundSource "Die Zahlung betrifft gerade den zu erstattenden Preisanteil dieser Pauschalreise" p.paidTravelPriceOfThisPortion,
  p.amountCents.checked "Tatsächlich gezahlter Reisepreis für genau diesen Teil" [refundSource] (fun amount => .check "Gezahlter Betrag ist positiv" (0 < amount))]

structure LostService where
  contract : String
  portion : String
  service : String
  failure : Occurrence
  failureFallsWithinTheRelevantInsolvencyCover : Evidence := .unknown
  deriving Repr

def LostService.covered (l : LostService) (p : PaidPrice) (i : Insolvency) (c : Context) : Guard := .all [
  .check "Der Ausfall betrifft genau die Reiseleistung des geprüften Preisanteils"
    (l.contract == c.booking.contractId && l.portion == p.portion && !l.service.isEmpty && !l.failure.name.isEmpty),
  l.failure.observed c.trip.asOf "Ausfall der bezeichneten Reiseleistung" [cancelledSource],
  LinkedOnlineTravel.evidenceTimeline [i.event,l.failure,p.payment] cancelledSource,
  fact cancelledSource "Dieser Ausfall fällt unter die Sicherung im bezeichneten Insolvenzfall"
    l.failureFallsWithinTheRelevantInsolvencyCover]

structure ProviderPayment where
  contract : String
  portion : String
  service : String
  provider : String
  traveller : String
  renderedService : Occurrence
  demand : Occurrence
  payment : Occurrence
  paymentOnDemandAtSameTime : Evidence := .unknown
  providerLegallyUnpaidForThisExactService : Evidence := .unknown
  demandIsForTheRenderedServiceInThisInsolvency : Evidence := .unknown
  travellerRespondedByPayingThisDemand : Evidence := .unknown
  amountCents : Datum Nat
  deriving Repr

def ProviderPayment.covered (q : ProviderPayment) (p : PaidPrice) (i : Insolvency) (c : Context) : Guard := .all [
  .check "Leistungserbringer, Reisender und Zahlungsaufforderung sind dem konkreten Preisanteil zugeordnet"
    (q.contract == c.booking.contractId && q.portion == p.portion && q.traveller == c.trip.traveller &&
      !q.provider.isEmpty && !q.service.isEmpty && !q.renderedService.name.isEmpty && !q.demand.name.isEmpty && !q.payment.name.isEmpty),
  q.renderedService.observed c.trip.asOf "Die verlangte Reiseleistung ist tatsächlich erbracht" [vendorSource],
  q.demand.observed c.trip.asOf "Leistungserbringer hat vom Reisenden Zahlung für die erbrachte Leistung verlangt" [vendorSource],
  q.payment.observed c.trip.asOf "Reisender ist der Aufforderung mit einer Zahlung tatsächlich nachgekommen" [vendorSource],
  LinkedOnlineTravel.evidenceTimeline [q.renderedService,q.demand,q.payment,p.payment,i.event] vendorSource,
  .check "Die Leistung war spätestens bei Zahlung auf die Aufforderung tatsächlich erbracht"
    (q.renderedService.atTime ≤ q.payment.atTime),
  orderedAfter vendorSource "Zahlung erfolgt auf die bezeichnete Aufforderung" q.demand q.payment q.paymentOnDemandAtSameTime,
  fact vendorSource "Die Entgeltforderung dieses Leistungserbringers für diese Leistung wurde vom insolventen Veranstalter nicht erfüllt"
    q.providerLegallyUnpaidForThisExactService,
  fact vendorSource "Die Aufforderung betrifft dieselbe erbrachte Leistung in diesem Insolvenzfall" q.demandIsForTheRenderedServiceInThisInsolvency,
  fact vendorSource "Die eigene Zahlung des Reisenden erfolgte gerade auf diese konkrete Aufforderung" q.travellerRespondedByPayingThisDemand,
  q.amountCents.checked "Tatsächlich auf die Aufforderung gezahlter Betrag" [vendorSource] (fun paid => .check "Positiver Zahlungsbetrag" (0 < paid))]

inductive RefundBasis where
  | failedService (lost : LostService)
  | compliedWithProvider (paid : ProviderPayment)
  deriving Repr

def RefundBasis.covered (r : RefundBasis) (p : PaidPrice) (i : Insolvency) (c : Context) : Guard :=
  match r with
  | .failedService lost => lost.covered p i c
  | .compliedWithProvider paid => paid.covered p i c

def RefundBasis.withinRepeatedPayment (r : RefundBasis) (amount : Nat) : Guard :=
  match r with
  | .failedService _ => .top
  | .compliedWithProvider paid =>
    paid.amountCents.checked "Tatsächlich auf die Aufforderung des unbezahlten Leistungserbringers geleisteter Betrag"
      [vendorSource] fun repeated =>
        if repeated < amount then
          fact vendorSource "Der für erneute Zahlung angesetzte Erstattungsanteil übersteigt die tatsächliche Nachzahlung" .disputed
        else .top

structure Refund where
  id : String
  price : PaidPrice
  basis : RefundBasis
  legallyCoveredShareCents : Datum Nat
  scopeAndAmountLegallyAllocated : Evidence := .unknown
  deriving Repr

def Refund.due (r : Refund) (i : Insolvency) (c : Context) : Guard := .all [
  i.recognised c,r.price.eligible c,r.basis.covered r.price i c,
  .check "Zu erstattender Teil ist bezeichnet" !r.id.isEmpty,
  fact refundSource "Der Erstattungsbetrag ist dem konkret gedeckten Teil in diesem Insolvenzfall rechtlich zugeordnet" r.scopeAndAmountLegallyAllocated,
  r.legallyCoveredShareCents.checked "Nur der vom Insolvenzfall betroffene Betrag" [refundSource] fun amount => .all [
    r.basis.withinRepeatedPayment amount,
    r.price.amountCents.checked "Tatsächlich gezahlter Preis für diesen Teil" [refundSource] fun paid =>
      if paid < amount then fact refundSource "Bezeichneter Erstattungsanteil übersteigt den gezahlten Preisanteil" .disputed
      else .check "Erstattungsanteil ist positiv" (0 < amount)]]

def Refund.amount (r : Refund) (i : Insolvency) (c : Context) : Option Nat :=
  if (r.due i c).established then r.legallyCoveredShareCents.value? else none

structure ReturnProtection where
  contract : String
  traveller : String
  proposedTransport : String
  transportIsInThisContract : Evidence := .unknown
  deriving Repr

def ReturnProtection.mustSecure (p : ReturnProtection) (c : Context) : Guard := .all [
  c.current returnSource,
  .check "Beförderung ist dem Reisenden und Reisevertrag zugeordnet"
    (p.contract == c.booking.contractId && p.traveller == c.trip.traveller && !p.proposedTransport.isEmpty),
  fact returnSource "Der Vertrag umfasst die Beförderung genau dieses Reisenden" p.transportIsInThisContract]

structure Turnover where
  organiser : String
  endedYear : Occurrence
  followingFrom : Datum Tick
  followingExclusiveEnd : Datum Tick
  netCoveredTurnoverCents : Datum Nat
  followingIsLegallyTheNextFinancialYear : Evidence := .unknown
  baseConformsToRsg1Number2a : Evidence := .unknown
  deriving Repr

def Turnover.below (v : Turnover) (organiser : String) (reference asOf : Tick) (threshold : Nat) (source : String) : Guard := .all [
  .check "Umsatz bezieht sich auf den richtigen Veranstalter und ein bezeichnetes beendetes Geschäftsjahr"
    (v.organiser == organiser && !v.endedYear.name.isEmpty && reference ≤ asOf),
  v.endedYear.observed asOf "Abschluss des letzten rechtlich maßgeblichen Geschäftsjahres" [source],
  fact source "Der Nettoumsatz erfasst nur die rechtlich einschlägigen Pauschalreisen nach § 1 Nr. 2 Buchst. a RSG"
    v.baseConformsToRsg1Number2a,
  fact source "Das Prüfungsdatum liegt im rechtlich darauffolgenden Geschäftsjahr des Abschlusses"
    v.followingIsLegallyTheNextFinancialYear,
  v.followingFrom.checked "Beginn des nachfolgenden Geschäftsjahres" [source] fun first =>
    v.followingExclusiveEnd.checked "Ausschließliche Endgrenze des nachfolgenden Geschäftsjahres" [source] fun last =>
      if first < v.endedYear.atTime || last ≤ first then
        fact source "Zuordnung des beendeten und folgenden Geschäftsjahres ist zeitlich widersprüchlich" .disputed
      else .check "Prüfdatum liegt innerhalb des nachgewiesenen folgenden Geschäftsjahres" (first ≤ reference && reference < last),
  v.netCoveredTurnoverCents.checked "Maßgeblicher Umsatz ohne Umsatzsteuer in Eurocent" [source]
    (fun amount => .check s!"Umsatz liegt unter {threshold} Eurocent" (amount < threshold))]

inductive ProviderKind where
  | fund (licensedUnderRsg : Evidence)
  | insurance (authorisedInTerritoryOfBgb : Evidence)
  | bank (authorisedInTerritoryOfBgb : Evidence)
  deriving Repr

def ProviderKind.authorised : ProviderKind → Guard
  | .fund authorised => fact fundSource "Reisesicherungsfonds hat die Erlaubnis nach § 12 RSG" authorised
  | .insurance authorised => fact insuranceSource "Versicherungsunternehmen darf im Geltungsbereich des BGB tätig werden" authorised
  | .bank authorised => fact bankSource "Kreditinstitut darf im Geltungsbereich des BGB tätig werden" authorised

def ProviderKind.privateInstitution : ProviderKind → Bool
  | .fund _ => false
  | .insurance _ | .bank _ => true

structure ProtectionAgreement where
  contract : String
  organiser : String
  provider : String
  id : String
  providerKind : ProviderKind
  operativeFrom : Occurrence
  ended : Datum (Option Occurrence)
  legallyInForceAtReferenceIfEndSharesTime : Evidence := .unknown
  instrumentEffectivelyEstablishesThisCover : Evidence := .unknown
  coversThePartiesAndProtectedRisks : Evidence := .unknown
  deriving Repr

def ProtectionAgreement.bound (p : ProtectionAgreement) (c : Context) (source : String) : Guard := .all [
  c.current source,
  .check "Absicherung ist demselben Veranstalter und derselben Reise mit konkretem Absicherer zugeordnet"
    (p.contract == c.booking.contractId && p.organiser == c.booking.organiser && !p.provider.isEmpty &&
      !p.id.isEmpty && !p.operativeFrom.name.isEmpty),
  p.providerKind.authorised,
  fact source "Absicherungsvertrag, Versicherung oder Zahlungsversprechen besteht rechtlich für die bezeichnete Deckung"
    p.instrumentEffectivelyEstablishesThisCover,
  fact source "Absicherung erfasst diesen Reisenden und die gesetzlich einschlägigen Risiken des konkreten Vertrags"
    p.coversThePartiesAndProtectedRisks]

def ProtectionAgreement.inForceAt (p : ProtectionAgreement) (c : Context) (reference : Tick) (source : String) : Guard := .all [
  p.bound c source,
  .check "Der geprüfte Zeitpunkt liegt bis zur Bewertung" (reference ≤ c.trip.asOf),
  p.operativeFrom.observed reference "Absicherungsverhältnis ist bei der Prüfung bereits wirksam geworden" [source],
  p.ended.checked "Festgestelltes Ende dieser Absicherung oder bestätigtes Fehlen einer Beendigung" [source] fun
    | none => .top
    | some ending =>
      if ending.name == p.operativeFrom.name || ending.atTime < p.operativeFrom.atTime then
        fact source "Beendigung und Beginn derselben Sicherheit sind zeitlich widersprüchlich" .disputed
      else .all [
        .check "Das Beendigungsereignis ist bestimmt" !ending.name.isEmpty,
        fact source "Beendigungszeitpunkt der Deckung für diesen Reisenden steht fest" ending.established,
        if ending.atTime == reference then
          fact source "Bei gleicher Zeitmarke bestand die Deckung beim konkret geprüften Ereignis noch" p.legallyInForceAtReferenceIfEndSharesTime
        else .check "Die Deckung hatte beim geprüften Ereignis noch nicht geendet" (reference < ending.atTime)]]

def ProtectionAgreement.satisfiesDomesticAt (p : ProtectionAgreement) (c : Context) (reference : Tick)
    (v : Turnover) : Guard := .all [
  p.inForceAt c reference fundSource,
  match p.providerKind with
  | .fund _ => .top
  | .insurance _ => v.below p.organiser reference c.trip.asOf tenMillionEuroCents insuranceSource
  | .bank _ => v.below p.organiser reference c.trip.asOf tenMillionEuroCents bankSource]

def placesDoNotChangeDuty (c : Context) : Guard := .all [
  c.current placesSource,
  fact placesSource "Die Pflicht zur Insolvenzsicherung gilt unabhängig vom Wohnsitz, dem Abreiseort und dem Ort des Vertragsschlusses" .yes]

end GermanLegalLean.BGB.PackageTravelInsolvency
