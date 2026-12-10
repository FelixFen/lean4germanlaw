import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelUnilateralChanges

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Schedule Notice Declaration orderedAfter)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev reserveSource := "bgb.651f.1.1.1.contractual-price-reservation-and-reciprocal-decrease"
abbrev fuelSource := "bgb.651f.1.1.2a.direct-change-in-passenger-fare-due-to-energy"
abbrev chargesSource := "bgb.651f.1.1.2b.direct-change-in-taxes-and-charges"
abbrev exchangeSource := "bgb.651f.1.1.2c.direct-change-in-exchange-rate"
abbrev priceNoticeSource := "bgb.651f.1.2.durable-notice-of-reasons-and-calculation"
abbrev priceTimingSource := "bgb.651f.1.3.only-valid-with-notice-at-least-twenty-days-before-start"
abbrev otherSource := "bgb.651f.2.1.only-reserved-and-insignificant-other-changes"
abbrev otherNoticeSource := "bgb.651f.2.2.clear-highlighted-durable-notice-for-other-change"
abbrev otherTimingSource := "bgb.651f.2.3.other-change-must-be-declared-before-start"
abbrev termsSource := "bgb.651f.3.1.standard-terms-exception-for-two-specific-controls"
abbrev decreaseSource := "bgb.651f.4.1.traveller-can-demand-decrease-to-extent-of-lower-costs"
abbrev excessSource := "bgb.651f.4.2.organiser-must-repay-overpayment"
abbrev expenseSource := "bgb.651f.4.3.actual-administration-expenses-may-be-deducted"
abbrev proofSource := "bgb.651f.4.4.organiser-must-prove-administration-expenses-on-request"
abbrev eightPercentSource := "bgb.651g.1.1.no-unilateral-increase-over-eight-percent"

structure Reservations where
  contract : String
  priceIncreaseProvided : Evidence := .unknown
  expresslyMentionsDutyToReducePrice : Evidence := .unknown
  calculationForPriceAdjustmentsProvided : Evidence := .unknown
  nonPriceChangeProvided : Evidence := .unknown
  deriving Repr

def Reservations.priceRaise (r : Reservations) (b : Booking) (t : Trip) : Guard := .all [
  b.applies t,
  .check "Der Preiserhöhungsvorbehalt gehört zum geprüften Vertrag" (r.contract == b.contractId),
  fact reserveSource "Der Vertrag sieht die Möglichkeit einer Erhöhung des Reisepreises vor" r.priceIncreaseProvided,
  fact reserveSource "Der Vertrag weist ausdrücklich auf die Pflicht zur Senkung des Reisepreises hin"
    r.expresslyMentionsDutyToReducePrice,
  fact reserveSource "Der Vertrag gibt die Berechnung der Änderung des Reisepreises an"
    r.calculationForPriceAdjustmentsProvided]

def Reservations.otherChange (r : Reservations) (b : Booking) (t : Trip) : Guard := .all [
  b.applies t,
  .check "Der Änderungsvorbehalt gehört zum geprüften Vertrag" (r.contract == b.contractId),
  fact otherSource "Die Änderung dieser Vertragsbedingung ist im Vertrag vorgesehen" r.nonPriceChangeProvided]

inductive ReservedSubject where
  | price | other
  deriving Repr

inductive TermsTest where
  | modificationOfPromisedPerformance308No4
  | shortTermPriceIncrease309No1
  | other
  deriving Repr

def Reservations.excludesTest (r : Reservations) (b : Booking) (t : Trip) (subject : ReservedSubject)
    (usesPreformulatedContractTerms : Evidence) : TermsTest → Guard
  | .other => fact termsSource "Dieser Kontrolltatbestand gehört zu den zwei in Absatz 3 ausgeschlossenen Klauselverboten" .no
  | _ => .all [match subject with
      | .price => r.priceRaise b t
      | .other => r.otherChange b t,
    fact termsSource "Der bezeichnete Änderungsvorbehalt ist in vorformulierten Vertragsbedingungen vereinbart"
      usesPreformulatedContractTerms]

inductive Movement where
  | raisesCost | lowersCost | noCostChange | unknown | disputed
  deriving BEq, Repr

inductive CostBasis where
  | passengerTransportEnergy (fareChangedBecauseOfFuelOrOtherEnergy : Evidence)
  | taxesOrOtherCharges (chargeOnAgreedTravelServices : Evidence)
  | exchangeRate (rateAppliesToThisPackage : Evidence)
  | other | unknown | disputed
  deriving Repr

def CostBasis.qualifies : CostBasis → Guard
  | .passengerTransportEnergy e =>
    fact fuelSource "Der Preis für die Personenbeförderung änderte sich aufgrund von Treibstoff oder anderen Energieträgern" e
  | .taxesOrOtherCharges e =>
    fact chargesSource "Verändert sind Steuern oder sonstige Abgaben für die vereinbarten Reiseleistungen" e
  | .exchangeRate e => fact exchangeSource "Ein für die betreffende Pauschalreise geltender Wechselkurs änderte sich" e
  | .other => fact reserveSource "Kostenursache fällt in eine der gesetzlichen Kategorien" .no
  | .unknown => gap reserveSource "Gesetzliche Kategorie der Kostenänderung"
  | .disputed => fact reserveSource "Gesetzliche Kategorie der Kostenänderung ist streitig" .disputed

structure CostChange where
  contract : String
  occurrence : Occurrence
  cause : CostBasis
  direction : Movement
  directlyChangesIdentifiedOrganiserCosts : Evidence := .unknown
  afterConclusionIfSameMark : Evidence := .unknown
  deriving Repr

def CostChange.toward (c : CostChange) (b : Booking) (t : Trip) (desired : Movement) (source : String) : Guard :=
  .all [
    .check "Kostenereignis betrifft genau diesen Vertrag und ist eindeutig bezeichnet"
      (c.contract == b.contractId && !c.occurrence.name.isEmpty),
    c.occurrence.observed t.asOf "Zugeordnetes Kostenereignis" [source],
    b.withConclusion t source (fun first => orderedAfter source "Kostenänderung tritt nach Vertragsschluss ein"
      first c.occurrence c.afterConclusionIfSameMark),
    c.cause.qualifies,
    fact source "Die Kosten des Reiseveranstalters ändern sich aufgrund der angegebenen Ursache unmittelbar"
      c.directlyChangesIdentifiedOrganiserCosts,
    match c.direction with
    | .unknown => gap source "Richtung der Kostenänderung des Reiseveranstalters"
    | .disputed => fact source "Richtung der Kostenänderung ist streitig" .disputed
    | direction => .check "Die Kostenänderung weist die für die Rechtsfolge geforderte Richtung auf" (direction == desired)]

structure PriceIncrease where
  reservations : Reservations
  costChange : CostChange
  cents : Datum Nat
  followsDirectlyUnderTheDisclosedCalculation : Evidence := .unknown
  deriving Repr

def PriceIncrease.justified (i : PriceIncrease) (b : Booking) (t : Trip) : Guard := .all [
  i.reservations.priceRaise b t,
  i.costChange.toward b t .raisesCost reserveSource,
  i.cents.checked "Erhöhungsbetrag in Cent" [reserveSource] (fun cents => .check "Der Erhöhungsbetrag ist positiv" (0 < cents)),
  fact reserveSource "Der konkrete Erhöhungsbetrag folgt unmittelbar aus dem belegten Kostengrund und der Vertragsberechnung"
    i.followsDirectlyUnderTheDisclosedCalculation]

def exceedsEightPercent (base addition : Nat) : Bool := decide (8 * base < 100 * addition)

def PriceIncrease.overEight (i : PriceIncrease) (b : Booking) (t : Trip) : Guard :=
  b.withPrice t eightPercentSource fun base =>
    i.cents.checked "Konkrete Erhöhung in Cent" [eightPercentSource] fun amount =>
      if base == 0 then gap eightPercentSource "Prozentbezug bei einem ursprünglichen Preis ohne positiven Grundbetrag"
      else .check "Der geforderte Erhöhungsbetrag übersteigt exakt acht Prozent" (exceedsEightPercent base amount)

structure PriceNotice where
  notice : Notice
  aboutCostEvent : String
  statesChange : Evidence := .unknown
  statesReasons : Evidence := .unknown
  statesCalculation : Evidence := .unknown
  announcedCents : Datum Nat := .unknown
  deriving Repr

def PriceNotice.contentFor (n : PriceNotice) (i : PriceIncrease) : Guard := .all [
  n.notice.readable priceNoticeSource,
  .check "Mitteilung und Begründung sind genau diesem Kostenereignis zugeordnet"
    (n.aboutCostEvent == i.costChange.occurrence.name && !n.aboutCostEvent.isEmpty &&
      n.notice.declaration.issued.name != n.aboutCostEvent),
  fact priceNoticeSource "Die Mitteilung nennt die konkrete Preiserhöhung" n.statesChange,
  fact priceNoticeSource "Die Mitteilung nennt die Gründe für die Preiserhöhung" n.statesReasons,
  fact priceNoticeSource "Die Mitteilung enthält die Berechnung der Preiserhöhung" n.statesCalculation,
  n.announcedCents.checked "Bezeichneter Erhöhungsbetrag in der Mitteilung" [priceNoticeSource] fun announced =>
    i.cents.checked "Der gesetzlich begründete Erhöhungsbetrag" [reserveSource] fun supported =>
      .check "Mitgeteilter Betrag ist derselbe wie der geltend gemachte begründete Betrag" (announced == supported)]

def PriceNotice.effective (n : PriceNotice) (i : PriceIncrease) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  i.justified b t,
  .deny (i.overEight b t),
  n.contentFor i,
  .check "Der bezeichnete Kostengrund ist spätestens bei Abgabe der Erhöhung eingetreten"
    (i.costChange.occurrence.atTime ≤ n.notice.declaration.issued.atTime),
  n.notice.declaration.withReceipt b t b.organiser t.traveller priceTimingSource
    (s.twentyDayLimit b priceTimingSource)]

structure NonPriceChange where
  reservations : Reservations
  notice : Notice
  concernsOtherTerms : Evidence := .unknown
  insignificant : Evidence := .unknown
  changeStated : Evidence := .unknown
  issuedAfterConclusionAtEqualMark : Evidence := .unknown
  deriving Repr

def NonPriceChange.allowed (x : NonPriceChange) (b : Booking) (t : Trip) : Guard := .all [
  x.reservations.otherChange b t,
  fact otherSource "Geändert wird eine andere Vertragsbedingung als der Reisepreis" x.concernsOtherTerms,
  fact otherSource "Die Änderung ist nach ihrer rechtlichen Bedeutung unerheblich" x.insignificant]

def NonPriceChange.informs (x : NonPriceChange) : Guard := .all [
  x.notice.highlighted otherNoticeSource,
  fact otherNoticeSource "Die Mitteilung bezeichnet diese konkrete Änderung" x.changeStated]

def NonPriceChange.effective (x : NonPriceChange) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  x.allowed b t,x.informs,
  b.withConclusion t otherTimingSource (fun concluded =>
    orderedAfter otherTimingSource "Die einseitige Änderungsmitteilung wird nach Vertragsschluss abgegeben"
      concluded x.notice.declaration.issued x.issuedAfterConclusionAtEqualMark),
  x.notice.declaration.withReceipt b t b.organiser t.traveller otherTimingSource
    (s.beforeStart b otherTimingSource)]

structure PriceDecrease where
  reservations : Reservations
  costChange : CostChange
  decreaseCents : Datum Nat
  amountMatchesTheCausallyLowerCosts : Evidence := .unknown
  deriving Repr

def PriceDecrease.entitled (p : PriceDecrease) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  .check "Der Erhöhungsvorbehalt gehört zum selben Vertrag" (p.reservations.contract == b.contractId),
  fact decreaseSource "Der Vertrag sieht die Möglichkeit einer Erhöhung des Reisepreises vor"
    p.reservations.priceIncreaseProvided,
  p.costChange.toward b t .lowersCost decreaseSource,
  s.beforeStart b decreaseSource p.costChange.occurrence.atTime]

def PriceDecrease.boundedAmount (p : PriceDecrease) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  p.entitled b s t,
  fact decreaseSource "Die bezifferte Senkung ist auf den Umfang der belegten Kostensenkung beschränkt"
    p.amountMatchesTheCausallyLowerCosts,
  b.withPrice t decreaseSource fun original =>
    p.decreaseCents.checked "Zugeordnete Senkung in Cent" [decreaseSource] fun decrease =>
      if original < decrease then fact decreaseSource "Senkungsbetrag ist höher als der zugeordnete Reisepreis" .disputed
      else .check "Der bezifferte Senkungsbetrag ist positiv" (0 < decrease)]

structure ExcessPayment where
  contract : String
  linkedToCostEvent : String
  paidOnCurrentTravelPrice : Datum Nat
  paymentsByThisTravellerAllocatedAndUpToDate : Evidence := .unknown
  deriving Repr

def ExcessPayment.repayable (e : ExcessPayment) (p : PriceDecrease) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  .all [p.boundedAmount b s t,
    .check "Zahlungsstand gehört zu demselben Vertrag und zu dieser Preissenkung"
      (e.contract == b.contractId && e.linkedToCostEvent == p.costChange.occurrence.name),
    fact excessSource "Zahlungsstand bildet die bis zum Prüfzeitpunkt auf diesen Reisevertrag geleisteten Zahlungen ab"
      e.paymentsByThisTravellerAllocatedAndUpToDate,
    b.withPrice t excessSource fun original =>
      p.decreaseCents.checked "Senkungsbetrag" [decreaseSource] fun decrease =>
        e.paidOnCurrentTravelPrice.checked "An den Veranstalter gezahlter Reisepreis in Cent" [excessSource] fun paid =>
          .check "Zahlungen überschreiten den nach der Senkung geschuldeten Betrag" (original - decrease < paid)]

def ExcessPayment.grossCents (e : ExcessPayment) (p : PriceDecrease) (b : Booking) (s : Schedule) (t : Trip) : Option Nat := do
  if !(e.repayable p b s t).established then none else
    let original ← b.priceValue
    let decrease ← p.decreaseCents.value?
    let paid ← e.paidOnCurrentTravelPrice.value?
    return paid - (original - decrease)

structure Administration where
  contract : String
  linkedToCostEvent : String
  actualExpenses : Datum Nat
  costsActuallyIncurredAndAllocatedToThisRefund : Evidence := .unknown
  deriving Repr

def Administration.accounted (a : Administration) (e : ExcessPayment) (p : PriceDecrease) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [
  e.repayable p b s t,
  .check "Verwaltungspositionen sind genau der Erstattung dieses Mehrbetrags zugeordnet"
    (a.contract == b.contractId && a.linkedToCostEvent == e.linkedToCostEvent),
  fact expenseSource "Bezifferte Verwaltungsausgaben sind für diese Erstattung tatsächlich entstanden"
    a.costsActuallyIncurredAndAllocatedToThisRefund,
  a.actualExpenses.checked "Tatsächliche Verwaltungsausgaben für diese Erstattung" [expenseSource] (fun _ => .top)]

def Administration.netCents (a : Administration) (e : ExcessPayment) (p : PriceDecrease)
    (b : Booking) (s : Schedule) (t : Trip) : Option Nat := do
  if !(a.accounted e p b s t).established then none else
    let gross ← e.grossCents p b s t
    let expenses ← a.actualExpenses.value?
    return gross - expenses

structure ExpenseRequest where
  declaration : Declaration
  linkedToCostEvent : String
  asksForProofOfAmount : Evidence := .unknown
  deriving Repr

def ExpenseRequest.proofOwed (q : ExpenseRequest) (e : ExcessPayment) (p : PriceDecrease) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [
  e.repayable p b s t,
  .check "Verlangen betrifft die Verwaltungsausgaben gerade für diese Erstattung"
    (q.linkedToCostEvent == e.linkedToCostEvent),
  fact proofSource "Reisender verlangt den Nachweis der Höhe der Verwaltungsausgaben" q.asksForProofOfAmount,
  (q.declaration.delivered b t t.traveller b.organiser proofSource).1]

end GermanLegalLean.BGB.PackageTravelUnilateralChanges
