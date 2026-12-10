import GermanLegalLean.Statutes.BGB.PackageTravelInformationContents
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.PackageTravelChangeEvidence

open PackageTravelContracts (Trip fact gap)
open LinkedOnlineTravel (PackageBasis evidenceTimeline)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PackageTravelInformationContents (DurableDelivery)

structure LinkedTerms where
  contract : String := ""
  conclusionOfTheCombinedContract : Datum Occurrence := .unknown
  conclusionLegallyDeterminedForThisPackage : Evidence := .unknown
  agreedTotalPrice : Datum Nat := .unknown
  totalPriceLegallyAttributedToThisPackage : Evidence := .unknown
  deriving Repr

structure Booking where
  basis : PackageBasis
  linkedTerms : LinkedTerms := {}
  deriving Repr

def Booking.applies (b : Booking) (t : Trip) : Guard := b.basis.applies t
def Booking.contractId (b : Booking) : String := b.basis.contractId
def Booking.organiser (b : Booking) : String := b.basis.organiser

def Booking.withConclusion (b : Booking) (t : Trip) (source : String)
    (applyAt : Occurrence → Guard) : Guard :=
  match b.basis with
  | .ordinary c _ _ => .all [b.applies t,applyAt c.concluded]
  | .linked p _ =>
    .all [b.applies t,
      .check "Bezugsvertrag ist die gesetzlich verbundene Buchung" (b.linkedTerms.contract == b.contractId),
      fact source "Abschlusszeitpunkt ist für den gesetzlich verbundenen Pauschalreisevertrag rechtlich festgestellt"
        b.linkedTerms.conclusionLegallyDeterminedForThisPackage,
      b.linkedTerms.conclusionOfTheCombinedContract.checked "Abschlussereignis der gesetzlichen Verbindung" [source]
        fun concluded => .all [
          .check "Abschlussereignis ist identifiziert" !concluded.name.isEmpty,
          concluded.observed t.asOf "Abschluss der gesetzlich verbundenen Buchung" [source],
          .check "Der verbundene Vertrag beginnt nicht vor der ersten Buchung"
            (p.first.contract.concluded.atTime ≤ concluded.atTime),
          .any (p.followUps.map fun follow => .all [
            follow.qualifies p.first t,
            .check "Ein qualifizierter Vertrag über eine weitere Reiseleistungsart ist bis dahin geschlossen"
              (follow.contract.concluded.atTime ≤ concluded.atTime)]),
          evidenceTimeline (concluded :: p.first.events ++ p.followUps.flatMap LinkedOnlineTravel.FollowUp.events) source,
          applyAt concluded]]

def Booking.withPrice (b : Booking) (t : Trip) (source : String) (test : Nat → Guard) : Guard :=
  match b.basis with
  | .ordinary c _ _ => .all [b.applies t,
      fact source "Der ursprüngliche Preis für denselben Vertrag wurde vereinbart" c.priceWasAgreed,
      c.price.checked "Ursprünglich vereinbarter Reisepreis in Cent" [source] test]
  | .linked _ _ => .all [b.applies t,
      .check "Gesamtpreis ist demselben verbundenen Pauschalreisevertrag zugeordnet" (b.linkedTerms.contract == b.contractId),
      fact source "Der vereinbarte Reisepreis umfasst genau die rechtlich verbundenen Reiseleistungen"
        b.linkedTerms.totalPriceLegallyAttributedToThisPackage,
      b.linkedTerms.agreedTotalPrice.checked "Vereinbarter Gesamtpreis der verbundenen Reiseleistungen in Cent" [source] test]

def Booking.priceValue (b : Booking) : Option Nat :=
  match b.basis with
  | .ordinary c _ _ => c.price.value?
  | .linked _ _ => b.linkedTerms.agreedTotalPrice.value?

structure Schedule where
  contract : String
  begins : Datum Tick
  twentyDayBoundary : Datum Tick := .unknown
  boundaryLegallyDeterminedForThisStart : Evidence := .unknown
  deriving Repr

def Schedule.withStart (s : Schedule) (b : Booking) (source : String) (test : Tick → Guard) : Guard := .all [
  .check "Reisebeginn betrifft denselben Vertrag" (s.contract == b.contractId),
  s.begins.checked "Maßgeblicher Reisebeginn ist für den Vertrag festgestellt" [source] test]

def Schedule.beforeStart (s : Schedule) (b : Booking) (source : String) (when : Tick) : Guard :=
  s.withStart b source fun start => .check "Maßgeblicher Vorgang liegt vor Reisebeginn" (when < start)

def Schedule.noLaterThanStart (s : Schedule) (b : Booking) (source : String) (when : Tick) : Guard :=
  s.withStart b source fun start => .check "Maßgeblicher Vorgang liegt spätestens bei Reisebeginn" (when ≤ start)

def Schedule.twentyDayLimit (s : Schedule) (b : Booking) (source : String) (when : Tick) : Guard :=
  s.withStart b source fun start => .all [
    .check "Maßgeblicher Vorgang liegt vor Reisebeginn" (when < start),
    fact source "Die gesetzliche Zwanzigtagesgrenze wurde für genau diesen Reisebeginn bestimmt"
      s.boundaryLegallyDeterminedForThisStart,
    s.twentyDayBoundary.checked "Letzter rechtlich zulässiger Zeitpunkt zwanzig Tage vor Reisebeginn" [source] fun endAt =>
      if endAt ≥ start then fact source "Zwanzigtagesgrenze widerspricht dem zugeordneten Reisebeginn" .disputed
      else .check "Maßgeblicher Vorgang liegt spätestens an der Zwanzigtagesgrenze" (when ≤ endAt)]

def orderedAfter (source caption : String) (first later : Occurrence)
    (laterIfSameMark : Evidence := .unknown) : Guard :=
  if first.name == later.name then fact source (caption ++ ". Zwei Ereignisrollen teilen eine Kennung.") .disputed
  else if first.atTime == later.atTime then fact source (caption ++ ". Reihenfolge bei derselben Zeitmarke.") laterIfSameMark
  else .check caption (first.atTime < later.atTime)

structure Declaration where
  contract : String
  sender : String
  recipient : String
  issued : Occurrence
  access : Option Access
  legallyAttributedToSender : Evidence := .unknown
  deriving Repr

def Declaration.delivered (d : Declaration) (b : Booking) (t : Trip) (fromParty toParty source : String) :
    Guard × Option Tick :=
  let (received, receivedAt) := Access.recorded d.access d.issued.name toParty t.asOf source
  let stamp := match d.access with
    | some (.assessed external) =>
      if external.declaration == d.issued.name && external.addressee == toParty then some external.stamp else none
    | some (.fromReceipt original) => original.toStamp? d.issued.name toParty
    | none => none
  let timing := match stamp with
    | some legal =>
      if legal.madeAt != d.issued.atTime then
        fact source "Erklärungsereignis und Zugangsbeleg nennen unterschiedliche Abgabezeitpunkte" .disputed
      else .top
    | none => .top
  let established := Guard.all [
    b.applies t,
    .check "Konkrete Erklärung trifft denselben Vertrag und bezeichnet Sender und Empfänger korrekt"
      (d.contract == b.contractId && d.sender == fromParty && d.recipient == toParty && !d.issued.name.isEmpty),
    d.issued.observed t.asOf "Die konkrete Erklärung wurde abgegeben" [source],
    fact source "Die Erklärung ist dieser Person im konkreten Vertrag rechtlich zurechenbar" d.legallyAttributedToSender,
    received,timing]
  (established,if established.established then receivedAt else none)

def Declaration.withReceipt (d : Declaration) (b : Booking) (t : Trip) (sender recipient source : String)
    (atReceipt : Tick → Guard) : Guard :=
  let (delivered,receivedAt) := d.delivered b t sender recipient source
  .all [delivered, match receivedAt with
    | some time => atReceipt time
    | none => gap source "Vorgang ist dem Zeitpunkt des wirksamen Zugangs zugeordnet"]

structure Notice where
  declaration : Declaration
  medium : DurableDelivery
  clear : Evidence := .unknown
  understandable : Evidence := .unknown
  prominent : Evidence := .unknown
  deriving Repr

def Notice.readable (n : Notice) (source : String) : Guard := .all [
  n.medium.medium source,
  fact source "Information ist klar erteilt" n.clear,
  fact source "Information ist verständlich erteilt" n.understandable]

def Notice.highlighted (n : Notice) (source : String) : Guard := .all [
  n.readable source,
  fact source "Information ist hervorgehoben" n.prominent]

end GermanLegalLean.BGB.PackageTravelChangeEvidence
