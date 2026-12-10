import GermanLegalLean.Statutes.BGB.PackageTravelContracts

namespace GermanLegalLean.BGB.LinkedOnlineTravel

open PackageTravelContracts (Trip Service ServiceType ServiceFile TourismException RegimeLimit Contract PackageBundle
  fact gap evidenceFrom)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev firstSource := "bgb.651c.1.online-first-contract-and-organiser-status"
abbrev otherServiceSource := "bgb.651c.1.1.other-travel-service-via-access-to-other-traders-booking"
abbrev dataSource := "bgb.651c.1.2.transfer-of-name-payment-data-and-email"
abbrev timeSource := "bgb.651c.1.3.further-contract-within-twenty-four-hours"
abbrev unionSource := "bgb.651c.2.1.contracts-together-form-one-package-subject-to-section-651a-four"
abbrev daySource := "bgb.651c.3.1.day-trip-exclusion-without-price-threshold"

structure ServiceContract where
  trip : String
  id : String
  traveller : String
  provider : String
  performance : Service
  concluded : Occurrence
  price : Datum Nat := .unknown
  legallyConcludedForTheSpecifiedService : Evidence := .unknown
  providerActedAsTrader : Evidence := .unknown
  deriving Repr

def ServiceContract.bound (b : ServiceContract) (t : Trip) (source : String) : Guard := .all [
  t.inScope source,
  .check "Reiseleistungsvertrag, Reisender und Leistungserbringer sind derselben Reise zugeordnet"
    (b.trip == t.id && b.traveller == t.traveller && b.provider != b.traveller &&
      !b.provider.isEmpty && !b.id.isEmpty && b.performance.trip == t.id),
  b.performance.independent t,
  .check "Vertragsschlussereignis ist eindeutig identifiziert" !b.concluded.name.isEmpty,
  b.concluded.observed t.asOf "Vertrag über diese Reiseleistung geschlossen" [source],
  fact source "Der Vertrag ist verbindlich für gerade diese bezeichnete Reiseleistung geschlossen"
    b.legallyConcludedForTheSpecifiedService]

inductive FirstWay where
  | directlyConcluded (traderIsContractingProvider : Evidence)
  | mediated (legallyMediatedTheFirstTravelContract : Evidence)
  | other | unknown | disputed
  deriving Repr

def FirstWay.qualifies (w : FirstWay) (b : ServiceContract) (trader : String) : Guard :=
  match w with
  | .directlyConcluded own => .all [
    .check "Der erste Vertrag wurde gerade mit dem verbindenden Unternehmer geschlossen" (b.provider == trader),
    fact firstSource "Der Unternehmer ist Partei des ersten Reiseleistungsvertrags" own]
  | .mediated broker => fact firstSource "Der Unternehmer hat gerade den ersten Reiseleistungsvertrag vermittelt" broker
  | .other => fact firstSource "Der Unternehmer hat den ersten Vertrag online geschlossen oder vermittelt" .no
  | .unknown => gap firstSource "Rolle des Unternehmers beim ersten Reiseleistungsvertrag"
  | .disputed => fact firstSource "Rolle des Unternehmers beim ersten Reiseleistungsvertrag ist streitig" .disputed

structure FirstBooking where
  trader : String
  bundlePartyInCommercialCapacity : Evidence := .unknown
  contract : ServiceContract
  way : FirstWay
  throughOnlineBooking : Evidence := .unknown
  confirmation : Datum Occurrence := .unknown
  confirmationRelatesToThisConclusionAndReachedTraveller : Evidence := .unknown
  deriving Repr

def FirstBooking.valid (f : FirstBooking) (t : Trip) : Guard := .all [
  f.contract.bound t firstSource,
  .check "Der organisierende Unternehmer ist bestimmt" (!f.trader.isEmpty && f.trader != t.traveller),
  fact firstSource "Der verbindende Anbieter handelt im bezeichneten Reisevorgang als Unternehmer" f.bundlePartyInCommercialCapacity,
  f.way.qualifies f.contract f.trader,
  fact firstSource "Der erste Reiseleistungsvertrag wurde über das Online-Buchungsverfahren geschlossen oder vermittelt"
    f.throughOnlineBooking]

structure AccessGrant where
  toTrader : String
  fromTrader : String
  firstContract : String
  act : Occurrence
  directlyProvidesAccessToThatTradersOnlineBooking : Evidence := .unknown
  actuallyMediatesThisFurtherContract : Evidence := .unknown
  deriving Repr

structure DataTransmission where
  sender : String
  recipient : String
  traveller : String
  firstContract : String
  act : Occurrence
  belongsToThisBooking : Evidence := .unknown
  includesName : Evidence := .unknown
  includesPaymentData : Evidence := .unknown
  includesEmailAddress : Evidence := .unknown
  deriving Repr

inductive ConfirmationReading where
  | openInterpretation
  | requiresConfirmationBeforeFurtherContract
  | appliesOnlyAnUpperBoundFromConfirmation
  deriving Repr

structure FollowUp where
  contract : ServiceContract
  grant : AccessGrant
  transfer : DataTransmission
  onlineConclusionOfTheFurtherContract : Evidence := .unknown
  earlyConfirmationReading : ConfirmationReading := .openInterpretation
  deriving Repr

def FirstBooking.events (f : FirstBooking) : List Occurrence :=
  f.contract.concluded :: f.confirmation.value?.toList

def FollowUp.events (f : FollowUp) : List Occurrence :=
  [f.contract.concluded,f.grant.act,f.transfer.act]

def evidenceTimeline (events : List Occurrence) (source : String) : Guard :=
  let observed := events.filter (fun e => e.established == .yes && !e.name.isEmpty)
  if observed.any (fun a => observed.any (fun b => a.name == b.name && a.atTime != b.atTime)) then
    fact source "Dieselbe Ereigniskennung ist positiv festgestellten Ereignissen mit verschiedenen Zeitpunkten zugeordnet" .disputed
  else .top

private def distinctTypes (a b : Service) (t : Trip) : Guard :=
  let kinds := [ServiceType.transport,.accommodation,.rental,.tourism]
  .any (kinds.flatMap fun first => (kinds.filter (· != first)).map fun second =>
    .all [a.hasType t first,b.hasType t second])

def FollowUp.linkedContract (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard := .all [
  f.valid t,b.contract.bound t otherServiceSource,
  .check "Anderer Unternehmer schließt einen anderen Vertrag über eine gesonderte Reiseleistung"
    (b.contract.provider != f.trader && b.contract.id != f.contract.id &&
      b.contract.performance.id != f.contract.performance.id),
  fact otherServiceSource "Anbieter der weiteren Leistung handelt als Unternehmer" b.contract.providerActedAsTrader,
  .check "Zugangsvermittlung verbindet dieselben Anbieter und beruht auf der ersten Buchung"
    (b.grant.toTrader == b.contract.provider && b.grant.fromTrader == f.trader &&
      b.grant.firstContract == f.contract.id && !b.grant.act.name.isEmpty),
  b.grant.act.observed t.asOf "Zugang zum Online-Buchungsverfahren des anderen Unternehmers eröffnet" [otherServiceSource],
  .check "Zugang zum weiteren Buchungsverfahren wurde spätestens bei Abschluss des weiteren Vertrags ermöglicht"
    (b.grant.act.atTime ≤ b.contract.concluded.atTime),
  fact otherServiceSource "Der erste Unternehmer ermöglicht den Zugriff auf das Online-Buchungsverfahren des anderen"
    b.grant.directlyProvidesAccessToThatTradersOnlineBooking,
  fact otherServiceSource "Der Zugriff vermittelt tatsächlich gerade den weiteren Vertrag" b.grant.actuallyMediatesThisFurtherContract,
  fact otherServiceSource "Der weitere Vertrag wurde auf diesem Online-Buchungsweg geschlossen" b.onlineConclusionOfTheFurtherContract,
  .any ([ServiceType.transport,.accommodation,.rental,.tourism].map (b.contract.performance.hasType t))]

def FollowUp.otherService (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard :=
  .all [b.linkedContract f t,distinctTypes f.contract.performance b.contract.performance t]

def FollowUp.dataForwarded (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard := .all [
  .check "Datentransfer ist dem ersten Unternehmer, dem anderen Unternehmer und derselben Reisebuchung zugeordnet"
    (b.transfer.sender == f.trader && b.transfer.recipient == b.contract.provider &&
      b.transfer.traveller == t.traveller && b.transfer.firstContract == f.contract.id && !b.transfer.act.name.isEmpty),
  b.transfer.act.observed t.asOf "Übermittlung an den anderen Unternehmer hat stattgefunden" [dataSource],
  .check "Daten wurden für und spätestens bei Abschluss der verknüpften weiteren Buchung übermittelt"
    (b.transfer.act.atTime ≤ b.contract.concluded.atTime),
  fact dataSource "Genau die Daten der buchenden Person wurden in diesem Buchungsverfahren übertragen" b.transfer.belongsToThisBooking,
  fact dataSource "Name wurde übertragen" b.transfer.includesName,
  fact dataSource "Zahlungsdaten wurden übertragen" b.transfer.includesPaymentData,
  fact dataSource "E-Mail-Adresse wurde übertragen" b.transfer.includesEmailAddress]

def FollowUp.inTime (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard :=
  f.confirmation.checked "Zugegangene Bestätigung des ersten Reiseleistungsvertrags ist zeitlich festgestellt" [timeSource] fun confirm =>
    .all [
      .check "Die Bestätigung des ersten Vertragsschlusses ist bezeichnet" !confirm.name.isEmpty,
      confirm.observed t.asOf "Buchungsbestätigung zur ersten Reiseleistung zugegangen" [timeSource],
      .check "Die Bestätigung erfolgt nach oder bei Abschluss des ersten Vertrags"
        (f.contract.concluded.atTime ≤ confirm.atTime),
      fact timeSource "Bestätigung betrifft den Abschluss gerade des ersten Reiseleistungsvertrags"
        f.confirmationRelatesToThisConclusionAndReachedTraveller,
      evidenceTimeline (f.events ++ b.events) timeSource,
      .check "Der weitere Vertrag kommt nach oder beim Abschluss des ersten Vertrags zustande"
        (f.contract.concluded.atTime ≤ b.contract.concluded.atTime),
      .check "Der weitere Vertrag kommt spätestens 24 Stunden nach Zugang der Bestätigung zustande"
        (b.contract.concluded.atTime ≤ confirm.atTime + 24 * 60 * 60),
      if confirm.atTime ≤ b.contract.concluded.atTime then .top
      else match b.earlyConfirmationReading with
      | .openInterpretation =>
        .atom ⟨"Behandlung eines Folgeabschlusses nach Erstabschluss, aber vor Zugang der Bestätigung ist auslegungsbedürftig",
          .unknown,.interpretation,[timeSource]⟩
      | .requiresConfirmationBeforeFurtherContract =>
        .assumed "Nach diesem Profil setzt das Zeitfenster den vorherigen Zugang der Bestätigung voraus"
          false [timeSource]
      | .appliesOnlyAnUpperBoundFromConfirmation =>
        .assumed "Nach diesem Profil setzt die Bestätigung nur eine Höchstgrenze und der belegte Erstabschluss reicht als Untergrenze"
          true [timeSource]]

def FollowUp.qualifies (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard :=
  .all [b.otherService f t,b.dataForwarded f t,b.inTime f t]

def FollowUp.joinsGroup (b : FollowUp) (f : FirstBooking) (t : Trip) : Guard :=
  .all [b.linkedContract f t,b.dataForwarded f t,b.inTime f t]

structure LinkedProcess where
  first : FirstBooking
  followUps : List FollowUp
  completeListOfFurtherLinkedBookings : Evidence := .unknown
  tourism : TourismException
  deriving Repr

def LinkedProcess.recordsCoherent (l : LinkedProcess) : Guard :=
  if (l.followUps.map (·.contract.id)).Nodup &&
    (l.first.contract.performance.id :: l.followUps.map (·.contract.performance.id)).Nodup then
    evidenceTimeline (l.first.events ++ l.followUps.flatMap FollowUp.events) unionSource
  else fact unionSource "Mehrere weitere Buchungen verwenden dieselbe Vertrags- oder Leistungskennung" .disputed

def LinkedProcess.asOrganiser (l : LinkedProcess) (t : Trip) : Guard := .all [
  l.first.valid t,l.recordsCoherent,
  .any (l.followUps.map (·.qualifies l.first t) ++ [
    fact otherServiceSource "Eine weitere passende verknüpfte Buchung ist in der Akte vorhanden"
      (absentEvidence l.completeListOfFurtherLinkedBookings)])]

def LinkedProcess.bundle (l : LinkedProcess) (t : Trip) : ServiceFile :=
  ⟨l.first.contract.performance :: l.followUps.map (fun f =>
    {f.contract.performance with providedForThisTrip := evidenceFrom (f.joinsGroup l.first t)}),
    l.completeListOfFurtherLinkedBookings⟩

def LinkedProcess.onePackageContract (l : LinkedProcess) (t : Trip) : Guard :=
  .all [l.asOrganiser t,.deny (l.tourism.excludes (l.bundle t) t)]

def LinkedProcess.scopeApplies (l : LinkedProcess) (x : RegimeLimit) (t : Trip) : Guard :=
  .all [l.onePackageContract t,.deny (x.excludes t .linkedOnline)]

def LinkedProcess.provedContracts (l : LinkedProcess) (t : Trip) : List ServiceContract :=
  if !(l.onePackageContract t).established then [] else
    l.first.contract :: (l.followUps.filter (fun f => (f.joinsGroup l.first t).established)).map (·.contract)

def LinkedProcess.consumerScopeKind (l : LinkedProcess) (x : RegimeLimit) (t : Trip) :
    ConsumerContractScope.Classifications :=
  {values := [(.package651c,evidenceFrom (l.scopeApplies x t))]}

inductive PackageBasis where
  | ordinary (contract : Contract) (bundle : PackageBundle) (limits : RegimeLimit)
  | linked (process : LinkedProcess) (limits : RegimeLimit)
  deriving Repr

def PackageBasis.applies (b : PackageBasis) (t : Trip) : Guard :=
  match b with
  | .ordinary c p x => c.applies p x t
  | .linked l x => l.scopeApplies x t

def PackageBasis.organiser : PackageBasis → String
  | .ordinary c _ _ => c.organiser
  | .linked l _ => l.first.trader

def PackageBasis.contractId : PackageBasis → String
  | .ordinary c _ _ => c.id
  | .linked l _ => l.first.contract.id

end GermanLegalLean.BGB.LinkedOnlineTravel
