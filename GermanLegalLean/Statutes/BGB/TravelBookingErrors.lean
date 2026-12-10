import GermanLegalLean.Statutes.BGB.LinkedOnlineTravel
import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.TravelBookingErrors

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (orderedAfter)
open LinkedOnlineTravel (evidenceTimeline)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev claimSource := "bgb.651x.1.travel-damages-for-booking-errors"
abbrev technicalSource := "bgb.651x.1.1.technical-booking-system-error"
abbrev proceduralSource := "bgb.651x.1.2.error-during-booking-process"

inductive BookingRegime where
  | packageTravel | linkedTravelServices | neither | unknown | disputed
  deriving Repr

def BookingRegime.covered (r : BookingRegime) : Guard :=
  match r with
  | .packageTravel => fact claimSource "Der konkrete Buchungsvorgang betrifft das Pauschalreiserecht" .yes
  | .linkedTravelServices => fact claimSource "Der konkrete Buchungsvorgang betrifft verbundene Reiseleistungen" .yes
  | .neither => fact claimSource "Der Buchungsvorgang unterliegt dem gesetzlichen Reiserechtsregime dieses Untertitels" .no
  | .unknown => gap claimSource "Einschlägiges Reiserechtsregime des Buchungsvorgangs"
  | .disputed => fact claimSource "Reiserechtliche Einordnung dieser Buchung ist streitig" .disputed

structure Transaction where
  id : String
  trip : Trip
  start : Occurrence
  startedInThisBooking : Evidence := .unknown
  finish : Datum (Option Occurrence)
  regime : BookingRegime
  deriving Repr

def Transaction.bound (t : Transaction) : Guard := .all [
  t.trip.inScope claimSource,t.regime.covered,
  .check "Buchung und ihr beobachteter Beginn sind bestimmt" (!t.id.isEmpty && !t.start.name.isEmpty),
  t.start.observed t.trip.asOf "Tatsächlicher Beginn dieses Buchungsvorgangs" [claimSource],
  fact claimSource "Eröffnungsvorgang betrifft den konkret untersuchten Buchungsvorgang und Reisegegenstand"
    t.startedInThisBooking]

def Transaction.inProgress (t : Transaction) (a : Occurrence) (identifiedStage : Evidence) : Guard := .all [
  .check "Fehler ist frühestens beim Beginn des geprüften Buchungsvorgangs aufgetreten" (t.start.atTime ≤ a.atTime),
  fact proceduralSource "Das konkrete Verhalten gehört zum noch laufenden Buchungsvorgang" identifiedStage,
  match t.finish with
  | .unknown | .found none => .top
  | .disputed => fact proceduralSource "Festgestelltes Ende desselben Vorgangs ist streitig" .disputed
  | .found (some stop) => .all [
      .check "Der Abschlussmarker des Buchungsvorgangs ist bezeichnet" !stop.name.isEmpty,
      stop.observed t.trip.asOf "Tatsächliches Ende dieses Buchungsvorgangs" [proceduralSource],
      evidenceTimeline [t.start,a,stop] proceduralSource,
      if stop.atTime < t.start.atTime then
        fact proceduralSource "Festgestelltes Ende des Buchungsvorgangs liegt widersprüchlich vor seinem Anfang" .disputed
      else .check "Der Fehler ist spätestens mit dem Ende des Buchungsvorgangs aufgetreten" (a.atTime ≤ stop.atTime)]]

inductive TraderRole where
  | organiser | packageTravelAgent | linkedTravelMediator | serviceProvider | outside | unknown | disputed
  deriving Repr

def TraderRole.covered (r : TraderRole) : Guard :=
  match r with
  | .organiser => fact claimSource "Anspruchsgegner ist der Reiseveranstalter" .yes
  | .packageTravelAgent => fact claimSource "Anspruchsgegner ist der Reisevermittler" .yes
  | .linkedTravelMediator => fact claimSource "Anspruchsgegner ist der Vermittler verbundener Reiseleistungen" .yes
  | .serviceProvider => fact claimSource "Anspruchsgegner ist der Leistungserbringer" .yes
  | .outside => fact claimSource "Rolle gehört zu den in § 651x genannten Unternehmern" .no
  | .unknown => gap claimSource "Eine gesetzlich benannte Rolle des Anspruchsgegners"
  | .disputed => fact claimSource "Die Rolle des konkret geprüften Unternehmers ist streitig" .disputed

inductive TravellerRelationship where
  | contractingParty (identifiedContract : String) (bookingRelated : Evidence)
  | failedBooking (statutoryLiabilityInThisTravellerRelationship : Evidence)
  | outside | unknown | disputed
  deriving Repr

def TravellerRelationship.covered (a : TravellerRelationship) : Guard :=
  match a with
  | .contractingParty contract identified => .all [
    .check "Der Vertrag zwischen Reisendem und geprüftem Unternehmer ist bezeichnet" !contract.isEmpty,
    fact claimSource "Der bezeichnete Vertrag ist diesem Buchungsvorgang zwischen diesen Beteiligten rechtlich zugeordnet"
      identified]
  | .failedBooking established =>
    fact claimSource "Für die gescheiterte Buchung ist die rechtliche Anwendbarkeit gegenüber diesem konkret beteiligten Unternehmer festgestellt"
      established
  | .outside => fact claimSource "Der konkrete Reisende ist gegenüber diesem Unternehmer anspruchsberechtigt" .no
  | .unknown => gap claimSource "Rechtliches Verhältnis des geschädigten Reisenden zum geprüften Unternehmer"
  | .disputed => fact claimSource "Persönlicher Anwendungsbereich des Buchungsschadens ist streitig" .disputed

structure Respondent where
  transaction : String
  traveller : String
  trader : String
  role : TraderRole
  actsAsThisRoleForThisTransaction : Evidence := .unknown
  relationship : TravellerRelationship
  deriving Repr

def Respondent.bound (r : Respondent) (t : Transaction) : Guard := .all [
  .check "Unternehmerrolle betrifft diesen Vorgang und genau den Reisenden"
    (r.transaction == t.id && r.traveller == t.trip.traveller && !r.trader.isEmpty && r.trader != r.traveller),
  r.role.covered,
  fact claimSource "Die bezeichnete Unternehmerrolle ist für diese Buchung belegt" r.actsAsThisRoleForThisTransaction,
  r.relationship.covered]

structure Damage where
  transaction : String
  traveller : String
  position : String
  onset : Occurrence
  legallyRelevantLoss : Evidence := .unknown
  provenAmountCents : Datum Nat := .unknown
  deriving Repr

def Damage.bound (d : Damage) (t : Transaction) : Guard := .all [
  .check "Schaden gehört zum konkreten Buchungsvorgang und genau zu diesem Reisenden"
    (d.transaction == t.id && d.traveller == t.trip.traveller && !d.position.isEmpty && !d.onset.name.isEmpty),
  d.onset.observed t.trip.asOf "Eintritt des bezeichneten Schadens" [claimSource],
  evidenceTimeline [t.start,d.onset] claimSource,
  .check "Schaden ist spätestens bei der Bewertung und seit dem Buchungsvorgang eingetreten"
    (t.start.atTime ≤ d.onset.atTime),
  fact claimSource "Die bezeichnete Beeinträchtigung ist ein rechtlich erheblicher Schaden" d.legallyRelevantLoss]

structure ErrorRelation where
  transaction : String
  trader : String
  damagePosition : String
  event : Occurrence
  causesPreciselyThisDamage : Evidence := .unknown
  lossFollowsAtSharedMarker : Evidence := .unknown
  deriving Repr

def ErrorRelation.bound (e : ErrorRelation) (t : Transaction) (r : Respondent) (d : Damage) (source : String) : Guard := .all [
  .check "Fehler, konkret in Anspruch genommener Unternehmer und Schadensposition sind miteinander verbunden"
    (e.transaction == t.id && e.trader == r.trader && e.damagePosition == d.position && !e.event.name.isEmpty),
  e.event.observed t.trip.asOf "Konkret geprüftes tatsächliches Fehlerereignis" [source],
  evidenceTimeline [e.event,d.onset,t.start] source,
  if e.event.name == d.onset.name then
    if e.event.atTime != d.onset.atTime then
      fact source "Identische Kennung des Fehlerereignisses und Schadenseintritts weist zwei verschiedene Zeitpunkte aus" .disputed
    else fact source "Fehler und Eintritt der konkreten Beeinträchtigung sind ausdrücklich in demselben Vorgang festgestellt"
      e.lossFollowsAtSharedMarker
  else if d.onset.atTime < e.event.atTime && e.causesPreciselyThisDamage == .yes then
    fact source "Die behauptete Schadensursache liegt widersprüchlich nach dem betroffenen Schaden" .disputed
  else orderedAfter source "Der bezeichnete Schaden folgt auf die konkret untersuchte Ursache"
    e.event d.onset e.lossFollowsAtSharedMarker,
  fact source "Genau dieser Buchungsfehler hat die bezeichnete Schadensposition rechtlich verursacht"
    e.causesPreciselyThisDamage]

structure TechnicalReport where
  relation : ErrorRelation
  bookingSystem : String
  errorInThisSystemOfTheRespondent : Evidence := .unknown
  errorIsTechnical : Evidence := .unknown
  respondentDoesNotAnswerForTheError : Evidence := .unknown
  deriving Repr

def TechnicalReport.qualifies (e : TechnicalReport) (t : Transaction) (r : Respondent) (d : Damage) : Guard := .all [
  e.relation.bound t r d technicalSource,
  .check "Das konkrete Buchungssystem ist bezeichnet" !e.bookingSystem.isEmpty,
  fact technicalSource "Das fehlerhafte Buchungssystem ist diesem in Anspruch genommenen Unternehmer zuzurechnen"
    e.errorInThisSystemOfTheRespondent,
  fact technicalSource "Der belegte Fehler im System ist technischer Art" e.errorIsTechnical,
  .deny (fact technicalSource "Der konkrete Unternehmer hat den technischen Fehler rechtlich nicht zu vertreten"
    e.respondentDoesNotAnswerForTheError)]

structure Impact where
  transaction : String
  error : String
  occurrence : Occurrence
  physicallyCausedThisError : Evidence := .unknown
  causesAtSharedMarker : Evidence := .unknown
  deriving Repr

def Impact.bound (i : Impact) (t : Transaction) (e : ErrorRelation) : Guard :=
  if i.transaction != t.id || i.error != e.event.name then
    gap proceduralSource "Angeführter Ausschlussgrund betrifft gerade den konkret geprüften Fehler"
  else .all [
    .check "Der für den Fehler als ursächlich bezeichnete Vorgang ist identifiziert" !i.occurrence.name.isEmpty,
    i.occurrence.observed t.trip.asOf "Vorgang des möglichen Ausschlussgrundes" [proceduralSource],
    evidenceTimeline [i.occurrence,e.event,t.start] proceduralSource,
    if i.occurrence.name == e.event.name then
      if i.occurrence.atTime == e.event.atTime then .top
      else fact proceduralSource "Auslösender und ausgelöster Vorgang tragen dieselbe Kennung zu verschiedenen Zeiten" .disputed
    else if e.event.atTime < i.occurrence.atTime && i.physicallyCausedThisError == .yes then
      fact proceduralSource "Als ursächlich bestätigter Vorgang ist erst nach dem Fehler belegt" .disputed
    else orderedAfter proceduralSource "Ursächlicher Vorgang liegt vor dem Fehler" i.occurrence e.event i.causesAtSharedMarker,
    fact proceduralSource "Betreffender Vorgang hat gerade diesen Fehler verursacht" i.physicallyCausedThisError]

structure TravellerFactor where
  traveller : String
  impact : Impact
  culpable : Evidence := .unknown
  deriving Repr

def TravellerFactor.excludes (f : TravellerFactor) (t : Transaction) (e : ErrorRelation) : Guard :=
  if f.traveller != t.trip.traveller then gap proceduralSource "Verschuldensprüfung für den konkret geschädigten Reisenden"
  else .all [f.impact.bound t e,fact proceduralSource "Der konkrete Reisende hat diesen Fehler verschuldet" f.culpable]

structure ExceptionalFactor where
  impact : Impact
  unavoidable : Evidence := .unknown
  exceptional : Evidence := .unknown
  deriving Repr

def ExceptionalFactor.excludes (f : ExceptionalFactor) (t : Transaction) (e : ErrorRelation) : Guard :=
  .all [f.impact.bound t e,
    fact proceduralSource "Die konkrete Ursache war unvermeidbar" f.unavoidable,
    fact proceduralSource "Die konkrete Ursache war außergewöhnlich" f.exceptional]

structure ProcessReport where
  relation : ErrorRelation
  occurredDuringBooking : Evidence := .unknown
  respondentCausedThisError : Evidence := .unknown
  travellerFault : Datum (Option TravellerFactor) := .unknown
  extraordinaryCause : Datum (Option ExceptionalFactor) := .unknown
  deriving Repr

def ProcessReport.qualifies (e : ProcessReport) (t : Transaction) (r : Respondent) (d : Damage) : Guard := .all [
  e.relation.bound t r d proceduralSource,
  t.inProgress e.relation.event e.occurredDuringBooking,
  fact proceduralSource "Dieser Unternehmer hat den Fehler während des Buchungsvorgangs verursacht" e.respondentCausedThisError,
  .deny (e.travellerFault.checked "Gesondert festgestellte Ursache durch schuldhaftes Verhalten des Reisenden"
    [proceduralSource] fun
      | none => fact proceduralSource "Reisender hat den Fehler verschuldet" .no
      | some f => f.excludes t e.relation),
  .deny (e.extraordinaryCause.checked "Gesondert festgestellte Ursache durch unvermeidbare außergewöhnliche Umstände"
    [proceduralSource] fun
      | none => fact proceduralSource "Unvermeidbare außergewöhnliche Umstände haben den Fehler verursacht" .no
      | some f => f.excludes t e.relation)]

structure Claim where
  transaction : Transaction
  respondent : Respondent
  damage : Damage
  technical : Datum (Option TechnicalReport) := .unknown
  process : Datum (Option ProcessReport) := .unknown
  deriving Repr

def Claim.bound (c : Claim) : Guard := .all [
  c.transaction.bound,c.respondent.bound c.transaction,c.damage.bound c.transaction,
  let relevant := fun e : ErrorRelation =>
    e.transaction == c.transaction.id && e.trader == c.respondent.trader && e.damagePosition == c.damage.position
  let suppliedEvents :=
    (c.technical.value?.join.map (·.relation)).toList ++ (c.process.value?.join.map (·.relation)).toList
  evidenceTimeline ((suppliedEvents.filter relevant).map (·.event)) claimSource]

def Claim.fromTechnical (c : Claim) : Guard := .all [
  c.bound,c.technical.checked "Ein bezeichneter technischer Buchungsfehler des Unternehmers" [technicalSource] fun
    | none => fact technicalSource "Technischer Fehler des Buchungssystems ist festgestellt" .no
    | some f => f.qualifies c.transaction c.respondent c.damage]

def Claim.fromProcedure (c : Claim) : Guard := .all [
  c.bound,c.process.checked "Ein bezeichneter Fehler des Unternehmers während der Buchung" [proceduralSource] fun
    | none => fact proceduralSource "Fehler des Unternehmers während der Buchung ist festgestellt" .no
    | some f => f.qualifies c.transaction c.respondent c.damage]

def Claim.owed (c : Claim) : Guard := .any [c.fromTechnical,c.fromProcedure]

def Claim.withAmount (c : Claim) : Guard := .all [
  c.owed,
  c.damage.provenAmountCents.checked "Nachgewiesener Geldbetrag für genau die betreffende Schadensposition" [claimSource] fun
    | 0 => fact claimSource "Belegter ersatzfähiger Geldschaden und zugleich nachgewiesener Nullbetrag" .disputed
    | _ => .top]

def Claim.amountCents (c : Claim) : Option Nat :=
  if c.withAmount.established then c.damage.provenAmountCents.value? else none

end GermanLegalLean.BGB.TravelBookingErrors
