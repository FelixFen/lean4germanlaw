import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthority
import GermanLegalLean.Statutes.BGB.PartnershipChangesAndAssets

namespace GermanLegalLean.BGB.PartnershipLiquidationEnd

open PartnershipFormationAndSeat (Company Ref Registration RegisterReview distinctPeople followsOrSameEvent)
open PartnershipLiquidationBasis (WindingUp)
open PartnershipLiquidatorAuthority (ActingRoster)
open PartnershipChangesAndAssets (TerminalDeparture)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev filingSource := "bgb.738.0.1.all-liquidators-file-company-extinction-after-completed-liquidation"

structure LiquidationCloseout where
  winding : WindingUp
  completion : Occurrence
  liquidationActuallyComplete : Evidence := .unknown
  noOutstandingLiquidationMattersRemain : Evidence := .unknown
  concludedAfterLastStageAtSharedMarker : Evidence := .unknown
  completedAfterDissolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def LiquidationCloseout.concluded (r : LiquidationCloseout) (c : Company) (atTime : Tick) (source : String) : Guard := .all [
  r.winding.ordinaryLiquidation c,
  .check "Abschluss betrifft die konkret vorausgegangene Liquidationsphase und das nachgewiesene Ende"
    (r.winding.phase.asOf ≤ r.completion.atTime && atTime ≤ c.formation.asOf && !r.completion.name.isEmpty),
  r.completion.observed atTime "Die konkrete Liquidation wurde bis zum Prüfmoment tatsächlich abgeschlossen" [source],
  chronology source [c.formation.founded,r.winding.phase.trigger c,r.completion],
  ordered source "Der Abschluss dieser Liquidation folgt auf die festgestellte Auflösung" (r.winding.phase.trigger c) r.completion
    r.completedAfterDissolutionAtSharedMarker,
  (if r.winding.phase.asOf == r.completion.atTime then fact source "Der Abschluss folgt bei gleicher Zeitmarke der zuvor bestätigten Liquidationsphase"
    r.concludedAfterLastStageAtSharedMarker else .top),
  fact source "Die Liquidation genau dieser Gesellschaft ist rechtlich tatsächlich beendet" r.liquidationActuallyComplete,
  fact source "Es ist kein offener zu liquidierender Vermögens- oder Abwicklungsvorgang mehr festgestellt" r.noOutstandingLiquidationMattersRemain]

structure OtherExtinction where
  company : Ref
  event : Occurrence
  legalIncident : String
  legalExtinctionOccursByThisIncident : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

inductive ExtinctionEvidence where
  | completedLiquidation (close : LiquidationCloseout)
  | lastPartner (termination : TerminalDeparture) (remaining : String)
  | otherPreciselyRecognizedCause (data : OtherExtinction)
  deriving Repr

def ExtinctionEvidence.event : ExtinctionEvidence → Occurrence
  | .completedLiquidation close => close.completion
  | .lastPartner exit _ => exit.ended
  | .otherPreciselyRecognizedCause other => other.event

def ExtinctionEvidence.confirmed (e : ExtinctionEvidence) (c : Company) (atTime : Tick) (source : String) : Guard :=
  match e with
  | .completedLiquidation close => close.concluded c atTime source
  | .lastPartner exit remaining => .all [exit.endsWithoutLiquidation c remaining,
    exit.ended.observed atTime "Die Gesellschaft ist durch das nachgewiesene Ausscheiden ohne Liquidation tatsächlich erloschen" [source]]
  | .otherPreciselyRecognizedCause other => .all [
    .check "Rechtswirksames Erlöschen ist derselben Gesellschaft und einem individuell bestimmten gesetzlichen Vorgang zugeordnet"
      (other.company == c.formation.ref && !other.legalIncident.isEmpty && !other.event.name.isEmpty && atTime ≤ c.formation.asOf),
    other.event.observed atTime "Ein individuell benannter anderer Beendigungsvorgang ist tatsächlich eingetreten" [source],
    chronology source [c.formation.founded,other.event],
    ordered source "Das beantragte Erlöschen erfolgt nach Entstehung derselben Gesellschaft" c.formation.founded other.event
      other.afterFormationAtSharedMarker,
    fact source "Die konkrete rechtliche Beurteilung stellt die Auflösung vom nun eingetretenen Erlöschen getrennt fest"
      other.legalExtinctionOccursByThisIncident]

structure RequiredFiling where
  close : LiquidationCloseout
  register : RegisterReview
  roster : ActingRoster
  officeFileCoversEveryLiquidatorAtCompletion : Evidence := .unknown
  deriving Repr

def RequiredFiling.mustReport (r : RequiredFiling) (c : Company) (atTime : Tick) : Guard := .all [
  r.close.concluded c atTime filingSource,
  r.register.activeAt c.formation .society r.close.completion.atTime filingSource,
  r.roster.covered c {r.close.winding.phase with asOf := r.close.completion.atTime} r.close.completion.atTime filingSource,
  fact filingSource "Die bei Abschluss zuständigen Liquidatoren sind als Träger der konkreten Anmeldungspflicht vollständig ermittelt"
    r.officeFileCoversEveryLiquidatorAtCompletion]

structure ClosingParticipation where
  company : Ref
  appliesToCompletion : String
  filing : String
  forPerson : String
  acted : Occurrence
  legallyRepresentsThisLiquidatorHere : Evidence := .unknown
  effectiveAtFilingSharedMarker : Evidence := .unknown
  deriving Repr

structure ClosingApplication where
  company : Ref
  forCompletion : String
  identity : String
  court : String
  received : Occurrence
  actions : List ClosingParticipation
  fullSignatoryFile : Evidence := .unknown
  actuallyReportsThisExtinction : Evidence := .unknown
  receivedAfterCompletionAtSharedMarker : Evidence := .unknown
  deriving Repr

private def actionCounts (p : ClosingParticipation) (a : ClosingApplication) (c : Company) (person : String) : Guard := .all [
  .check "Die Mitwirkung ist der zuständigen Person und genau der tatsächlich zugegangenen Anmeldung rechtlich zugeordnet"
    (p.company == c.formation.ref && p.appliesToCompletion == a.forCompletion && p.filing == a.identity &&
      p.forPerson == person && !p.acted.name.isEmpty),
  p.acted.observed a.received.atTime "Konkret gebundene Anmeldungshandlung dieses bislang zuständigen Liquidators ist tatsächlich festgestellt" [filingSource],
  followsOrSameEvent filingSource "Die Anmeldungshandlung gilt beim tatsächlich vorliegenden Zugang bereits"
    p.acted a.received p.effectiveAtFilingSharedMarker,
  fact filingSource "Die konkrete Handlung ist bei genau dieser Anmeldung für den zuständigen Liquidator rechtlich wirksam"
    p.legallyRepresentsThisLiquidatorHere]

private def participationContradicts (first second : ClosingParticipation) : Bool :=
  first.forPerson == second.forPerson && first.acted.name == second.acted.name && first.acted.atTime == second.acted.atTime &&
    first.acted.established == .yes && (second.acted.established == .no || (second.acted.established == .yes &&
      first.legallyRepresentsThisLiquidatorHere == .yes && second.legallyRepresentsThisLiquidatorHere == .no))

def ClosingApplication.reportedByAllLiquidators (a : ClosingApplication) (r : RequiredFiling) (c : Company) (atTime : Tick) : Guard :=
  let parties := r.roster.actors
  let related := a.actions.filter fun action => action.company == c.formation.ref && action.appliesToCompletion == a.forCompletion &&
    action.filing == a.identity && parties.contains action.forPerson
  let entry := match r.register with
    | .entered registration => if registration.ref == c.formation.ref && registration.register == .society then [registration.entered] else []
    | _ => []
  let fixed := r.close.completion :: a.received :: entry
  let consistent := chronology filingSource fixed
  if !consistent.established then consistent
  else
    let qualifies (p : ClosingParticipation) (actor : String) : Guard :=
      let sameAct := related.filter (fun entry => entry.acted.name == p.acted.name)
      let dates := chronology filingSource (fixed ++ sameAct.map (·.acted))
      if !dates.established then dates
      else if sameAct.any (fun other => participationContradicts p other || participationContradicts other p) then
        fact filingSource "Die genau bezeichnete Mitwirkung für einen Liquidator ist zugleich positiv und gegenteilig belegt" .disputed
      else actionCounts p a c actor
    .all [r.mustReport c atTime,
    .check "Tatsächlich zugegangene Anmeldung gehört dem bezeichneten Erlöschen genau dieser Gesellschaft an"
      (a.company == c.formation.ref && a.forCompletion == r.close.completion.name && !a.identity.isEmpty && !a.received.name.isEmpty),
    (match r.register with
      | .entered registration => .check "Empfangendes Gericht führt genau das zugeordnete Gesellschaftsregister" (registration.court == a.court)
      | _ => gap filingSource "Zuständigkeit des tatsächlich angegangenen Registergerichts"),
    a.received.observed atTime "Anmeldung des konkret bezeichneten Erlöschens ist beim zuständigen Registergericht eingegangen" [filingSource],
    ordered filingSource "Die Anmeldung des konkret bezeichneten Erlöschens ist nach tatsächlichem Abschluss eingegangen"
      r.close.completion a.received a.receivedAfterCompletionAtSharedMarker,
    fact filingSource "Eingegangene Anmeldung betrifft rechtlich gerade das Erlöschen durch den beurteilten Abschluss" a.actuallyReportsThisExtinction,
    .all (parties.map (fun actor => .any ((related.filter (·.forPerson == actor)).map (fun p => qualifies p actor) ++
      [if a.fullSignatoryFile == .yes then .bottom else gap filingSource s!"Konkrete wirksame Mitwirkung des Liquidators {actor}"])))]

end GermanLegalLean.BGB.PartnershipLiquidationEnd
