import GermanLegalLean.Statutes.BGB.InspectionRights

namespace GermanLegalLean.BGB.InspectionPresentation

open InspectionRights
open SuretyAgreement (fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev localSource := "bgb.811.1.1.presentation-at-place-where-subject-is-located"
abbrev movedSource := "bgb.811.1.2.either-party-may-require-another-place-for-good-cause"
abbrev burdenSource := "bgb.811.2.1.requesting-party-bears-presentation-costs-and-risk"
abbrev refusalSource := "bgb.811.2.2.possessor-may-refuse-until-costs-advanced-and-security-given"

inductive AccessRight where
  | thing (review : ThingReview)
  | document (review : DocumentReview)
  deriving Repr

def AccessRight.key : AccessRight → InspectionKey
  | .thing review => review.scope.key
  | .document review => review.scope.key

def AccessRight.established (right : AccessRight) (asOf : Tick) : Guard :=
  match right with
  | .thing review => review.mayRequireInspection asOf
  | .document review => review.mayRequireAccess asOf

structure PresentationRequest where
  access : AccessRight
  request : Occurrence
  actuallyMadeForThisAccessRight : Evidence := .unknown
  deriving Repr

structure PresentationKey where
  inspection : InspectionKey
  requestName : String
  requestTime : Tick
  deriving BEq, Repr

def PresentationRequest.key (request : PresentationRequest) : PresentationKey :=
  ⟨request.access.key,request.request.name,request.request.atTime⟩

def PresentationRequest.applies (request : PresentationRequest) (asOf : Tick) (source : String) : Guard :=
  .all [request.access.established asOf,
    request.request.observed asOf "Festgestelltes Vorlegungsverlangen für die behauptete Besichtigung oder Einsicht" [source],
    fact source "Das Verlangen betrifft rechtlich gerade diesen Besitz, Gegenstand und Bezug zur Einsicht"
      request.actuallyMadeForThisAccessRight]

structure Location where
  key : InspectionKey
  place : String
  measuredAt : Tick
  theThingIsActuallyAtThisPlace : Evidence := .unknown
  deriving Repr

def Location.established (location : Location) (key : InspectionKey) (asOf : Tick) (source : String) : Guard :=
  if location.key != key || location.measuredAt != asOf || location.place.isEmpty then
    gap source "Tatsächlicher Belegenheitsort gerade des geprüften Vorlegungsgegenstands zum Stichtag"
  else fact source "Die konkret vorzulegende Sache befindet sich im maßgeblichen Zeitpunkt an diesem Ort"
    location.theThingIsActuallyAtThisPlace

structure ChangeOfLocation where
  key : PresentationKey
  proposal : Occurrence
  party : String
  place : String
  goodCauseForThisDifferentPlace : Evidence := .unknown
  deriving Repr

def ChangeOfLocation.applies (change : ChangeOfLocation) (demand : PresentationRequest) (origin : Location)
    (asOf : Tick) : Guard :=
  let key := demand.access.key
  if change.key != demand.key || change.place.isEmpty then
    gap movedSource "Verlangen eines anderen Ortes genau für dieses Vorlegungsverlangen"
  else .all [
    demand.applies asOf movedSource,origin.established key asOf movedSource,
    change.proposal.observed asOf "Das konkrete Ortsverlangen ist im Prüfzeitpunkt bereits erfolgt" [movedSource],
    .check "Das Ortsverlangen stammt von einem der beiden Beteiligten"
      (change.party == key.applicant || change.party == key.possessor),
    .check "Der beantragte Ort ist vom tatsächlichen aktuellen Ort verschieden" (change.place != origin.place),
    fact movedSource "Ein wichtiger Grund ist gerade für diesen beantragten Ort und diese Vorlegung rechtlich festgestellt"
      change.goodCauseForThisDifferentPlace]

structure PlaceReview where
  origin : Location
  requests : List ChangeOfLocation := []
  relevantLocationRequestsFullyExamined : Evidence := .unknown
  deriving Repr

def PlaceReview.findings (review : PlaceReview) (demand : PresentationRequest) (asOf : Tick) : List (Branch String) :=
  let key := demand.access.key
  let alternate := (review.requests.zipIdx).map fun (change,index) =>
    Branch.mk s!"811-new-place-{index}" [movedSource] key.subject change.place
      (change.applies demand review.origin asOf) (some change.proposal.atTime)
  let live := Guard.any (alternate.map (·.guard))
  let reviewed := fact localSource "Zum Stichtag sind alle einschlägigen Anträge auf einen anderen Ort erfasst"
    (if review.relevantLocationRequestsFullyExamined == .no then .unknown else review.relevantLocationRequestsFullyExamined)
  let ordinary := Guard.all [demand.applies asOf localSource,review.origin.established key asOf localSource,reviewed,.deny live]
  ⟨"811-ordinary-place",[localSource],key.subject,review.origin.place,ordinary,some asOf⟩ :: alternate

def PlaceReview.unresolvedPlaces (review : PlaceReview) (demand : PresentationRequest) (asOf : Tick) : Bool :=
  let supported := (review.findings demand asOf).filter (·.supported)
  (supported.map (·.outcome)).eraseDups.length > 1

def PresentationRequest.bearsCostsAndRisk (demand : PresentationRequest) (asOf : Tick) : Guard :=
  demand.applies asOf burdenSource

inductive CostAdvance where
  | credited (payerForThisDemand : String) (recipient : String) (transaction : Occurrence)
      (cents : Nat) (creditedForThisDemand : Evidence) (fullAdvanceHistoryAtAssessment : Evidence)
  | unpaid (noAdvanceConfirmed : Evidence)
  | unknown | disputed
  deriving Repr

inductive Security where
  | notRequired (noLegallyRelevantRisk : Evidence)
  | provided (forPossessor : String) (act : Occurrence) (effectiveAndSufficientForThisRisk : Evidence)
      (fullSecurityHistoryAtAssessment : Evidence)
  | missing (legallyRequiredAndConfirmedAbsent : Evidence)
  | unknown | disputed
  deriving Repr

structure CostAndSecurityReview where
  key : PresentationKey
  costsToAdvance : Datum Nat := .unknown
  advance : CostAdvance := .unknown
  security : Security := .unknown
  deriving Repr

private def withClosedRecord (condition : Guard) (complete : Evidence) (label : String) : Guard :=
  let remaining := match complete with
    | .yes => Evidence.no
    | .disputed => .disputed
    | _ => .unknown
  .any [condition,fact refusalSource label remaining]

def CostAndSecurityReview.advanced (review : CostAndSecurityReview) (demand : PresentationRequest) (asOf : Tick) : Guard :=
  let key := demand.access.key
  if review.key != demand.key then gap refusalSource "Kostenvorschuss für genau dieses Vorlegungsverlangen an den konkreten Besitzer"
  else review.costsToAdvance.checked "Die konkret vorschusspflichtigen Kosten sind betragsmäßig festgestellt" [refusalSource]
    (fun needed =>
      if needed = 0 then .top
      else match review.advance with
      | .credited debtor recipient act amount applies fullHistory =>
        if debtor != key.applicant || recipient != key.possessor then
          gap refusalSource "Dieser Vorschuss gehört zum Verpflichteten und zum Besitzer derselben Sache"
        else
          let sufficient := Guard.all [act.observed asOf "Der nachgewiesene Betrag wurde tatsächlich vorgeschossen" [refusalSource],
            fact refusalSource "Der gutgeschriebene Betrag ist dem konkreten Vorlegungsverlangen zugeordnet" applies,
            .check "Der tatsächlich vorgeschossene Betrag deckt die einschlägigen Kosten" (needed ≤ amount)]
          withClosedRecord sufficient fullHistory "Die bis zum Stichtag abgeglichene Akte belegt weiteren Vorschuss für dieses Verlangen"
      | .unpaid confirmed =>
        fact refusalSource "Vorschuss in der rechtlich erforderlichen Höhe ist geleistet"
          (if confirmed == .no then .unknown else absentEvidence confirmed)
      | .unknown => gap refusalSource "Tatsächlich vorgeschossener Betrag für die einschlägigen Kosten"
      | .disputed => fact refusalSource "Die auf dieses Verlangen erbrachte Vorschussleistung ist streitig" .disputed)

def CostAndSecurityReview.secured (review : CostAndSecurityReview) (demand : PresentationRequest) (asOf : Tick) : Guard :=
  let key := demand.access.key
  if review.key != demand.key then gap refusalSource "Sicherheitsleistung für genau das Risiko dieser Vorlegung"
  else match review.security with
  | .notRequired noRisk =>
    fact refusalSource "Für die Vorlegung ist keine Sicherheitsleistung zur Gefahrabdeckung geschuldet"
      (if noRisk == .no then .unknown else noRisk)
  | .provided recipient act sufficient fullHistory =>
    if recipient != key.possessor then gap refusalSource "Wirksame Sicherheitsleistung gerade für den betroffenen Besitzer"
    else
      let actual := Guard.all [act.observed asOf "Die Sicherheit wurde tatsächlich gestellt" [refusalSource],
        fact refusalSource "Die gestellte Sicherheit deckt die Gefahr dieser Vorlegung rechtlich ausreichend ab" sufficient]
      withClosedRecord actual fullHistory "Die bis zum Stichtag abgeglichene Akte belegt weitere Sicherheit für diese Gefahr"
  | .missing confirmed =>
    fact refusalSource "Eine erforderliche Sicherheit für diese Vorlegung ist erbracht"
      (if confirmed == .no then .unknown else absentEvidence confirmed)
  | .unknown => gap refusalSource "Erforderlichkeit und Erbringung einer Sicherheit für die konkrete Gefahr"
  | .disputed => fact refusalSource "Die einschlägige Sicherheitsleistung ist streitig" .disputed

def CostAndSecurityReview.possessorMayRefuse (review : CostAndSecurityReview)
    (demand : PresentationRequest) (asOf : Tick) : Guard :=
  .all [demand.applies asOf refusalSource,.deny (.all [review.advanced demand asOf,review.secured demand asOf])]

end GermanLegalLean.BGB.InspectionPresentation
