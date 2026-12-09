import GermanLegalLean.Statutes.BGB.LandOwnershipAndImmissions

namespace GermanLegalLean.BGB.BoundaryRelations

open PerformanceBreach (Occurrence Record)
open LandOwnershipAndImmissions (Parcel)

def overbuildSource := "bgb.912.1.1.overbuild-tolerance"
def oppositionSource := "bgb.912.1.1.timely-opposition"
def overbuildRentSource := "bgb.912.2.1.overbuild-rent"
def borderValueSource := "bgb.912.2.2.value-at-encroachment"
def rentPartiesSource := "bgb.913.1.1.current-owners"
def annualRentSource := "bgb.913.2.1.annual-payment-in-advance"
def rankSource := "bgb.914.1.1.rent-priority"
def removalExtinctionSource := "bgb.914.1.2.rent-extinction"
def unregisteredRentSource := "bgb.914.2.1.rent-unregistered"
def rentEntrySource := "bgb.914.2.2.registration-waiver-or-amount"
def realChargeSource := "bgb.914.3.1.real-charge-reference"
def buyoutSource := "bgb.915.1.1.buyout"
def purchaseSource := "bgb.915.1.2.purchase-reference"
def continuationSource := "bgb.915.2.1.rent-until-transfer"
def limitedRightSource := "bgb.916.1.affected-limited-right"
def accessSource := "bgb.917.1.1.necessary-access"
def judgmentSource := "bgb.917.1.2.route-judgment"
def accessRentSource := "bgb.917.2.1.access-rent"
def accessReferenceSource := "bgb.917.2.2.rent-reference"
def arbitrarySource := "bgb.918.1.1.arbitrary-loss-of-access"
def severedSource := "bgb.918.2.1.severed-by-part-sale"
def lotsSource := "bgb.918.2.2.sale-of-one-plot"
def markSource := "bgb.919.1.1.boundary-mark-cooperation"
def stateMarkingSource := "bgb.919.2.1.state-law-marking"
def localMarkingSource := "bgb.919.2.1.local-custom-marking"
def markCostsSource := "bgb.919.3.1.equal-marking-costs"
def markCostExceptionSource := "bgb.919.3.1.alternative-marking-costs"
def possessionSource := "bgb.920.1.1.boundary-by-possession"
def equalDivisionSource := "bgb.920.1.2.equal-area-division"
def equitySource := "bgb.920.2.1.equitable-boundary"
def jointPresumptionSource := "bgb.921.1.joint-use-presumption"
def facilityUseSource := "bgb.922.1.compatible-use"
def facilityCostSource := "bgb.922.2.equal-maintenance-costs"
def facilityConsentSource := "bgb.922.3.consent-to-change"
def communitySource := "bgb.922.4.community-reference"
def treeSharesSource := "bgb.923.1.1.equal-shares"
def treeRemovalSource := "bgb.923.2.1.removal-claim"
def treeCostsSource := "bgb.923.2.2.equal-removal-costs"
def treeWaiverSource := "bgb.923.2.3.waiver-and-separation"
def treeBoundaryMarkSource := "bgb.923.2.4.unreplaceable-mark"
def shrubSource := "bgb.923.3.1.boundary-shrub"
def unprescribableSource := "bgb.924.1.unprescribable-neighbor-claims"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def present (value : Option α) (label : String) (sources : List String)
    (guard : α → Guard) : Guard :=
  match value with | some known => guard known | none => .fact label .unknown sources

structure NeighborPair where
  id : String
  first : Parcel
  second : Parcel
  neighborInLaw : Evidence := .unknown
  asOf : Tick
  deriving Repr

def NeighborPair.scope (f : NeighborPair) (source : String) : Guard := .all [f.first.scope source, f.second.scope source,
  .check "Es sind zwei verschiedene Grundstücke sowie beide betroffenen Eigentümer bezeichnet"
    (!f.id.isEmpty && f.first.id != f.second.id && f.first.owner != f.second.owner),
  .fact "Betroffene Grundstücke sind im rechtlich maßgeblichen Sinne Nachbargrundstücke" f.neighborInLaw [source]]

inductive OppositionTime where
  | before | promptlyAfter | late | unknown | disputed
  deriving Repr

structure BoundaryOpposition where
  observation : Occurrence
  matter : String
  raisedForNeighborRight : Evidence := .unknown
  timelyAsLegallyAssessed : OppositionTime := .unknown
  deriving Repr

structure Overbuild where
  parcels : NeighborPair
  building : String
  invadedPart : String
  builderAtCrossing : String
  crossing : Occurrence
  builderOwnedAtCrossing : Evidence := .unknown
  crossingDuringBuilding : Evidence := .unknown
  deliberate : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  opposition : Record BoundaryOpposition := {}
  deriving Repr

def Overbuild.crossingScope (f : Overbuild) (source : String) : Guard := .all [f.parcels.scope source,
  f.crossing.observed f.parcels.asOf "Grenzüberschreitung bei Errichtung" [source],
  .check "Gebäude, überbauter Teil und handelnder Eigentümer sind bestimmt"
    (!f.building.isEmpty && !f.invadedPart.isEmpty && !f.builderAtCrossing.isEmpty),
  .fact "Bauherr war bei der Grenzüberschreitung Eigentümer des Ausgangsgrundstücks"
    f.builderOwnedAtCrossing [source],
  .fact "Gebäude wurde bei der Errichtung über die konkrete Grundstücksgrenze gebaut"
    f.crossingDuringBuilding [source]]

def Overbuild.oppositionInMatter (f : Overbuild) (w : BoundaryOpposition) : Guard := .all [
  w.observation.observed f.parcels.asOf "Widerspruch des Nachbarn" [oppositionSource],
  .check "Widerspruch betrifft genau diesen Überbau" (w.matter == f.parcels.id),
  .fact "Widerspruch wurde vom dazu berechtigten Nachbarn erhoben" w.raisedForNeighborRight [oppositionSource]]

def Overbuild.timelyOpposition (f : Overbuild) : Guard :=
  f.opposition.guard "Vor oder sofort nach der Grenzüberschreitung erhobener Widerspruch" [oppositionSource] fun w => .all [
    f.oppositionInMatter w,
    if w.observation.atTime < f.crossing.atTime then
      .check "Der Widerspruch ging der Grenzüberschreitung zeitlich voraus" true
    else if w.observation.atTime == f.crossing.atTime then
      .fact "Rechtliche Reihenfolge der Ereignisse mit gleicher Zeitmarke" .unknown [oppositionSource]
    else
      .fact "Der nachfolgende Widerspruch wurde rechtlich als sofort beurteilt" (match w.timelyAsLegallyAssessed with
        | .promptlyAfter => .yes | .late => .no | .unknown => .unknown | .disputed | .before => .disputed)
        [oppositionSource]]

def Overbuild.tolerated (f : Overbuild) : Guard := .all [f.crossingScope overbuildSource,
  .deny (.fact "Dem damaligen Eigentümer fällt Vorsatz zur Last" f.deliberate [overbuildSource]),
  .deny (.fact "Dem damaligen Eigentümer fällt grobe Fahrlässigkeit zur Last" f.grossNegligence [overbuildSource]),
  .deny f.timelyOpposition]

def overbuildToleranceRule (f : Overbuild) : Branch String :=
  finding "boundary-overbuild-tolerated" [overbuildSource] f.invadedPart
    "Der Nachbar hat den bezeichneten Überbau nach § 912 Abs. 1 zu dulden."
    f.tolerated (some f.crossing.atTime)

def timelyOppositionRule (f : Overbuild) : Branch String :=
  finding "boundary-overbuild-opposition" [oppositionSource] f.invadedPart
    "Der rechtzeitige Widerspruch schließt die gesetzliche Duldung dieses Überbaus aus."
    (.all [f.crossingScope oppositionSource, f.timelyOpposition])

def oppositionOrderProblemRule (f : Overbuild) : Branch String :=
  finding "boundary-overbuild-opposition-input-problem" [oppositionSource] f.invadedPart
    "Eingabeproblem: Die Beurteilung der Reihenfolge des Widerspruchs widerspricht den festgestellten Zeitangaben."
    (.all [f.crossingScope oppositionSource,
      f.opposition.guard "Widerspruch mit abweichender Reihenfolgeangabe" [oppositionSource] fun w => .all [
        f.oppositionInMatter w,
        .check "Die zeitliche Einordnung widerspricht der Ereignisfolge" (match w.timelyAsLegallyAssessed with
          | .late | .promptlyAfter => w.observation.atTime < f.crossing.atTime
          | .before => f.crossing.atTime < w.observation.atTime
          | .unknown | .disputed => false)]])

inductive AccessCause where
  | ordinary (arbitraryDisconnection : Evidence)
  | soldPart | soldFormerlyCommonPlot | unknown | disputed
  deriving Repr

structure Severance where
  disposition : Occurrence
  matter : String
  disconnectedPlot : String
  formerLinkPlot : String
  partyOwnedBothBefore : Evidence := .unknown
  validTransferAndCausalSeverance : Evidence := .unknown
  deriving Repr

structure AccessJudgment where
  observation : Occurrence
  matter : String
  route : String
  scope : String
  effective : Evidence := .unknown
  deriving Repr

structure AccessCase where
  parcels : NeighborPair
  cause : AccessCause
  lacksNecessaryConnectionToPublicWay : Evidence := .unknown
  needConcernsProperUse : Evidence := .unknown
  useOfOtherPlotNecessary : Evidence := .unknown
  severance : Record Severance := {}
  adjudicationRequired : Evidence := .unknown
  judgment : Record AccessJudgment := {}
  accessRightOverThisPlotEstablished : Evidence := .unknown
  dateForValuingRent : Record Occurrence := {}
  deriving Repr

def AccessCase.need (f : AccessCase) : Guard := .all [f.parcels.scope accessSource,
  .fact "Grundstück fehlt im Bewertungszeitpunkt die notwendige Verbindung zu einem öffentlichen Weg"
    f.lacksNecessaryConnectionToPublicWay [accessSource],
  .fact "Verbindung ist für die ordnungsmäßige Benutzung des betroffenen Grundstücks erforderlich"
    f.needConcernsProperUse [accessSource],
  .fact "Benutzung gerade des bezeichneten anderen Grundstücks ist für die Verbindung erforderlich"
    f.useOfOtherPlotNecessary [accessSource]]

def AccessCase.severanceGuard (f : AccessCase) (source : String) : Guard :=
  f.severance.guard "Abschneiden der bisherigen Verbindung durch die Veräußerung" [source] fun e => .all [
    e.disposition.observed f.parcels.asOf "Veräußerung des Grundstücksteils oder eines Grundstücks" [source],
    .check "Der konkret abgeschnittene Teil und der früher als Zugang benutzte Teil stimmen mit der Prüfung überein"
      (e.matter == f.parcels.id && e.disconnectedPlot == f.parcels.first.id && e.formerLinkPlot == f.parcels.second.id),
    .fact "Beide Teile gehörten vor der Veräußerung demselben Eigentümer" e.partyOwnedBothBefore [source],
    .fact "Gerade diese wirksame Veräußerung schnitt die bisherige Verbindung ab"
      e.validTransferAndCausalSeverance [source]]

def AccessCase.duty (f : AccessCase) : Guard := .all [f.need,
  match f.cause with
  | .ordinary arbitrary => .deny (.fact "Eigentümer hob die bisherige Verbindung willkürlich auf" arbitrary [arbitrarySource])
  | .soldPart => f.severanceGuard severedSource
  | .soldFormerlyCommonPlot => f.severanceGuard lotsSource
  | .unknown => .fact "Rechtliche Ursache der fehlenden Verbindung" .unknown [accessSource]
  | .disputed => .fact "Rechtliche Ursache der fehlenden Verbindung" .disputed [accessSource]]

def accessToleranceRule (f : AccessCase) : Branch String :=
  finding "boundary-access-tolerance" [accessSource] f.parcels.id
    "Der Eigentümer kann vom bezeichneten Nachbarn Duldung der notwendigen Benutzung zur Verbindung mit dem öffentlichen Weg bis zur Hebung des Mangels verlangen."
    f.duty

def arbitraryDisconnectionRule (f : AccessCase) : Branch String :=
  finding "boundary-arbitrary-disconnection" [arbitrarySource] f.parcels.id
    "Bei willkürlicher Aufhebung der bisherigen Verbindung tritt die Duldungspflicht nach § 918 Abs. 1 nicht ein."
    (.all [f.need, (match f.cause with
      | .ordinary evidence => .fact "Die frühere Verbindung wurde durch eine willkürliche Handlung des Eigentümers aufgehoben"
          evidence [arbitrarySource]
      | .unknown => .fact "Ursache der fehlenden Verbindung" .unknown [arbitrarySource]
      | .disputed => .fact "Ursache der fehlenden Verbindung" .disputed [arbitrarySource]
      | _ => .bottom)])

def severanceDutyRule (f : AccessCase) (separatePlots : Bool) : Branch String :=
  let source := if separatePlots then lotsSource else severedSource
  finding (if separatePlots then "boundary-access-common-plots-sale" else "boundary-access-part-sale") [source] f.parcels.id
    "Der Eigentümer des früher als Verbindung dienenden Grundstücks oder Teils hat den Notweg zu dulden."
    (.all [f.need, (match f.cause with
      | .soldPart => .check "Ein Grundstücksteil wurde veräußert" (!separatePlots)
      | .soldFormerlyCommonPlot => .check "Ein Grundstück aus zuvor demselben Eigentümer gehörenden Grundstücken wurde veräußert" separatePlots
      | .unknown => .fact "Art der zur Abtrennung führenden Veräußerung" .unknown [source]
      | .disputed => .fact "Art der zur Abtrennung führenden Veräußerung" .disputed [source]
      | .ordinary _ => .bottom), f.severanceGuard source])

def accessJudgmentRule (f : AccessCase) : Branch String :=
  finding "boundary-access-route-by-judgment" [judgmentSource] f.parcels.id
    "Richtung des Notwegs und Umfang des Benutzungsrechts sind durch das erforderliche Urteil festgelegt."
    (.all [f.duty, .fact "Die gerichtliche Festlegung war erforderlich" f.adjudicationRequired [judgmentSource],
      f.judgment.guard "Wirksames Urteil zur Richtung und zum Umfang dieses Notwegs" [judgmentSource] fun j => .all [
        j.observation.observed f.parcels.asOf "Wirksame gerichtliche Bestimmung des Notwegs" [judgmentSource],
        .check "Das Urteil betrifft diesen Verbindungsfall und bestimmt Richtung und Umfang"
          (j.matter == f.parcels.id && !j.route.isEmpty && !j.scope.isEmpty),
        .fact "Die gerichtliche Bestimmung ist rechtlich wirksam" j.effective [judgmentSource]]])
    (f.judgment.selected.map (·.observation.atTime))

def accessJudgmentNeededRule (f : AccessCase) : Branch String :=
  finding "boundary-access-judgment-needed" [judgmentSource] f.parcels.id
    "Richtung des Notwegs und Umfang des Benutzungsrechts sind in diesem Fall durch Urteil zu bestimmen."
    (.all [f.duty, .fact "Eine gerichtliche Festlegung ist für die konkrete Nutzung erforderlich"
      f.adjudicationRequired [judgmentSource]])

inductive RentOrigin where
  | overbuild (facts : Overbuild)
  | access (facts : AccessCase)
  deriving Repr

def RentOrigin.parcels : RentOrigin → NeighborPair
  | .overbuild f => f.parcels | .access f => f.parcels

def RentOrigin.source : RentOrigin → String
  | .overbuild _ => overbuildRentSource | .access _ => accessRentSource

def RentOrigin.valuationTime (origin : RentOrigin) : Option Tick :=
  match origin with
  | .overbuild f => some f.crossing.atTime
  | .access f => f.dateForValuingRent.selected.map (·.atTime)

def RentOrigin.entitlement (origin : RentOrigin) : Guard :=
  match origin with
  | .overbuild f => f.tolerated
  | .access f => .all [f.duty,
      .fact "Der konkret bestimmte Notweg führt über das bezeichnete andere Grundstück"
        f.accessRightOverThisPlotEstablished [accessRentSource]]

inductive LimitedKind where
  | hereditaryBuildingRight | easement | other | unknown | disputed
  deriving Repr

def LimitedKind.qualifies : LimitedKind → Evidence
  | .hereditaryBuildingRight | .easement => .yes | .other => .no
  | .unknown => .unknown | .disputed => .disputed

structure LimitedInterest where
  right : String
  parcel : String
  holder : String
  kind : LimitedKind
  existsForHolder : Evidence := .unknown
  impairedByThisInterference : Evidence := .unknown
  deriving Repr

structure Removal where
  observation : Occurrence
  matter : String
  completedRemoval : Evidence := .unknown
  deriving Repr

structure RentCase where
  origin : RentOrigin
  beneficiaryRight : Option LimitedInterest := none
  removal : Record Removal := {}
  persistsApartFromRemoval : Evidence := .unknown
  deriving Repr

def RentCase.burdened (f : RentCase) : Parcel := f.origin.parcels.first

def RentCase.creditor (f : RentCase) : String :=
  f.beneficiaryRight.map (·.holder) |>.getD f.origin.parcels.second.owner

def RentCase.limitedBasis (f : RentCase) (right : LimitedInterest) : Guard := .all [
  .check "Berechtigter und beeinträchtigtes Recht auf dem anderen Grundstück sind bezeichnet"
    (!right.right.isEmpty && !right.holder.isEmpty && right.parcel == f.origin.parcels.second.id),
  .fact "Beeinträchtigtes Recht ist ein Erbbaurecht oder eine Dienstbarkeit" right.kind.qualifies [limitedRightSource],
  .fact "Recht steht der angegebenen Person zu" right.existsForHolder [limitedRightSource],
  .fact "Gerade der Überbau oder der bestimmte Notweg beeinträchtigt dieses Recht"
    right.impairedByThisInterference [limitedRightSource]]

def RentCase.removed (f : RentCase) : Guard :=
  match f.origin with
  | .access _ => .bottom
  | .overbuild o => f.removal.guard "Beseitigung des konkreten Überbaus" [removalExtinctionSource] fun event => .all [
      event.observation.observed o.parcels.asOf "Überbau beseitigt" [removalExtinctionSource],
      .check "Beseitigung betrifft genau diesen Überbau und folgt der Grenzüberschreitung"
        (event.matter == o.parcels.id && o.crossing.atTime < event.observation.atTime),
      .fact "Dieser Überbau wurde tatsächlich beseitigt" event.completedRemoval [removalExtinctionSource]]

def RentCase.basis (f : RentCase) : Guard := .all [f.origin.entitlement,
  (match f.beneficiaryRight with | some right => f.limitedBasis right | none => .top)]

def RentCase.active (f : RentCase) : Guard := .all [f.basis, .deny f.removed,
  .fact "Rentenrecht besteht nach den übrigen für diesen Zeitpunkt maßgeblichen Voraussetzungen fort"
    f.persistsApartFromRemoval [f.origin.source]]

def rentEntitlementRule (f : RentCase) : Branch String :=
  finding "boundary-rent-entitlement" [f.origin.source] f.origin.parcels.id
    s!"{f.creditor} hat Anspruch auf Entschädigung durch eine Geldrente."
    f.active

def valuationTimeRule (f : RentCase) : Branch String :=
  let time := f.origin.valuationTime
  let source := match f.origin with | .overbuild _ => borderValueSource | .access _ => accessReferenceSource
  let evidence := match f.origin with
    | .overbuild _ => Guard.top
    | .access a => a.dateForValuingRent.guard "Rechtlich maßgeblicher Zeitpunkt für die Notwegrente" [accessReferenceSource]
        (·.observed a.parcels.asOf "Entstehungszeitpunkt des konkret geprüften Notwegs" [accessReferenceSource])
  finding "boundary-rent-value-date" [source] f.origin.parcels.id
    (match time with
      | some t => s!"Für die Wertermittlung der Rente ist t={t} maßgeblich."
      | none => "Die Wertermittlung richtet sich nach dem rechtlich maßgeblichen Zeitpunkt.")
    (.all [f.active, evidence]) time

def limitedRightRule (f : RentCase) : Branch String :=
  let sources := match f.origin with | .overbuild _ => [limitedRightSource] | .access _ => [accessReferenceSource, limitedRightSource]
  finding "boundary-limited-right-protection" sources f.origin.parcels.id
    "Für das konkret beeinträchtigte Erbbaurecht oder die Dienstbarkeit gelten die bezeichneten Schutz- und Rentenvorschriften entsprechend."
    (.all [f.origin.entitlement, (match f.beneficiaryRight with
      | some right => f.limitedBasis right | none => .bottom)])

def rentPartiesRule (f : RentCase) : Branch String :=
  finding "boundary-rent-current-parties" [rentPartiesSource] f.origin.parcels.id
    s!"{f.burdened.owner} schuldet die Geldrente an {f.creditor} in der für diesen Zeitpunkt maßgeblichen Rechtsstellung."
    f.active

def annualRentRule (f : RentCase) : Branch String :=
  finding "boundary-rent-annual" [annualRentSource] f.origin.parcels.id
    "Die Rente ist jährlich im Voraus zu entrichten."
    f.active

def rentPriorityRule (f : RentCase) : Branch String :=
  finding "boundary-rent-priority" [rankSource] f.burdened.id
    "Das Rentenrecht geht den anderen Rechten am belasteten Grundstück auch bei einem älteren Rang vor."
    f.active

def rentExtinctionRule (f : RentCase) : Branch String :=
  finding "boundary-rent-extinguished-by-removal" [removalExtinctionSource] f.origin.parcels.id
    "Das Recht auf die Überbaurente erlischt mit der Beseitigung des bezeichneten Überbaus."
    (.all [f.basis, .fact "Das Rentenrecht bestand bei der Beseitigung im Übrigen"
      f.persistsApartFromRemoval [removalExtinctionSource], f.removed]) (f.removal.selected.map (·.observation.atTime))

def unregisteredRentRule (f : RentCase) : Branch String :=
  finding "boundary-rent-unregistered" [unregisteredRentSource] f.origin.parcels.id
    "Das gesetzliche Rentenrecht selbst wird nicht in das Grundbuch eingetragen."
    f.active

inductive RentModification where
  | waiver | agreedAmount
  deriving BEq, Repr

structure ModificationEntry where
  observation : Occurrence
  matter : String
  modification : RentModification
  legallyVerified : Evidence := .unknown
  deriving Repr

structure RentModificationCase where
  rent : RentCase
  modification : RentModification
  correspondingActEstablished : Evidence := .unknown
  entry : Record ModificationEntry := {}
  deriving Repr

def rentModificationRequiresEntryRule (f : RentModificationCase) : Branch String :=
  finding "boundary-rent-modification-entry-required" [rentEntrySource] f.rent.origin.parcels.id
    (match f.modification with
      | .waiver => "Der bezeichnete Verzicht auf das Rentenrecht bedarf der Grundbucheintragung."
      | .agreedAmount => "Die vertragliche Feststellung der Rentenhöhe bedarf der Grundbucheintragung.")
    (.all [f.rent.active,
      .fact "Bezeichneter Verzicht oder konkret getroffene Vereinbarung über die Rentenhöhe liegt vor"
        f.correspondingActEstablished [rentEntrySource]])

def rentModificationEntryRule (f : RentModificationCase) : Branch String :=
  finding "boundary-rent-modification-registered" [rentEntrySource] f.rent.origin.parcels.id
    "Die erforderliche Grundbucheintragung für den bezeichneten Verzicht oder die vereinbarte Rentenhöhe ist belegt."
    (.all [(rentModificationRequiresEntryRule f).guard,
      f.entry.guard "Einschlägige Grundbucheintragung der konkret geprüften Erklärung" [rentEntrySource] fun e => .all [
        e.observation.observed f.rent.origin.parcels.asOf "Verzicht oder Rentenhöhe eingetragen" [rentEntrySource],
        .check "Die Eintragung ist demselben Rentenrecht und derselben Änderung zugeordnet"
          (e.matter == f.rent.origin.parcels.id && e.modification == f.modification),
        .fact "Die Eintragung ist für diesen Vorgang verfahrensrechtlich belegt" e.legallyVerified [rentEntrySource]]])

def realChargeReferenceRule (f : RentCase) : Branch String :=
  finding "boundary-real-charge-reference" [realChargeSource] f.origin.parcels.id
    "Für die übrigen Rechtsfragen der Rente gelten die Regeln der zugunsten des jeweiligen Grundstückseigentümers bestehenden Reallast."
    f.active

def accessRentReferenceRule (f : RentCase) : Branch String :=
  finding "boundary-access-rent-reference" [accessReferenceSource] f.origin.parcels.id
    "Für die Notwegrente gelten § 912 Abs. 2 Satz 2 und §§ 913, 914 und 916 entsprechend."
    (.all [f.active, .check "Geprüfte Geldrente ist eine Notwegrente" (match f.origin with | .access _ => true | _ => false)])

structure StripTransfer where
  observation : Occurrence
  matter : String
  strip : String
  intoOwnershipOf : String
  titleLegallyTransferred : Evidence := .unknown
  deriving Repr

structure BuyoutCase where
  rent : RentCase
  request : Occurrence
  demandedBy : String
  fromPayer : String
  strip : String
  transfer : Record StripTransfer := {}
  deriving Repr

def BuyoutCase.guard (f : BuyoutCase) : Guard := .all [f.rent.active,
  f.request.observed f.rent.origin.parcels.asOf "Abkaufsverlangen" [buyoutSource],
  .check "Abkaufsverlangen betrifft die Überbaurente, denselben Streifen, den Rentenberechtigten und den Rentenpflichtigen"
    (match f.rent.origin with
      | .access _ => false
      | .overbuild over => f.rent.beneficiaryRight.isNone && f.demandedBy == f.rent.creditor &&
          f.fromPayer == f.rent.burdened.owner && f.strip == over.invadedPart)]

def buyoutRule (f : BuyoutCase) : Branch String :=
  finding "boundary-buyout-value-for-title" [buyoutSource] f.strip
    s!"{f.demandedBy} kann von {f.fromPayer} den Wert des überbauten Teils zur Zeit der Grenzüberschreitung gegen Eigentumsübertragung verlangen."
    f.guard f.rent.origin.valuationTime

def purchaseReferenceRule (f : BuyoutCase) : Branch String :=
  finding "boundary-buyout-purchase-reference" [purchaseSource] f.strip
    "Nach Ausübung der Abkaufsbefugnis richten sich die Rechte und Pflichten beider Teile nach den Kaufvorschriften."
    f.guard (some f.request.atTime)

def BuyoutCase.transferred (f : BuyoutCase) : Guard :=
  f.transfer.guard "Wirksame Eigentumsübertragung des überbauten Teils" [continuationSource] fun t => .all [
    t.observation.observed f.rent.origin.parcels.asOf "Eigentumsübertragung vollzogen" [continuationSource],
    .check "Übertragung nach dem Abkaufsverlangen betrifft den bezeichneten Streifen und den Erwerber"
      (t.matter == f.rent.origin.parcels.id && t.strip == f.strip && t.intoOwnershipOf == f.fromPayer &&
        f.request.atTime ≤ t.observation.atTime),
    .fact "Eigentum am betreffenden Grundstücksteil ist rechtlich wirksam übertragen"
      t.titleLegallyTransferred [continuationSource]]

def rentUntilTransferRule (f : BuyoutCase) : Branch String :=
  finding "boundary-rent-continues-before-transfer" [continuationSource] f.strip
    "Die Überbaurente ist für die Zeit bis zur tatsächlichen Eigentumsübertragung fortzuentrichten."
    (.all [f.guard, .deny f.transferred])

inductive MarkingAction where
  | setPermanentMarks | restoreShiftedOrUnrecognizableMark
  deriving Repr

inductive CostAllocation where
  | noOtherAgreement
  | different (basis payer : String) (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

def CostAllocation.otherEvidence : CostAllocation → Evidence
  | .noOtherAgreement => .no | .different _ _ evidence => evidence
  | .unknown => .unknown | .disputed => .disputed

structure BoundaryMarking where
  parcels : NeighborPair
  boundary : String
  action : MarkingAction
  legalBoundaryIdentified : Evidence := .unknown
  requiresFixedMarking : Evidence := .unknown
  existingMarkShiftedOrUnrecognizable : Evidence := .unknown
  stateLawProvidesProcedure : Evidence := .unknown
  localCustomLegallyAscertained : Evidence := .unknown
  costForThisMarking : Evidence := .unknown
  costAllocation : CostAllocation := .unknown
  deriving Repr

def BoundaryMarking.guard (f : BoundaryMarking) : Guard := .all [f.parcels.scope markSource,
  .check "Zu markierende rechtliche Grenze ist bezeichnet" !f.boundary.isEmpty,
  .fact "Richtige Grenze ist rechtlich festgestellt" f.legalBoundaryIdentified [markSource],
  (match f.action with
  | .setPermanentMarks => .fact "Vorgang betrifft die Errichtung fester Grenzzeichen" f.requiresFixedMarking [markSource]
  | .restoreShiftedOrUnrecognizableMark => .fact "Vorhandenes Grenzzeichen ist verrückt oder unkenntlich geworden"
      f.existingMarkShiftedOrUnrecognizable [markSource])]

def markingCooperationRule (f : BoundaryMarking) : Branch String :=
  finding "boundary-marking-cooperation" [markSource] f.boundary
    s!"{f.parcels.first.owner} kann von {f.parcels.second.owner} die Mitwirkung bei der bezeichneten Grenzabmarkung verlangen."
    f.guard

def stateMarkingRule (f : BoundaryMarking) : Branch String :=
  finding "boundary-marking-state-law" [stateMarkingSource] f.boundary
    "Art und Verfahren der Abmarkung bestimmen sich nach dem einschlägigen Landesrecht."
    (.all [f.guard, .fact "Einschlägiges Landesrecht bestimmt Art oder Verfahren"
      f.stateLawProvidesProcedure [stateMarkingSource]])

def localMarkingRule (f : BoundaryMarking) : Branch String :=
  finding "boundary-marking-custom" [localMarkingSource] f.boundary
    "Art und Verfahren der Abmarkung bestimmen sich bei fehlender landesgesetzlicher Regel nach der festgestellten Ortsüblichkeit."
    (.all [f.guard, .deny (.fact "Einschlägige landesgesetzliche Abmarkungsvorschrift liegt vor"
      f.stateLawProvidesProcedure [stateMarkingSource]),
      .fact "Ortsübliche Abmarkungsart und Verfahren sind festgestellt"
        f.localCustomLegallyAscertained [localMarkingSource]])

def markingCostsRule (f : BoundaryMarking) : Branch String :=
  finding "boundary-marking-equal-costs" [markCostsSource] f.boundary
    "Die Beteiligten tragen die bezeichneten Kosten der Grenzabmarkung zu gleichen Teilen."
    (.all [f.guard, .fact "Kosten sind dieser Abmarkung zugeordnet" f.costForThisMarking [markCostsSource],
      .deny (.fact "Rechtsverhältnis zwischen den Beteiligten ergibt abweichende Kostentragung"
        f.costAllocation.otherEvidence [markCostExceptionSource])])

def markingCostsExceptionRule (f : BoundaryMarking) : Branch String :=
  finding "boundary-marking-cost-exception" [markCostExceptionSource] f.boundary
    (match f.costAllocation with
      | .different _ payer _ => s!"{payer} trägt die Kosten nach dem festgestellten abweichenden Rechtsverhältnis."
      | _ => "Die Kosten richten sich nach dem abweichenden Rechtsverhältnis zwischen den Beteiligten.")
    (.all [f.guard, .fact "Kosten sind dieser Abmarkung zugeordnet" f.costForThisMarking [markCostsSource],
      (match f.costAllocation with
      | .different basis payer evidence => .all [.check "Rechtsverhältnis und Kostenträger sind bezeichnet"
          (!basis.isEmpty && !payer.isEmpty), .fact "Kostentragung aus dem Rechtsverhältnis ist belegt"
          evidence [markCostExceptionSource]]
      | .unknown => .fact "Abweichende Kostentragung" .unknown [markCostExceptionSource]
      | .disputed => .fact "Abweichende Kostentragung" .disputed [markCostExceptionSource]
      | .noOtherAgreement => .bottom)])

inductive PossessionAssessment where
  | ascertained (division : String) (legallyDetermined : Evidence)
  | unascertainable | unknown | disputed
  deriving Repr

structure BoundaryUncertainty where
  parcels : NeighborPair
  disputedStrip : String
  confusionEstablished : Evidence := .unknown
  correctBoundaryUndeterminable : Evidence := .unknown
  possession : PossessionAssessment := .unknown
  preliminaryBoundaryConflictsWithFindings : Evidence := .unknown
  equitableBoundary : Option String := none
  equitableAccountingForFindings : Evidence := .unknown
  deriving Repr

def BoundaryUncertainty.scope (f : BoundaryUncertainty) (source : String) : Guard := .all [f.parcels.scope source,
  .check "Streitige Fläche ist konkret bezeichnet" !f.disputedStrip.isEmpty,
  .fact "Rechtlich erhebliche Grenzverwirrung liegt vor" f.confusionEstablished [source],
  .fact "Die richtige Grenze konnte nicht ermittelt werden" f.correctBoundaryUndeterminable [source]]

def BoundaryUncertainty.possessionBasis (f : BoundaryUncertainty) : Guard :=
  match f.possession with
  | .ascertained division confirmed => .all [.check "Ermittelter Besitzstand ist bezeichnet" !division.isEmpty,
      .fact "Besitzstand in der streitigen Fläche ist rechtlich festgestellt" confirmed [possessionSource]]
  | .unascertainable => .bottom
  | .unknown => .fact "Ermittelbarer Besitzstand" .unknown [possessionSource]
  | .disputed => .fact "Ermittelbarer Besitzstand" .disputed [possessionSource]

def BoundaryUncertainty.noPossessionBasis (f : BoundaryUncertainty) : Guard :=
  .fact "Besitzstand ist nicht feststellbar" (match f.possession with
    | .unascertainable => .yes | .ascertained .. => .no | .unknown => .unknown | .disputed => .disputed) [equalDivisionSource]

def BoundaryUncertainty.conflict (f : BoundaryUncertainty) : Guard :=
  .fact "Grenze nach Absatz 1 widerspricht in diesem Teil den ermittelten Umständen, insbesondere feststehenden Grundstücksgrößen"
    f.preliminaryBoundaryConflictsWithFindings [equitySource]

def possessionBoundaryRule (f : BoundaryUncertainty) : Branch String :=
  finding "boundary-line-by-possession" [possessionSource] f.disputedStrip
    (match f.possession with
      | .ascertained detail _ => s!"Für die Abgrenzung ist der festgestellte Besitzstand {detail} maßgeblich."
      | _ => "Für die Abgrenzung ist der festgestellte Besitzstand maßgeblich.")
    (.all [f.scope possessionSource, f.possessionBasis, .deny f.conflict])

def equalDivisionRule (f : BoundaryUncertainty) : Branch String :=
  finding "boundary-line-equal-division" [equalDivisionSource] f.disputedStrip
    "Jedem der Grundstücke ist ein gleich großes Stück der bezeichneten streitigen Fläche zuzuteilen."
    (.all [f.scope equalDivisionSource, f.noPossessionBasis, .deny f.conflict])

def equitableBoundaryRule (f : BoundaryUncertainty) : Branch String :=
  finding "boundary-line-equitable" [equitySource] f.disputedStrip
    (match f.equitableBoundary with
      | some line => s!"Im betroffenen Teil ist die nach Billigkeit bestimmte Grenze {line} maßgeblich."
      | none => "Im betroffenen Teil ist die Grenze unter Berücksichtigung der festgestellten Umstände nach Billigkeit zu bestimmen.")
    (.all [f.scope equitySource, .any [f.possessionBasis, f.noPossessionBasis], f.conflict,
      present f.equitableBoundary "Nach Billigkeit bestimmte konkrete Grenzlinie" [equitySource]
        (fun line => .check "Konkret bestimmte Billigkeitsgrenze ist bezeichnet" !line.isEmpty),
      .fact "Billigkeitsfestlegung berücksichtigt die rechtlich ermittelten konkreten Umstände"
        f.equitableAccountingForFindings [equitySource]])

inductive BoundaryFeature where
  | space | balk | corner | ditch | wall | hedge | fence | otherInstallation
  deriving Repr

structure BoundaryFacility where
  parcels : NeighborPair
  id : String
  feature : BoundaryFeature
  separatesPlots : Evidence := .unknown
  benefitsBoth : Evidence := .unknown
  outwardSignsOfSoleOwnership : Evidence := .unknown
  jointRightActuallyExists : Evidence := .unknown
  deriving Repr

def BoundaryFacility.scope (f : BoundaryFacility) (source : String) : Guard := .all [f.parcels.scope source,
  .check "Einrichtung ist konkret bezeichnet" !f.id.isEmpty,
  .fact "Einrichtung trennt die bezeichneten Grundstücke" f.separatesPlots [source],
  .fact "Einrichtung dient beiden Grundstücken zum Vorteil" f.benefitsBoth [source]]

def jointUsePresumptionRule (f : BoundaryFacility) : Branch String :=
  finding "boundary-facility-joint-use-presumed" [jointPresumptionSource] f.id
    "Die gemeinschaftliche Berechtigung beider Eigentümer zur Benutzung der Einrichtung wird vermutet."
    (.all [f.scope jointPresumptionSource,
      .deny (.fact "Äußere Merkmale weisen auf Alleineigentum eines Nachbarn hin"
        f.outwardSignsOfSoleOwnership [jointPresumptionSource])])

def BoundaryFacility.jointRight (f : BoundaryFacility) (source : String) : Guard := .all [f.scope source,
  .fact "Für genau diese Einrichtung steht eine gemeinschaftliche Benutzungsberechtigung tatsächlich fest"
    f.jointRightActuallyExists [source]]

structure FacilityUseCase where
  facility : BoundaryFacility
  user : String
  accordsWithNatureOfFacility : Evidence := .unknown
  impairsOthersConcurrentUse : Evidence := .unknown
  deriving Repr

def facilityUseRule (f : FacilityUseCase) : Branch String :=
  finding "boundary-facility-compatible-use" [facilityUseSource] f.facility.id
    s!"{f.user} darf die Einrichtung zum bezeichneten Zweck und unter Wahrung der Mitbenutzung des Nachbarn benutzen."
    (.all [f.facility.jointRight facilityUseSource,
      .check "Nutzender ist einer der gemeinschaftlich zur Benutzung berechtigten Nachbarn"
        (f.user == f.facility.parcels.first.owner || f.user == f.facility.parcels.second.owner),
      .fact "Zweck der Benutzung entspricht der Beschaffenheit der Einrichtung" f.accordsWithNatureOfFacility [facilityUseSource],
      .deny (.fact "Die Mitbenutzung des anderen Nachbarn wird beeinträchtigt" f.impairsOthersConcurrentUse [facilityUseSource])])

def facilityCostRule (f : BoundaryFacility) (costForMaintenance : Evidence) : Branch String :=
  finding "boundary-facility-equal-maintenance" [facilityCostSource] f.id
    "Die Nachbarn tragen die bezeichneten Unterhaltungskosten zu gleichen Teilen."
    (.all [f.jointRight facilityCostSource,
      .fact "Der konkrete Posten betrifft Unterhaltung dieser Einrichtung" costForMaintenance [facilityCostSource]])

inductive FacilityChangeKind where
  | removal | modification
  deriving Repr

structure AffectedNeighbor where
  person : String
  stabilityInterest : Evidence := .unknown
  consentToThisChange : Evidence := .unknown
  deriving Repr

structure FacilityChangeCase where
  facility : BoundaryFacility
  change : FacilityChangeKind
  changeIdentified : Evidence := .unknown
  first : AffectedNeighbor
  second : AffectedNeighbor
  deriving Repr

def AffectedNeighbor.unconsentedInterest (n : AffectedNeighbor) (expected : String) : Guard := .all [
  .check "Beurteilung betrifft den bezeichneten Nachbarn" (n.person == expected),
  .fact "Bezeichneter Nachbar hat ein rechtliches Interesse am Fortbestand der Einrichtung"
    n.stabilityInterest [facilityConsentSource],
  .deny (.fact "Gerade dieser Nachbar stimmt der bezeichneten Beseitigung oder Änderung zu"
    n.consentToThisChange [facilityConsentSource])]

def facilityChangeProhibitionRule (f : FacilityChangeCase) : Branch String :=
  finding "boundary-facility-change-without-consent" [facilityConsentSource] f.facility.id
    (match f.change with
      | .removal => "Die bezeichnete Beseitigung ist ohne Zustimmung des am Fortbestand interessierten Nachbarn unzulässig."
      | .modification => "Die bezeichnete Änderung ist ohne Zustimmung des am Fortbestand interessierten Nachbarn unzulässig.")
    (.all [f.facility.jointRight facilityConsentSource,
      .fact "Geprüfte konkrete Beseitigung oder Änderung der Einrichtung ist bestimmt"
        f.changeIdentified [facilityConsentSource],
      .any [f.first.unconsentedInterest f.facility.parcels.first.owner,
        f.second.unconsentedInterest f.facility.parcels.second.owner]])

def communityReferenceRule (f : BoundaryFacility) : Branch String :=
  finding "boundary-facility-community-reference" [communitySource] f.id
    "Im Übrigen richtet sich das Rechtsverhältnis der Nachbarn nach den Vorschriften über die Gemeinschaft."
    (f.jointRight communitySource)

inductive BoundaryPlantKind where
  | tree | shrub | other | unknown | disputed
  deriving Repr

def BoundaryPlantKind.qualifies : BoundaryPlantKind → Evidence
  | .tree | .shrub => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed

def BoundaryPlantKind.sources (kind : BoundaryPlantKind) (source : String) : List String :=
  match kind with | .shrub => [source, shrubSource] | _ => [source]

structure PlantWaiver where
  observation : Occurrence
  plant : String
  person : String
  legalWaiverOfPlantRight : Evidence := .unknown
  deriving Repr

structure BoundaryPlantCase where
  parcels : NeighborPair
  plant : String
  kind : BoundaryPlantKind
  onTheLegalBoundary : Evidence := .unknown
  requester : String
  removalDemanded : Evidence := .unknown
  servesAsBoundaryMarker : Evidence := .unknown
  replaceableBySuitableMarker : Evidence := .unknown
  fruitsInQuestion : Evidence := .unknown
  actualRemovalCostsIdentified : Evidence := .unknown
  waiver : Record PlantWaiver := {}
  separation : Record Occurrence := {}
  deriving Repr

def BoundaryPlantCase.scope (f : BoundaryPlantCase) (source : String) : Guard := .all [f.parcels.scope source,
  .check "Pflanze ist konkret bezeichnet" !f.plant.isEmpty,
  .fact "Baum oder Strauch steht oder stand vor einer Trennung auf der rechtlichen Grenze" f.onTheLegalBoundary [source],
  .fact "Gegenstand ist ein Baum oder ein Strauch" f.kind.qualifies [source]]

def BoundaryPlantCase.requesterGuard (f : BoundaryPlantCase) : Guard :=
  .check "Verlangende Person ist einer der beiden betroffenen Nachbarn"
    (f.requester == f.parcels.first.owner || f.requester == f.parcels.second.owner)

def BoundaryPlantCase.markerException (f : BoundaryPlantCase) : Guard := .all [
  .fact "Pflanze dient als Grenzzeichen" f.servesAsBoundaryMarker [treeBoundaryMarkSource],
  .deny (.fact "Grenzzeichen kann nach den Umständen zweckmäßig ersetzt werden"
    f.replaceableBySuitableMarker [treeBoundaryMarkSource])]

def BoundaryPlantCase.removalBasis (f : BoundaryPlantCase) : Guard :=
  .all [f.scope treeRemovalSource, f.requesterGuard, .deny f.markerException]

def BoundaryPlantCase.separated (f : BoundaryPlantCase) (time : Tick) : Guard :=
  f.separation.guard "Trennung infolge der Fällung dieser Grenzpflanze" [treeSharesSource]
    (·.observed time "Trennung erfolgt" [treeSharesSource])

def BoundaryPlantCase.removalClaim (f : BoundaryPlantCase) : Guard :=
  .all [f.removalBasis, .deny (f.separated f.parcels.asOf)]

def treeRemovalRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-removal-claim" (f.kind.sources treeRemovalSource) f.plant
    s!"{f.requester} kann die Beseitigung der auf der Grenze stehenden Pflanze verlangen."
    f.removalClaim

def treeMarkerExceptionRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-marker-exception" (f.kind.sources treeBoundaryMarkSource) f.plant
    "Der Beseitigungsanspruch ist wegen des zweckmäßig nicht ersetzbaren Grenzzeichens ausgeschlossen."
    (.all [f.scope treeBoundaryMarkSource, f.requesterGuard, f.markerException])

def BoundaryPlantCase.waiverGuard (f : BoundaryPlantCase) (time : Tick) : Guard :=
  f.waiver.guard "Wirksamer Verzicht des anderen Nachbarn auf das Recht an der Pflanze" [treeWaiverSource] fun w => .all [
    w.observation.observed time "Verzicht auf das eigene Recht" [treeWaiverSource],
    .check "Verzicht betrifft dieselbe Pflanze und stammt vom anderen Nachbarn"
      (w.plant == f.plant && w.person != f.requester &&
        (w.person == f.parcels.first.owner || w.person == f.parcels.second.owner)),
    .fact "Der andere Nachbar hat wirksam auf sein Recht an der Pflanze verzichtet"
      w.legalWaiverOfPlantRight [treeWaiverSource]]

def BoundaryPlantCase.waiverAllocation (f : BoundaryPlantCase) (time : Tick) : Guard := .all [
  f.removalBasis, .fact "Die bezeichnete Person verlangt die Beseitigung" f.removalDemanded [treeWaiverSource],
  f.waiverGuard time]

def BoundaryPlantCase.waiverForRemovalCosts (f : BoundaryPlantCase) : Guard := .any [
  f.separation.guard "Trennung infolge der Fällung dieser Grenzpflanze" [treeWaiverSource] (fun t => .all [
    t.observed f.parcels.asOf "Trennung erfolgt" [treeWaiverSource], f.waiverAllocation t.atTime]),
  .all [.deny (f.separated f.parcels.asOf), f.waiverAllocation f.parcels.asOf]]

def treeFruitRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-fruits-equal" (f.kind.sources treeSharesSource) f.plant
    "Die bezeichneten Früchte stehen den Nachbarn zu gleichen Teilen zu."
    (.all [f.scope treeSharesSource, .fact "Es geht um Früchte dieser Grenzpflanze" f.fruitsInQuestion [treeSharesSource]])

def treeEqualAfterSeparationRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-equal-after-separation" (f.kind.sources treeSharesSource) f.plant
    "Die bei der Fällung getrennte Grenzpflanze steht den Nachbarn zu gleichen Teilen zu."
    (.all [f.scope treeSharesSource,
      f.separation.guard "Trennung infolge der Fällung dieser Grenzpflanze" [treeSharesSource] fun t => .all [
        t.observed f.parcels.asOf "Trennung erfolgt" [treeSharesSource], .deny (f.waiverAllocation t.atTime)]])
    (f.separation.selected.map (·.atTime))

def treeEqualCostsRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-equal-removal-costs" (f.kind.sources treeCostsSource) f.plant
    "Die Nachbarn tragen die bezeichneten Kosten der Beseitigung zu gleichen Teilen."
    (.all [f.removalBasis,
      .fact "Konkrete Kosten betreffen die Beseitigung dieser Pflanze" f.actualRemovalCostsIdentified [treeCostsSource],
      .deny f.waiverForRemovalCosts])

def waiverCostsRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-waiver-cost" (f.kind.sources treeWaiverSource) f.plant
    s!"{f.requester} trägt nach dem Verzicht des anderen Nachbarn die Beseitigungskosten allein."
    (.all [f.waiverForRemovalCosts,
      .fact "Konkrete Kosten betreffen diese Beseitigung" f.actualRemovalCostsIdentified [treeWaiverSource]])

def soleAfterSeparationRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-plant-sole-after-separation" (f.kind.sources treeWaiverSource) f.plant
    s!"{f.requester} erwirbt nach dem Verzicht des anderen Nachbarn mit der Trennung das Alleineigentum."
    (.all [f.scope treeWaiverSource,
      f.separation.guard "Trennung der Grenzpflanze" [treeWaiverSource] fun t => .all [
        t.observed f.parcels.asOf "Trennung ist erfolgt" [treeWaiverSource], f.waiverAllocation t.atTime]])
    (f.separation.selected.map (·.atTime))

def shrubReferenceRule (f : BoundaryPlantCase) : Branch String :=
  finding "boundary-shrub-corresponding-rules" [shrubSource] f.plant
    "Für den bezeichneten Grenzstrauch gelten die Vorschriften zum Grenzbaum entsprechend."
    (.all [f.scope shrubSource, .fact "Grenzpflanze ist ein Strauch" (match f.kind with
      | .shrub => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) [shrubSource]])

inductive NeighborClaim where
  | preventInstallation (facts : LandOwnershipAndImmissions.InstallationCase)
  | eliminateInstallation (facts : LandOwnershipAndImmissions.InstallationCase)
  | precaution (facts : LandOwnershipAndImmissions.HazardCase)
  | groundSupport (facts : LandOwnershipAndImmissions.ExcavationCase) (claimEstablished : Evidence)
  | buyout (facts : BuyoutCase)
  | continuedRentUnder915 (facts : BuyoutCase)
  | access (facts : AccessCase)
  | severedAccess (facts : AccessCase) (separatePlots : Bool)
  | marking (facts : BoundaryMarking)
  | boundaryDetermination (facts : BoundaryUncertainty) (claimEstablished : Evidence)
  | treeRemoval (facts : BoundaryPlantCase)
  | treeCostClaim (facts : BoundaryPlantCase) (claimEstablished : Evidence)
  | outsideListedClaims (name : String)

def NeighborClaim.branch : NeighborClaim → Branch String
  | .preventInstallation f => LandOwnershipAndImmissions.preventInstallationRule f
  | .eliminateInstallation f => LandOwnershipAndImmissions.removalOfInstallationRule f
  | .precaution f => LandOwnershipAndImmissions.precautionRule f
  | .groundSupport f e =>
    let b := LandOwnershipAndImmissions.excavationProhibitionRule f
    { b with guard := .all [b.guard,
        .fact "Auf der Rechtslage nach § 909 beruhender konkreter Anspruch ist eigenständig festgestellt"
          e [unprescribableSource]] }
  | .buyout f => buyoutRule f
  | .continuedRentUnder915 f => rentUntilTransferRule f
  | .access f => accessToleranceRule f
  | .severedAccess f separatePlots => severanceDutyRule f separatePlots
  | .marking f => markingCooperationRule f
  | .boundaryDetermination f e => finding "boundary-determination-claim" [possessionSource, equalDivisionSource, equitySource]
      f.disputedStrip "Konkreter Anspruch auf Grenzbestimmung ist rechtlich festgestellt."
      (.all [f.scope unprescribableSource,
        .fact "Der dazu passende Grenzbestimmungsanspruch besteht" e [unprescribableSource]])
  | .treeRemoval f => treeRemovalRule f
  | .treeCostClaim f e =>
    let b := treeEqualCostsRule f
    { b with guard := .all [b.guard,
        .fact "Konkreter Anspruch auf Kostenbeitrag nach § 923 Abs. 2 besteht"
          e [unprescribableSource]] }
  | .outsideListedClaims name => finding "boundary-outside-924" [] name "Eigenständig zu prüfender Anspruch." .bottom

def unprescribableClaimRule (f : NeighborClaim) : Branch String :=
  let branch := f.branch
  finding "boundary-neighbor-claim-unprescribable" (unprescribableSource :: branch.sources) branch.subject
    "Der bezeichnete nachbarrechtliche Anspruch unterliegt nach § 924 nicht der Verjährung."
    branch.guard

private def asOf : Tick := 30

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def pair : NeighborPair :=
  ⟨"Grenzvorgang P/Q", ⟨"Grundstück P", "A", .yes⟩, ⟨"Grundstück Q", "B", .yes⟩, .yes, asOf⟩

private def overbuild : Overbuild := {
  parcels := pair
  building := "Gebäude G"
  invadedPart := "Streifen U auf Q"
  builderAtCrossing := "O"
  crossing := occurred "Grenzüberschreitung" 10
  builderOwnedAtCrossing := .yes
  crossingDuringBuilding := .yes
  deliberate := .no
  grossNegligence := .no
  opposition := absent
}

private def objection (time : Tick) (timing : OppositionTime) : BoundaryOpposition :=
  ⟨occurred "Widerspruch" time, pair.id, .yes, timing⟩

private def access : AccessCase := {
  parcels := pair
  cause := .ordinary .no
  lacksNecessaryConnectionToPublicWay := .yes
  needConcernsProperUse := .yes
  useOfOtherPlotNecessary := .yes
  adjudicationRequired := .no
  judgment := absent
  accessRightOverThisPlotEstablished := .yes
  dateForValuingRent := closed (occurred "Maßgeblicher Zeitpunkt für die Notwegrente" 12)
}

private def severance : Severance :=
  ⟨occurred "Veräußerung" 8, pair.id, pair.first.id, pair.second.id, .yes, .yes⟩

private def severed : AccessCase := { access with cause := .soldPart, severance := closed severance }

private def accessJudgment : AccessCase := {
  access with
  adjudicationRequired := .yes
  judgment := closed ⟨occurred "Urteil" 18, pair.id, "Verbindung über Q", "Gerichtlich bestimmter Umfang W", .yes⟩
}

private def rent : RentCase := ⟨.overbuild overbuild, none, absent, .yes⟩

private def accessRent : RentCase := ⟨.access access, none, absent, .yes⟩

private def easement : LimitedInterest := ⟨"Dienstbarkeit L", pair.second.id, "D", .easement, .yes, .yes⟩

private def buildingRight : LimitedInterest := ⟨"Erbbaurecht E", pair.second.id, "E", .hereditaryBuildingRight, .yes, .yes⟩

private def rentEnded : RentCase :=
  { rent with removal := closed ⟨occurred "Überbau beseitigt" 26, pair.id, .yes⟩ }

private def rentWaiver : RentModificationCase := ⟨rent, .waiver, .yes, absent⟩

private def rentAmount : RentModificationCase :=
  ⟨rent, .agreedAmount, .yes, closed ⟨occurred "Rentenhöhe eingetragen" 24, pair.id, .agreedAmount, .yes⟩⟩

private def buyout : BuyoutCase := ⟨rent, occurred "Abkaufsverlangen" 20, pair.second.owner, pair.first.owner, overbuild.invadedPart, absent⟩

private def transferredStrip : BuyoutCase :=
  { buyout with transfer := closed ⟨occurred "Eigentumsübergang" 25, pair.id, buyout.strip, buyout.fromPayer, .yes⟩ }

private def marking : BoundaryMarking := {
  parcels := pair
  boundary := "Festgestellte Grenze P/Q"
  action := .setPermanentMarks
  legalBoundaryIdentified := .yes
  requiresFixedMarking := .yes
  stateLawProvidesProcedure := .yes
  costForThisMarking := .yes
  costAllocation := .noOtherAgreement
}

private def confusion : BoundaryUncertainty := {
  parcels := pair
  disputedStrip := "Streitige Fläche U"
  confusionEstablished := .yes
  correctBoundaryUndeterminable := .yes
  possession := .ascertained "Besitzstand M" .yes
  preliminaryBoundaryConflictsWithFindings := .no
}

private def noPossession : BoundaryUncertainty := { confusion with possession := .unascertainable }

private def equitable : BoundaryUncertainty := {
  confusion with
  preliminaryBoundaryConflictsWithFindings := .yes
  equitableBoundary := some "Grenze nach feststehenden Grundstücksgrößen"
  equitableAccountingForFindings := .yes
}

private def facility : BoundaryFacility := ⟨pair, "Grenzmauer M", .wall, .yes, .yes, .no, .yes⟩

private def facilityUse : FacilityUseCase := ⟨facility, pair.first.owner, .yes, .no⟩

private def facilityChange : FacilityChangeCase :=
  ⟨facility, .modification, .yes, ⟨pair.first.owner, .yes, .yes⟩, ⟨pair.second.owner, .yes, .no⟩⟩

private def tree : BoundaryPlantCase := {
  parcels := pair
  plant := "Grenzbaum T"
  kind := .tree
  onTheLegalBoundary := .yes
  requester := pair.first.owner
  removalDemanded := .yes
  servesAsBoundaryMarker := .no
  replaceableBySuitableMarker := .unknown
  fruitsInQuestion := .yes
  actualRemovalCostsIdentified := .yes
  waiver := absent
  separation := absent
}

private def waiver : PlantWaiver := ⟨occurred "Verzicht" 22, tree.plant, pair.second.owner, .yes⟩

private def waivedTree : BoundaryPlantCase := { tree with waiver := closed waiver }

private def separatedTree : BoundaryPlantCase := { tree with separation := closed (occurred "Trennung infolge Fällung" 26) }

private def protectedNeighborContext : LandOwnershipAndImmissions.NeighborContext :=
  ⟨pair.first, pair.second.id, .yes, asOf⟩

private def thirdPartyInstallation : LandOwnershipAndImmissions.InstallationCase := {
  context := protectedNeighborContext
  id := "Anlage vor Herstellung"
  kind := .installation
  stage := .intended
  responsibleParty := pair.second.owner
  responsibility := .yes
  comesFromExistenceOrUse := .yes
  unlawfulImmission := .yes
  predictionCertain := .yes
}

private def hazard : LandOwnershipAndImmissions.HazardCase := {
  context := protectedNeighborContext
  work := "Gebäude H"
  kind := .building
  mode := .collapse
  connectedToNeighbor := .yes
  damageToParcelThreatening := .yes
  responsible := pair.second.owner
  responsibilityBasis := .landPossessor836
  wouldBeLiableUnderChosenBasis := .yes
  precautionNecessary := .yes
}

private def excavation : LandOwnershipAndImmissions.ExcavationCase :=
  ⟨protectedNeighborContext, "Vertiefung V", .yes, .yes, .no⟩

theorem overbuildCases :
    (overbuildToleranceRule overbuild).supported = true ∧
    (overbuildToleranceRule { overbuild with deliberate := .yes }).guard.established false = true ∧
    (overbuildToleranceRule { overbuild with grossNegligence := .yes }).guard.established false = true ∧
    (timelyOppositionRule { overbuild with opposition := closed (objection 8 .unknown) }).supported = true ∧
    (overbuildToleranceRule { overbuild with opposition := closed (objection 8 .late) }).guard.established false = true ∧
    (oppositionOrderProblemRule { overbuild with opposition := closed (objection 8 .late) }).supported = true ∧
    unresolved (overbuildToleranceRule { overbuild with opposition := closed (objection 10 .promptlyAfter) }) = true ∧
    (overbuildToleranceRule { overbuild with opposition := closed (objection 11 .promptlyAfter) }).guard.established false = true ∧
    (overbuildToleranceRule { overbuild with opposition := closed (objection 15 .late) }).supported = true ∧
    unresolved (overbuildToleranceRule { overbuild with opposition := {} }) = true := by decide

theorem rentCases :
    (rentEntitlementRule rent).supported = true ∧ (valuationTimeRule rent).eventAt = some 10 ∧
    (rentPartiesRule rent).supported = true ∧ (annualRentRule rent).supported = true ∧
    (rentPriorityRule rent).supported = true ∧ (rentExtinctionRule rentEnded).eventAt = some 26 ∧
    (rentEntitlementRule rentEnded).guard.established false = true ∧ (unregisteredRentRule rent).supported = true ∧
    (rentModificationRequiresEntryRule rentWaiver).supported = true ∧
    (rentModificationEntryRule rentWaiver).guard.established false = true ∧
    (rentModificationEntryRule rentAmount).supported = true ∧ (realChargeReferenceRule rent).supported = true := by decide

theorem buyoutAndLimitedRightCases :
    (buyoutRule buyout).eventAt = some 10 ∧ (purchaseReferenceRule buyout).supported = true ∧
    (rentUntilTransferRule buyout).supported = true ∧
    (rentUntilTransferRule transferredStrip).guard.established false = true ∧
    unresolved (rentUntilTransferRule { buyout with transfer := {} }) = true ∧
    (buyoutRule { buyout with rent := accessRent }).guard.established false = true ∧
    (limitedRightRule { rent with beneficiaryRight := some easement }).supported = true ∧
    (limitedRightRule { rent with beneficiaryRight := some buildingRight }).supported = true ∧
    (limitedRightRule { accessRent with beneficiaryRight := some easement }).supported = true := by decide

theorem accessCases :
    (accessToleranceRule access).supported = true ∧
    (accessToleranceRule { access with lacksNecessaryConnectionToPublicWay := .no }).guard.established false = true ∧
    (accessJudgmentNeededRule accessJudgment).supported = true ∧ (accessJudgmentRule accessJudgment).eventAt = some 18 ∧
    (rentEntitlementRule accessRent).supported = true ∧ (accessRentReferenceRule accessRent).supported = true ∧
    (valuationTimeRule accessRent).eventAt = some 12 ∧
    (arbitraryDisconnectionRule { access with cause := .ordinary .yes }).supported = true ∧
    (accessToleranceRule { access with cause := .ordinary .yes }).guard.established false = true ∧
    (severanceDutyRule severed false).supported = true ∧
    (severanceDutyRule { severed with cause := .soldFormerlyCommonPlot } true).supported = true ∧
    (severanceDutyRule { severed with severance := closed { severance with formerLinkPlot := "Grundstück R" } } false).guard.established false = true := by decide

theorem markingAndBoundaryCases :
    (markingCooperationRule marking).supported = true ∧
    (markingCooperationRule { marking with action := .restoreShiftedOrUnrecognizableMark, existingMarkShiftedOrUnrecognizable := .yes }).supported = true ∧
    (stateMarkingRule marking).supported = true ∧
    (localMarkingRule { marking with stateLawProvidesProcedure := .no, localCustomLegallyAscertained := .yes }).supported = true ∧
    unresolved (localMarkingRule { marking with stateLawProvidesProcedure := .unknown, localCustomLegallyAscertained := .yes }) = true ∧
    (markingCostsRule marking).supported = true ∧
    (markingCostsExceptionRule { marking with costAllocation := .different "Kostenzusage" "A" .yes }).supported = true ∧
    (possessionBoundaryRule confusion).supported = true ∧ (equalDivisionRule noPossession).supported = true ∧
    unresolved (equalDivisionRule { confusion with possession := .unknown }) = true ∧
    (equitableBoundaryRule equitable).supported = true ∧ (possessionBoundaryRule equitable).guard.established false = true := by decide

theorem facilityCases :
    (jointUsePresumptionRule facility).supported = true ∧
    (jointUsePresumptionRule { facility with outwardSignsOfSoleOwnership := .yes }).guard.established false = true ∧
    unresolved (facilityUseRule { facilityUse with facility := { facility with jointRightActuallyExists := .unknown } }) = true ∧
    (facilityUseRule facilityUse).supported = true ∧
    (facilityUseRule { facilityUse with impairsOthersConcurrentUse := .yes }).guard.established false = true ∧
    (facilityCostRule facility .yes).supported = true ∧
    (facilityChangeProhibitionRule facilityChange).supported = true ∧
    (facilityChangeProhibitionRule { facilityChange with second := { facilityChange.second with consentToThisChange := .yes } }).guard.established false = true ∧
    (communityReferenceRule facility).supported = true := by decide

theorem boundaryPlantCases :
    (treeFruitRule tree).supported = true ∧ (treeEqualAfterSeparationRule separatedTree).supported = true ∧
    (treeRemovalRule tree).supported = true ∧ (treeRemovalRule separatedTree).guard.established false = true ∧
    (treeEqualCostsRule tree).supported = true ∧ (treeEqualCostsRule separatedTree).supported = true ∧
    (waiverCostsRule waivedTree).supported = true ∧ (treeEqualCostsRule waivedTree).guard.established false = true ∧
    (soleAfterSeparationRule waivedTree).guard.established false = true ∧
    (soleAfterSeparationRule { separatedTree with waiver := closed waiver }).eventAt = some 26 ∧
    (treeEqualCostsRule { separatedTree with waiver := closed { waiver with observation := occurred "Verzicht" 29 } }).supported = true ∧
    (waiverCostsRule { separatedTree with waiver := closed { waiver with observation := occurred "Verzicht" 29 } }).guard.established false = true ∧
    (treeMarkerExceptionRule { tree with servesAsBoundaryMarker := .yes, replaceableBySuitableMarker := .no }).supported = true ∧
    (treeRemovalRule { tree with servesAsBoundaryMarker := .yes, replaceableBySuitableMarker := .no }).guard.established false = true ∧
    (shrubReferenceRule { tree with kind := .shrub }).supported = true := by decide

theorem unprescribableCases :
    (unprescribableClaimRule (.preventInstallation thirdPartyInstallation)).supported = true ∧
    (unprescribableClaimRule (.precaution hazard)).supported = true ∧
    (unprescribableClaimRule (.groundSupport excavation .yes)).supported = true ∧
    unresolved (unprescribableClaimRule (.groundSupport excavation .unknown)) = true ∧
    (unprescribableClaimRule (.buyout buyout)).supported = true ∧
    (unprescribableClaimRule (.continuedRentUnder915 buyout)).supported = true ∧
    (unprescribableClaimRule (.access access)).supported = true ∧
    (unprescribableClaimRule (.severedAccess severed false)).supported = true ∧
    (unprescribableClaimRule (.marking marking)).supported = true ∧
    (unprescribableClaimRule (.boundaryDetermination equitable .yes)).supported = true ∧
    (unprescribableClaimRule (.treeRemoval tree)).supported = true ∧
    (unprescribableClaimRule (.outsideListedClaims "Notwegrente nach § 917 Abs. 2")).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id, description, findings, asOf := some asOf }

private def overbuildDemo (id description : String) (f : Overbuild) : PackageCase :=
  demo id description [overbuildToleranceRule f, timelyOppositionRule f]

private def rentDemo (id description : String) (f : RentCase) : PackageCase :=
  demo id description [rentEntitlementRule f, valuationTimeRule f, rentPartiesRule f,
    annualRentRule f, rentPriorityRule f, rentExtinctionRule f, unregisteredRentRule f,
    realChargeReferenceRule f, limitedRightRule f, accessRentReferenceRule f]

private def accessDemo (id description : String) (f : AccessCase) : PackageCase :=
  demo id description [accessToleranceRule f, arbitraryDisconnectionRule f, accessJudgmentNeededRule f,
    accessJudgmentRule f, severanceDutyRule f false, severanceDutyRule f true]

private def buyoutDemo (id description : String) (f : BuyoutCase) : PackageCase :=
  demo id description [buyoutRule f, purchaseReferenceRule f, rentUntilTransferRule f]

private def modificationDemo (id description : String) (f : RentModificationCase) : PackageCase :=
  demo id description [rentModificationRequiresEntryRule f, rentModificationEntryRule f]

private def markingDemo (id description : String) (f : BoundaryMarking) : PackageCase :=
  demo id description [markingCooperationRule f, stateMarkingRule f, localMarkingRule f,
    markingCostsRule f, markingCostsExceptionRule f]

private def boundaryDemo (id description : String) (f : BoundaryUncertainty) : PackageCase :=
  demo id description [possessionBoundaryRule f, equalDivisionRule f, equitableBoundaryRule f]

private def treeDemo (id description : String) (f : BoundaryPlantCase) : PackageCase :=
  demo id description [treeFruitRule f, treeEqualAfterSeparationRule f, treeRemovalRule f,
    treeMarkerExceptionRule f, treeEqualCostsRule f, waiverCostsRule f, soleAfterSeparationRule f, shrubReferenceRule f]

private def constructionAndRentCases : List PackageCase := [
  overbuildDemo "GN-UEBERBAU-ENTSCHULDIGT" "Der damalige Eigentümer O überschreitet bei Errichtung des Gebäudes zu t=10 die Grenze. Vorsatz, grobe Fahrlässigkeit und rechtzeitiger Widerspruch sind ausdrücklich ausgeschlossen."
    overbuild,
  overbuildDemo "GN-UEBERBAU-VORSATZ" "Die Grenzüberschreitung bei Errichtung ist belegt. O handelt vorsätzlich."
    { overbuild with deliberate := .yes },
  overbuildDemo "GN-UEBERBAU-GROB-FAHRLAESSIG" "Die Grenzüberschreitung bei Errichtung ist belegt. Grobe Fahrlässigkeit des O ist festgestellt."
    { overbuild with grossNegligence := .yes },
  overbuildDemo "GN-UEBERBAU-WIDERSPRUCH-VORHER" "Der betroffene Nachbar widerspricht bei t=8 vor der Grenzüberschreitung bei t=10."
    { overbuild with opposition := closed (objection 8 .unknown) },
  let f := { overbuild with opposition := closed (objection 8 .late) }
  demo "GN-UEBERBAU-WIDERSPRUCH-WIDERSPRECHENDE-EINORDNUNG" "Der Widerspruch bei t=8 liegt nachweislich vor der Grenzüberschreitung bei t=10. Eine Angabe zum nachfolgenden Widerspruch bezeichnet ihn dennoch als verspätet."
    [overbuildToleranceRule f, timelyOppositionRule f, oppositionOrderProblemRule f],
  overbuildDemo "GN-UEBERBAU-WIDERSPRUCH-GLEICHE-ZEITMARKE" "Widerspruch und Grenzüberschreitung tragen dieselbe Zeitmarke. Die rechtlich maßgebliche Reihenfolge bleibt ungeklärt."
    { overbuild with opposition := closed (objection 10 .promptlyAfter) },
  overbuildDemo "GN-UEBERBAU-WIDERSPRUCH-SOFORT" "Der betroffene Nachbar widerspricht nach der Grenzüberschreitung. Sein Widerspruch ist als sofort rechtlich eingeordnet."
    { overbuild with opposition := closed (objection 11 .promptlyAfter) },
  overbuildDemo "GN-UEBERBAU-WIDERSPRUCH-SPAET" "Der einzige festgestellte Widerspruch ist rechtlich als verspätet eingeordnet."
    { overbuild with opposition := closed (objection 15 .late) },
  overbuildDemo "GN-UEBERBAU-WIDERSPRUCH-OFFEN" "Ob der betroffene Nachbar vor oder sofort nach der Grenzüberschreitung widersprochen hat, bleibt offen."
    { overbuild with opposition := {} },
  rentDemo "GN-UEBERBAURENTE" "Der entschuldigte Überbau besteht fort. Die Grenze wurde zu t=10 überschritten. A und B sind im Bewertungszeitpunkt die Eigentümer. A ist der Nachfolger des damaligen Eigentümers O."
    rent,
  rentDemo "GN-UEBERBAURENTE-ERLOSCHEN" "Der bezeichnete Überbau wurde zu t=26 vollständig beseitigt. Die Geldrente bestand bis dahin fort."
    rentEnded,
  rentDemo "GN-UEBERBAURENTE-DIENSTBARKEIT" "Durch den entschuldigten Überbau wird die bestehende Dienstbarkeit des D auf dem Nachbargrundstück beeinträchtigt."
    { rent with beneficiaryRight := some easement },
  rentDemo "GN-UEBERBAURENTE-ERBBAURECHT" "Durch den entschuldigten Überbau wird ein bestehendes Erbbaurecht des E auf dem Nachbargrundstück beeinträchtigt."
    { rent with beneficiaryRight := some buildingRight },
  rentDemo "GN-UEBERBAURENTE-DRITTSCHUTZ-OFFEN" "Ob der Überbau Ds bestehende Dienstbarkeit tatsächlich beeinträchtigt, bleibt offen."
    { rent with beneficiaryRight := some { easement with impairedByThisInterference := .unknown } },
  modificationDemo "GN-RENTENVERZICHT-NUR-ERKLAERUNG" "Der Rentenberechtigte erklärt den Verzicht. Eine passende Grundbucheintragung fehlt nachweislich."
    rentWaiver,
  modificationDemo "GN-RENTENHOEHE-EINGETRAGEN" "Die Rentenhöhe ist vertraglich festgelegt und die konkret passende Grundbucheintragung ist belegt."
    rentAmount,
  modificationDemo "GN-RENTENHOEHE-FALSCHER-EINTRAG" "Die Akte weist nur einen Eintrag zu einem Verzicht auf. Zu prüfen ist die Eintragung der vertraglich vereinbarten Rentenhöhe."
    { rentAmount with entry := closed ⟨occurred "Verzicht eingetragen" 24, pair.id, .waiver, .yes⟩ },
  buyoutDemo "GN-ABKAUF" "B verlangt bei bestehender Überbaurente von A den Abkauf des überbauten Streifens. Eine Eigentumsübertragung ist noch nicht erfolgt."
    buyout,
  buyoutDemo "GN-ABKAUF-EIGENTUM-UEBERTRAGEN" "Der Abkauf wurde verlangt. Der bezeichnete Streifen ist zu t=25 wirksam in As Eigentum übertragen worden."
    transferredStrip,
  buyoutDemo "GN-ABKAUF-EIGENTUM-OFFEN" "Der Abkauf wurde verlangt. Ob und wann der Streifen wirksam übertragen wurde, ist offen."
    { buyout with transfer := {} },
  buyoutDemo "GN-ABKAUF-NOTWEG" "Die als Ausgangspunkt bezeichnete Geldrente beruht auf einem Notweg."
    { buyout with rent := accessRent }]

private def accessAndMarkingCases : List PackageCase := [
  accessDemo "GN-NOTWEG" "P fehlt die zur ordnungsmäßigen Benutzung erforderliche Verbindung mit dem öffentlichen Weg. Die Benutzung von Q ist für diese Verbindung rechtlich notwendig."
    access,
  accessDemo "GN-NOTWEG-MANGEL-BEHOBEN" "P hat inzwischen eine zur ordnungsmäßigen Benutzung ausreichende Verbindung mit dem öffentlichen Weg."
    { access with lacksNecessaryConnectionToPublicWay := .no },
  accessDemo "GN-NOTWEG-URTEIL" "Richtung und Umfang des rechtlich erforderlichen Notwegs über Q sind durch das erforderliche wirksame Urteil festgelegt."
    accessJudgment,
  accessDemo "GN-NOTWEG-URTEIL-STEHT-AUS" "Der Anspruch auf den Notweg ist belegt. Die erforderliche gerichtliche Festlegung von Richtung und Umfang steht noch aus."
    { accessJudgment with judgment := absent },
  rentDemo "GN-NOTWEGRENTE" "Der bestimmte Notweg für P führt über Q. Die Zeitmarke für die Notwegrente ist rechtlich festgestellt."
    accessRent,
  rentDemo "GN-NOTWEGRENTE-DRITTBERECHTIGTER" "Der bestimmte Notweg führt über Q und beeinträchtigt dort Ds festgestellte Dienstbarkeit."
    { accessRent with beneficiaryRight := some easement },
  accessDemo "GN-NOTWEG-WILLKUER" "A hat die bisherige Verbindung durch eine rechtlich als willkürlich eingeordnete Handlung aufgehoben."
    { access with cause := .ordinary .yes },
  accessDemo "GN-NOTWEG-TEILVERKAUF" "Der veräußerte oder zurückbehaltene Teil P ist durch den wirksamen Teilverkauf abgeschnitten. Die bisherige Verbindung führte über den anderen Teil Q."
    severed,
  accessDemo "GN-NOTWEG-MEHRERE-GRUNDSTUECKE" "Von zwei bis dahin demselben Eigentümer gehörenden Grundstücken wird eines veräußert. P wird dadurch abgeschnitten, die bisherige Verbindung führte über Q."
    { severed with cause := .soldFormerlyCommonPlot },
  accessDemo "GN-NOTWEG-FALSCHER-TEIL" "Die Verbindung des abgeschnittenen Teils führte bisher über R. Der geprüfte Anspruch richtet sich gegen den Eigentümer von Q."
    { severed with severance := closed { severance with formerLinkPlot := "Grundstück R" } },
  markingDemo "GN-ABMARKUNG-FEST" "Die rechtliche Grenze ist festgestellt. Ein Eigentümer verlangt Mitwirkung an festen Grenzzeichen. Einschlägige landesgesetzliche Abmarkungsvorschriften sind belegt."
    marking,
  markingDemo "GN-ABMARKUNG-WIEDERHERSTELLUNG" "Das vorhandene Grenzzeichen ist verrückt oder unkenntlich. Das Fehlen einschlägiger landesgesetzlicher Bestimmungen sowie die Ortsüblichkeit sind festgestellt."
    { marking with
      action := .restoreShiftedOrUnrecognizableMark
      existingMarkShiftedOrUnrecognizable := .yes
      stateLawProvidesProcedure := .no
      localCustomLegallyAscertained := .yes },
  markingDemo "GN-ABMARKUNG-VERFAHREN-OFFEN" "Die Ortsüblichkeit ist geklärt. Ob einschlägige gesetzliche Verfahrensregeln gelten, bleibt offen."
    { marking with stateLawProvidesProcedure := .unknown, localCustomLegallyAscertained := .yes },
  markingDemo "GN-ABMARKUNG-KOSTEN-ABWEICHEND" "Die Parteien haben für genau die Abmarkung eine wirksame abweichende Kostentragung zulasten A vereinbart."
    { marking with costAllocation := .different "Kostenzusage A/B" "A" .yes },
  boundaryDemo "GN-GRENZE-BESITZSTAND" "Die rechtlich richtige Grenze ist nicht ermittelbar. Der Besitzstand ist festgestellt und die übrigen ermittelten Umstände stimmen mit der daraus folgenden Grenze überein."
    confusion,
  boundaryDemo "GN-GRENZE-GLEICHE-FLAECHE" "Die richtige Grenze und der Besitzstand sind nachweislich nicht feststellbar. Eine abweichende Festlegung aus Billigkeitsgründen ist ausgeschlossen."
    noPossession,
  boundaryDemo "GN-GRENZE-BESITZ-OFFEN" "Ob der Besitzstand rechtlich ermittelbar ist, steht noch aus."
    { confusion with possession := .unknown },
  boundaryDemo "GN-GRENZE-BILLIGKEIT" "Die Grenze nach festgestelltem Besitzstand würde den bekannten Grundstücksgrößen widersprechen. Eine nach Billigkeit ermittelte Grenze ist belegt."
    equitable]

private def facilityAndPlantCases : List PackageCase := [
  demo "GN-GRENZANLAGE-VERMUTUNG" "Eine Mauer trennt die Nachbargrundstücke zum Vorteil beider. Äußere Anzeichen einer alleinigen Zuordnung fehlen nachweislich. Die tatsächliche gemeinsame Berechtigung bleibt gesondert offen."
    [jointUsePresumptionRule { facility with jointRightActuallyExists := .unknown },
      facilityUseRule { facilityUse with facility := { facility with jointRightActuallyExists := .unknown } }],
  demo "GN-GRENZANLAGE-AEUSSERE-MERKMALE" "Äußere Merkmale weisen auf Alleineigentum eines der Nachbarn hin."
    [jointUsePresumptionRule { facility with outwardSignsOfSoleOwnership := .yes }],
  demo "GN-GRENZANLAGE-MITBENUTZUNG" "Die gemeinsame Benutzungsberechtigung steht fest. A will die Mauer nach ihrer Beschaffenheit benutzen und Bs Mitbenutzung bleibt gewahrt."
    [facilityUseRule facilityUse, communityReferenceRule facility],
  demo "GN-GRENZANLAGE-MITBENUTZUNG-BEEINTRAECHTIGT" "A plant eine Benutzung, die Bs festgestellte Mitbenutzung beeinträchtigt."
    [facilityUseRule { facilityUse with impairsOthersConcurrentUse := .yes }],
  demo "GN-GRENZANLAGE-UNTERHALTUNG" "Die gemeinsame Benutzungsberechtigung und der konkrete Unterhaltungsposten sind festgestellt."
    [facilityCostRule facility .yes],
  demo "GN-GRENZANLAGE-AENDERUNG-OHNE-ZUSTIMMUNG" "B hat ein festgestelltes Interesse am Fortbestand der Grenzanlage und hat der Änderung ausdrücklich nicht zugestimmt."
    [facilityChangeProhibitionRule facilityChange],
  demo "GN-GRENZANLAGE-AENDERUNG-MIT-ZUSTIMMUNG" "Beide am Fortbestand interessierten Nachbarn stimmen genau dieser Änderung zu."
    [facilityChangeProhibitionRule { facilityChange with second := { facilityChange.second with consentToThisChange := .yes } }],
  treeDemo "GN-GRENZBAUM-FRUECHTE-KOSTEN" "Der Baum steht auf der Grenze. Die Früchte sind zugeordnet. Der verlangten Beseitigung steht kein Grenzzeichen entgegen und ein Verzicht fehlt nachweislich."
    tree,
  treeDemo "GN-GRENZBAUM-TRENNUNG-HAELFTEN" "Ein Grenzbaum wurde ohne Verzicht eines der Nachbarn gefällt. Die Trennung ist festgestellt."
    separatedTree,
  treeDemo "GN-GRENZBAUM-VERZICHT-VOR-TRENNUNG" "A verlangt Beseitigung des Grenzbaums. B verzichtet wirksam auf sein Recht am Baum. Die Trennung ist noch nicht erfolgt."
    waivedTree,
  treeDemo "GN-GRENZBAUM-TRENNUNG-NACH-VERZICHT" "B verzichtet zuerst wirksam auf sein Recht am Grenzbaum. Der auf Verlangen des A gefällte Baum ist zu t=26 getrennt."
    { separatedTree with waiver := closed waiver },
  treeDemo "GN-GRENZBAUM-VERZICHT-NACH-TRENNUNG" "Der Grenzbaum ist bereits zu t=26 getrennt. Der Verzicht des B erfolgt erst zu t=29."
    { separatedTree with waiver := closed { waiver with observation := occurred "Verzicht" 29 } },
  treeDemo "GN-GRENZBAUM-GRENZZEICHEN" "Der Baum dient als Grenzzeichen. Nach den Umständen ist ein anderes zweckmäßiges Grenzzeichen ausgeschlossen."
    { tree with servesAsBoundaryMarker := .yes, replaceableBySuitableMarker := .no },
  treeDemo "GN-GRENZBAUM-GRENZZEICHEN-ERSETZBAR" "Der Baum dient als Grenzzeichen. Unter den konkret festgestellten Umständen ist ein zweckmäßiger Ersatz möglich."
    { tree with servesAsBoundaryMarker := .yes, replaceableBySuitableMarker := .yes },
  treeDemo "GN-GRENZSTRAUCH" "Ein Strauch steht auf der Grenze. Die bezeichneten Früchte und die entsprechende Beseitigungsfrage werden geprüft."
    { tree with plant := "Grenzstrauch S", kind := .shrub }]

private def limitationsCases : List PackageCase := [
  demo "GN-924-ANLAGE" "Der konkret gestützte Anspruch zur Verhinderung der Herstellung einer Anlage nach § 907 wird auf Verjährbarkeit geprüft."
    [unprescribableClaimRule (.preventInstallation thirdPartyInstallation)],
  demo "GN-924-EINSTURZ" "Der gestützte Anspruch auf eine erforderliche Vorkehrung nach § 908 wird auf Verjährbarkeit geprüft."
    [unprescribableClaimRule (.precaution hazard)],
  demo "GN-924-VERTIEFUNG" "Die Vertiefung ist nach § 909 unzulässig. Der darauf beruhende konkrete Anspruch ist eigenständig rechtlich festgestellt."
    [unprescribableClaimRule (.groundSupport excavation .yes)],
  demo "GN-924-VERTIEFUNG-ANSPRUCH-OFFEN" "Die Vertiefung ist nach § 909 unzulässig. Ob daraus im Sachverhalt der konkret geltend gemachte Anspruch besteht, ist offen."
    [unprescribableClaimRule (.groundSupport excavation .unknown)],
  demo "GN-924-ABKAUF" "Der Anspruch aus der ausgeübten Abkaufsbefugnis nach § 915 ist festgestellt."
    [unprescribableClaimRule (.buyout buyout)],
  demo "GN-924-NOTWEG" "Die konkret gestützte Duldungspflicht nach § 917 Abs. 1 wird auf Verjährbarkeit geprüft."
    [unprescribableClaimRule (.access access)],
  demo "GN-924-TEILVERKAUF" "Der Notweganspruch nach § 918 Abs. 2 wegen abgeschnittener Verbindung ist festgestellt."
    [unprescribableClaimRule (.severedAccess severed false)],
  demo "GN-924-ABMARKUNG" "Der Anspruch auf Mitwirkung bei der Abmarkung nach § 919 ist festgestellt."
    [unprescribableClaimRule (.marking marking)],
  demo "GN-924-GRENZBESTIMMUNG" "Der einschlägige Anspruch im Grenzbestimmungsfall nach § 920 ist rechtlich festgestellt."
    [unprescribableClaimRule (.boundaryDetermination equitable .yes)],
  demo "GN-924-GRENZBAUM" "Der Anspruch auf Beseitigung des Grenzbaums nach § 923 Abs. 2 ist festgestellt."
    [unprescribableClaimRule (.treeRemoval tree)],
  demo "GN-924-NOTWEGRENTE" "Der geprüfte Gegenstand ist eine Notwegrente nach § 917 Abs. 2."
    [rentEntitlementRule accessRent, unprescribableClaimRule (.outsideListedClaims "Notwegrente nach § 917 Abs. 2")]]

def package : Package := {
  id := "boundary-relations"
  title := "Überbau, Notweg, Grenzabmarkung und Grenzanlagen (§§ 912–924 BGB)"
  cases := constructionAndRentCases ++ accessAndMarkingCases ++ facilityAndPlantCases ++ limitationsCases
}

end GermanLegalLean.BGB.BoundaryRelations
