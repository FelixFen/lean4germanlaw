import GermanLegalLean.Statutes.BGB.FractionalPartitionDemand

namespace GermanLegalLean.BGB.FractionalPartitionDistribution

open FractionalCommunity FractionalPartitionDemand
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)
open SuretyAgreement (fact gap)

abbrev naturalSource := "bgb.752.1.partition_in_kind_when_equal_kind_and_proportional_without_loss_of_value"
abbrev drawSource := "bgb.752.2.equal_parts_are_distributed_by_lot"
abbrev saleSource := "bgb.753.1.1.sale_and_distribution_if_partition_in_kind_is_excluded"
abbrev landSaleSource := "bgb.753.1.1.real_property_is_sold_by_compulsory_auction"
abbrev internalSaleSource := "bgb.753.1.2.auction_among_participants_if_sale_to_third_parties_is_unlawful"
abbrev retrySource := "bgb.753.2.1.each_participant_can_demand_repeat_of_an_unsuccessful_sale_attempt"
abbrev retryCostsSource := "bgb.753.2.1.requesting_participant_bears_costs_of_the_unsuccessful_repeat"
abbrev claimsSaleSource := "bgb.754.1.sale_of_common_claim_only_when_not_yet_collectible"
abbrev claimsCollectionSource := "bgb.754.2.each_participant_may_demand_joint_collection_when_collectible"
abbrev noLimitSource := "bgb.758.1.partition_claim_is_not_subject_to_limitation"

structure NaturalPortion where
  id : String
  targetShare : String
  /-- The normalized, legally comparable quantity used in this plan. -/
  comparableQuantity : Rat
  assessedValue : Nat
  deriving Repr

structure NaturalPlan where
  key : CommunityKey
  atTime : Tick
  planId : String
  portions : List NaturalPortion
  existingOverallValue : Datum Nat
  legalCurrency : String
  coversAllCommonThings : Evidence := .unknown
  partsAreOfTheSameKind : Evidence := .unknown
  sameValuationBasis : Evidence := .unknown
  deriving Repr

def NaturalPlan.structureMatches (plan : NaturalPlan) (community : Community) : Guard :=
  let identities := plan.portions.map (·.id)
  let slots := plan.portions.map (·.targetShare)
  .all [.check "Aufteilungsplan, Bewertungsstichtag und Gegenstand sind bestimmt"
      (plan.key == community.key && plan.atTime == community.asOf && !plan.planId.isEmpty && !plan.legalCurrency.isEmpty),
    .check "Jeder gegenwärtige Teilhaber ist genau einem ausreichend bestimmten Teil als Quotensoll zugeordnet"
      (slots.length == community.members.length && slots.length == slots.eraseDups.length && slots.all community.members.contains &&
        identities.length == identities.eraseDups.length && !identities.any String.isEmpty),
    fact naturalSource "Der Teilhaberkreis ist vollständig festgestellt" (if community.rosterComplete == .no then .unknown else community.rosterComplete),
    fact naturalSource "Alle gemeinschaftlichen Gegenstände sind vom Plan vollständig und überschneidungsfrei erfasst" plan.coversAllCommonThings]

def NaturalPlan.feasible (plan : NaturalPlan) (community : Community) (regime allocationRegime : StatutoryReview)
    (shares : ShareReview) : Guard :=
  let totalMeasure := plan.portions.foldl (fun sum portion => sum + portion.comparableQuantity) (0 : Rat)
  let totalValue := plan.portions.foldl (fun sum portion => sum + portion.assessedValue) 0
  let quantification := plan.portions.map fun portion => .all [
    .check "Der betrachtete Teil hat ein positives vergleichbares Maß" (0 < portion.comparableQuantity),
    (shares.apportioned community allocationRegime portion.targetShare).checked
      ("Anteil der als Quotensoll betrachteten Person " ++ portion.targetShare) [naturalSource] fun expected =>
        .all [.check s!"Teil {portion.id} mit Maß {portion.comparableQuantity} entspricht der Quote {expected}"
            (portion.comparableQuantity == totalMeasure * expected),
          .check s!"Wert {portion.assessedValue} des Teils {portion.id} entspricht der Quote {expected} am Gesamtwert"
            (mkRat portion.assessedValue 1 == mkRat totalValue 1 * expected)]]
  .all ([regime.fractionalRegime community .dissolution, plan.structureMatches community,
    fact naturalSource "Die konkret vorgesehenen Teile sind gleichartig und nach dem angegebenen Maß vergleichbar" plan.partsAreOfTheSameKind,
    fact naturalSource "Gesamtwert vor der Teilung und Einzelwerte beruhen auf vergleichbarer Prüfung" plan.sameValuationBasis,
    plan.existingOverallValue.checked "Ausgangswert der gemeinschaftlichen Gegenstände" [naturalSource] fun before =>
      .check s!"Gesamtwert nach der Teilung ({totalValue}) erreicht den Ausgangswert ({before})" (before ≤ totalValue)] ++ quantification)

structure NaturalImpossibility where
  key : CommunityKey
  atTime : Tick
  assessment : String
  concludedNoEligibleDivision : Evidence := .unknown
  deriving Repr

inductive NaturalReview where
  | plan (division : NaturalPlan)
  | impossibility (search : NaturalImpossibility)
  | unknown | disputed
  deriving Repr

def NaturalReview.canDivide (review : NaturalReview) (community : Community) (regime allocationRegime : StatutoryReview)
    (shares : ShareReview) : Guard := match review with
  | .plan proposal =>
    let exact := proposal.feasible community regime allocationRegime shares
    if exact.established false then gap naturalSource "Der konkrete Plan scheitert. Weitere Möglichkeiten zur Naturalteilung sind zu prüfen."
    else exact
  | .impossibility search =>
    if search.key != community.key || search.atTime != community.asOf || search.assessment.isEmpty then
      gap naturalSource "Gesamtergebnis zur Naturalteilung genau dieser Gemeinschaft am Prüfzeitpunkt"
    else fact naturalSource "Naturalteilung wurde über die relevanten Alternativen hinweg ausgeschlossen"
      (uncertainCompleteness search.concludedNoEligibleDivision)
  | .unknown => gap naturalSource "Ob die konkret gemeinschaftlichen Gegenstände in Natur geteilt werden können"
  | .disputed => fact naturalSource "Möglichkeit der Naturalteilung ist streitig" .disputed

structure EqualPortions where
  key : CommunityKey
  planId : String
  first : String
  second : String
  examinedAt : Tick
  equalityAccordingToLegalComparison : Evidence := .unknown
  deriving Repr

def EqualPortions.requiresDraw (parts : EqualPortions) (plan : NaturalPlan) (community : Community)
    (regime allocationRegime : StatutoryReview) (ratios : ShareReview) : Guard :=
  let selected := plan.portions.filter fun portion => portion.id == parts.first || portion.id == parts.second
  .all [plan.feasible community regime allocationRegime ratios,
    .check "Zwei bestimmte, verschiedene Teile stammen aus diesem Teilungsplan zur maßgeblichen Zeit"
      (parts.key == plan.key && parts.planId == plan.planId && parts.examinedAt == plan.atTime && parts.first != parts.second),
    match selected with
    | [first,second] => .all [
      .check "Die zur Verteilung stehenden Teile entsprechen sich nach Maß und Wert"
        (first.comparableQuantity == second.comparableQuantity && first.assessedValue == second.assessedValue),
      fact drawSource "Gleichheit der Teile für die gesetzliche Verteilung ist rechtlich und tatsächlich bestätigt"
        parts.equalityAccordingToLegalComparison]
    | _ => gap drawSource "Die beiden zu verlosenden Teile sind vollständig und eindeutig im Plan ausgewiesen"]

inductive SaleAssetKind where
  | land | otherThing | claim | unknown | disputed
  deriving BEq, Repr

inductive SaleProcedure where
  | pledgeProcedure | compulsoryAuction | participantAuction
  deriving BEq, Repr

structure CollectionReview where
  key : CommunityKey
  claimId : String
  atTime : Tick
  claimOwnedJointly : Evidence := .unknown
  currentlyCollectible : Evidence := .unknown
  deriving Repr

def CollectionReview.collectible (r : CollectionReview) (community : Community) : Guard := .all [
  .check "Die konkrete gemeinschaftliche Forderung ist am maßgeblichen Zeitpunkt bezeichnet"
    (r.key == community.key && r.atTime == community.asOf && !r.claimId.isEmpty),
  fact claimsCollectionSource "Die abgegrenzte Forderung steht den Teilhabern gemeinschaftlich zu" r.claimOwnedJointly,
  fact claimsCollectionSource "Die konkret bezeichnete Forderung ist zum Prüfzeitpunkt bereits einziehbar" r.currentlyCollectible]

def CollectionReview.saleAllowedByCollectibility (r : CollectionReview) (community : Community) : Guard := .all [
  .check "Beurteilung betrifft genau diese gemeinschaftliche Forderung und den Verkaufszeitpunkt"
    (r.key == community.key && r.atTime == community.asOf && !r.claimId.isEmpty),
  fact claimsSaleSource "Die bezeichnete Forderung gehört der Gemeinschaft" r.claimOwnedJointly,
  .deny (fact claimsSaleSource "Die Forderung kann bereits eingezogen werden" r.currentlyCollectible)]

def CollectionReview.mayDemandJointCollection (r : CollectionReview) (request : MemberDemand) (community : Community)
    (regime : StatutoryReview) : Guard := .all [request.scope community regime, r.collectible community]

structure PartitionSale where
  key : CommunityKey
  asset : String
  atTime : Tick
  kind : SaleAssetKind
  belongsToCommunity : Evidence := .unknown
  classificationForThisAsset : Evidence := .unknown
  saleToThirdPartyPermitted : Evidence := .unknown
  collectibility : Option CollectionReview := none
  deriving Repr

def PartitionSale.scope (sale : PartitionSale) (community : Community) (regime : StatutoryReview) : Guard := .all [
  regime.fractionalRegime community .dissolution,
  .check "Teilungsveräußerung ist derselben Sache und demselben Stichtag zugeordnet"
    (sale.key == community.key && !sale.asset.isEmpty && sale.atTime == community.asOf),
  fact saleSource "Der konkret veräußerte Gegenstand steht der Gemeinschaft zu" sale.belongsToCommunity,
  fact saleSource "Die für die Verwertungsart maßgebliche Einordnung dieses Gegenstands ist belegt"
    sale.classificationForThisAsset]

def PartitionSale.procedureFor (sale : PartitionSale) (kind : SaleProcedure) (community : Community)
    (regime : StatutoryReview) : Guard :=
  let thirds := fact internalSaleSource "Die Veräußerung genau dieses Teilungsgegenstands an Dritte ist rechtlich statthaft"
    sale.saleToThirdPartyPermitted
  .all [sale.scope community regime,
    (match sale.kind with
    | .claim => match sale.collectibility with
      | some claim => if claim.claimId == sale.asset then claim.saleAllowedByCollectibility community
        else gap claimsSaleSource "Einziehbarkeit genau der zum Verkauf geprüften Forderung"
      | none => gap claimsSaleSource "Einziehbarkeit der gemeinschaftlichen Forderung"
    | .land | .otherThing => .top
    | .unknown => gap saleSource "Art des konkret zu veräußernden Gegenstands"
    | .disputed => fact saleSource "Einordnung des Gegenstands ist streitig" .disputed),
    match kind with
    | .pledgeProcedure => .all [thirds,.check "Der veräußerte Gegenstand ist eine andere Sache oder eine nicht einziehbare Forderung"
        (sale.kind == .otherThing || sale.kind == .claim)]
    | .compulsoryAuction => .all [thirds,.check "Der zu veräußernde Gegenstand ist ein Grundstück" (sale.kind == .land)]
    | .participantAuction => .deny thirds]

def PartitionSale.eligibleProcedure (sale : PartitionSale) (kind : SaleProcedure) (natural : NaturalReview)
    (community : Community) (regime allocationRegime : StatutoryReview) (ratios : ShareReview) : Guard := .all [
  .deny (natural.canDivide community regime allocationRegime ratios),sale.procedureFor kind community regime]

structure SaleResult where
  asset : String
  key : CommunityKey
  occurred : Occurrence
  procedure : SaleProcedure
  reviewedAt : Tick
  legalShareDate : Datum Tick
  legallyCompletedPartitionSale : Evidence := .unknown
  distributableNet : Datum Nat
  currency : String
  deriving Repr

structure SaleBasis where
  sale : PartitionSale
  natural : NaturalReview
  communityAtDecision : Community
  regimeAtDecision : StatutoryReview
  allocationRegimeAtDecision : StatutoryReview
  ratiosAtDecision : ShareReview
  deriving Repr

def SaleBasis.permits (basis : SaleBasis) (procedure : SaleProcedure) : Guard :=
  basis.sale.eligibleProcedure procedure basis.natural basis.communityAtDecision basis.regimeAtDecision
    basis.allocationRegimeAtDecision basis.ratiosAtDecision

def SaleResult.memberProceeds (saleResult : SaleResult) (basis : SaleBasis) (community : Community)
    (ratios : ShareReview) (allocationRegime : StatutoryReview) (member : String)
    (next : Rat → Guard) : Guard := .all [basis.permits saleResult.procedure,
  .check "Ausgeführte Veräußerung, Erlösgemeinschaft und Gegenstand sind einander zugeordnet"
    (saleResult.asset == basis.sale.asset && saleResult.key == basis.sale.key && basis.sale.key == community.key &&
      !saleResult.occurred.name.isEmpty && !saleResult.currency.isEmpty && basis.sale.atTime ≤ saleResult.occurred.atTime),
  saleResult.occurred.observed saleResult.reviewedAt "Durchgeführte Veräußerung desselben Gegenstands" [saleSource],
  saleResult.legalShareDate.checked "Rechtlich maßgeblicher Zeitpunkt der Anteile am Verteilungserlös" [saleSource] fun t =>
    .check "Teilhaberschaft und Anteile beziehen sich auf den festgestellten Zeitpunkt" (t == community.asOf && t ≤ saleResult.reviewedAt),
  fact saleSource "Die Veräußerung wurde rechtlich nach dem vorgegebenen Verfahren abgeschlossen" saleResult.legallyCompletedPartitionSale,
  community.membership member saleSource,
  saleResult.distributableNet.checked "Nach den einschlägigen Berichtigungen verbleibender Verteilungserlös" [saleSource] fun sum =>
    (ratios.apportioned community allocationRegime member).checked "Verteilungsquote des Teilhabers" [saleSource] fun fraction =>
      next (mkRat sum 1 * fraction)]

structure SaleAttempt where
  key : CommunityKey
  asset : String
  method : SaleProcedure
  completion : Occurrence
  legallyQualifyingAttempt : Evidence := .unknown
  succeeded : Evidence := .unknown
  deriving Repr

def SaleAttempt.unsuccessful (attempt : SaleAttempt) (community : Community) : Guard := .all [
  .check "Versuch betrifft den bezeichneten Teilungsgegenstand"
    (attempt.key == community.key && !attempt.asset.isEmpty && !attempt.completion.name.isEmpty),
  attempt.completion.observed community.asOf "Durchgeführter Verkaufsversuch" [retrySource],
  fact retrySource "Sachlich und verfahrensrechtlich berücksichtigungsfähiger Verkaufsversuch" attempt.legallyQualifyingAttempt,
  .deny (fact retrySource "Der Verkaufsversuch war tatsächlich erfolgreich" attempt.succeeded)]

def SaleAttempt.mayDemandRepeat (attempt : SaleAttempt) (request : MemberDemand) (community : Community)
    (regime : StatutoryReview) (currentSale : SaleBasis) (method : SaleProcedure) : Guard := .all [
  request.scope community regime, attempt.unsuccessful community,
  .check "Die erneute Verwertung betrifft denselben Gegenstand in der aktuellen Teilungsprüfung"
    (currentSale.sale.key == community.key && currentSale.sale.asset == attempt.asset &&
      currentSale.sale.atTime == community.asOf),
  currentSale.permits method]

structure RepeatFailure where
  previous : SaleAttempt
  repeated : SaleAttempt
  requestedBy : String
  request : Occurrence
  communityAtRequest : Community
  thisIsTheRequestedRepeat : Evidence := .unknown
  requestAfterFirstAtSharedMark : Evidence := .unknown
  repeatAfterRequestAtSharedMark : Evidence := .unknown
  incurredCosts : Datum Nat
  costsOfThisRepetition : Evidence := .unknown
  currency : String
  deriving Repr

def RepeatFailure.costDuty (record : RepeatFailure) (atFailure : Community) (regime : StatutoryReview) : Guard := .all [
  regime.fractionalRegime atFailure .dissolution,
  .check "Wiederholte Veräußerung betrifft denselben Gegenstand und ein bestimmtes Wiederholungsverlangen"
    (record.previous.key == record.repeated.key && record.previous.asset == record.repeated.asset && !record.request.name.isEmpty &&
      record.communityAtRequest.key == atFailure.key && record.communityAtRequest.asOf == record.request.atTime &&
      record.repeated.completion.atTime == atFailure.asOf),
  record.communityAtRequest.formed retryCostsSource,
  record.communityAtRequest.membership record.requestedBy retryCostsSource,
  record.previous.unsuccessful atFailure, record.repeated.unsuccessful atFailure,
  record.request.observed atFailure.asOf "Verlangen nach dem konkreten erneuten Verkaufsversuch" [retryCostsSource],
  PaidBusinessManagement.chronology retryCostsSource [record.previous.completion,record.request,record.repeated.completion],
  PaidBusinessManagement.ordered retryCostsSource "Das Verlangen folgte dem ersten erfolglosen Versuch"
    record.previous.completion record.request record.requestAfterFirstAtSharedMark,
  PaidBusinessManagement.ordered retryCostsSource "Der konkret wiederholte Versuch folgte dem Verlangen"
    record.request record.repeated.completion record.repeatAfterRequestAtSharedMark,
  fact retryCostsSource "Der misslungene zweite Versuch ist genau der verlangte Wiederholungsversuch"
    record.thisIsTheRequestedRepeat]

def RepeatFailure.costAmount (record : RepeatFailure) (community : Community) (regime : StatutoryReview) (next : Nat → Guard) : Guard :=
  .all [record.costDuty community regime,
    .check "Kostenwährung ist bezeichnet" !record.currency.isEmpty,
    fact retryCostsSource "Der Betrag betrifft ausschließlich Kosten dieses Wiederholungsversuchs" record.costsOfThisRepetition,
    record.incurredCosts.checked "Kosten dieser erfolglosen Wiederholung" [retryCostsSource] next]

def partitionClaimNoLimitation (request : MemberDemand) (community : Community) (regime : StatutoryReview) : Guard :=
  request.scope community regime

end GermanLegalLean.BGB.FractionalPartitionDistribution
