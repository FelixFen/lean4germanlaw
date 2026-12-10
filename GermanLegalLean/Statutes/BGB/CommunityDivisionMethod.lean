import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances
import GermanLegalLean.Statutes.BGB.EstatePartition

namespace GermanLegalLean.BGB.CommunityDivisionMethod

open FamilySupport CommunityLiquidation CommunityLiquidationAssets CommunityLiquidationBalances
open EstatePartition.PartitionMethods (ObjectKind SaleOutcome)
open KinshipAndParentage (Event)

abbrev generalSource := "bgb.1477.1.1.division-of-surplus-under-community-rules"
abbrev personalSource := "bgb.1477.2.1.take-object-for-exclusive-personal-use-against-value"
abbrev contributedSource := "bgb.1477.2.2.take-object-contributed-to-community-against-value"
abbrev privilegedSource := "bgb.1477.2.2.take-object-from-specified-privileged-acquisitions-against-value"
abbrev naturalSource := "bgb.752.1.natural-division-reference"
abbrev lotsSource := "bgb.752.2.lots-for-equal-portions-reference"
abbrev saleSource := "bgb.753.1.1.sale-and-distribution-reference"
abbrev internalSaleSource := "bgb.753.1.2.auction-among-participants-reference"
abbrev repetitionSource := "bgb.753.2.1.repeat-sale-and-costs-reference"
abbrev collectionSource := "bgb.754.1.collection-instead-of-selling-receivable-reference"
abbrev collectionDemandSource := "bgb.754.2.common-collection-demand-reference"

inductive SurplusBasis where
  | statutory (review : SurplusReview)
  | agreed (plan : SettlementPlan) (surplusDeterminedUnderOperativeAgreement : Evidence)
  deriving Repr

def SurplusBasis.plan : SurplusBasis → SettlementPlan
  | .statutory review => review.plan
  | .agreed plan _ => plan

def SurplusBasis.applies : SurplusBasis → Guard
  | .statutory review => review.shareDetermined
  | .agreed plan established =>
    .all [plan.context.settlementObligation,plan.departure,
      fact generalSource "Der konkrete Überschuss ist nach der wirksamen abweichenden Verteilungsvereinbarung festgestellt"
        established]

structure DivisionObject where
  plan : SettlementPlan
  surplus : SurplusBasis
  item : String
  kind : ObjectKind
  stillAssignedToThisSurplus : Evidence := .unknown
  deriving Repr

def DivisionObject.bound (r : DivisionObject) (source : String) : Guard :=
  .all [r.plan.statutoryFor (some (.divisionObject r.item)),r.surplus.applies,
    .check "Der konkret bezeichnete Teilungsgegenstand und die vorgelagerte Überschussprüfung sind eingeordnet"
      (!r.item.isEmpty && r.plan.issue == .formOfPartition && r.surplus.plan.issue == .divisionOfSurplus),
    SettlementContext.sameMassAt r.plan.context r.surplus.plan.context source,
    fact source "Der konkret bezeichnete Gegenstand gehört bei der Bewertung noch zum zu teilenden Überschuss"
      r.stillAssignedToThisSurplus]

structure SaleAttempt where
  object : String
  occurrence : Event
  wasAProperAttempt : Evidence := .unknown
  outcome : SaleOutcome := .unknown
  surplusStillUndividedAtAttempt : Evidence := .unknown
  deriving Repr

def SaleAttempt.historicalScope (a : SaleAttempt) (r : DivisionObject) : Guard :=
  let c := r.plan.context
  match a.occurrence.time with
  | some attempted =>
    let confirmsContinuing := if attempted == c.review.reviewedAt then c.review.sameCommunityContinuesAtReview else .unknown
    SettlementContext.phase {c with
      review := {c.review with reviewedAt := attempted, sameCommunityContinuesAtReview := confirmsContinuing}
      undivided := {c.undivided with unpartitionedPoolStillExists := a.surplusStillUndividedAtAttempt}}
      repetitionSource
  | none => gap repetitionSource "Die ungeteilte Gesamtgutsmasse ist zum Zeitpunkt dieses Verkaufsversuchs geprüft"

def SaleAttempt.failed (a : SaleAttempt) (r : DivisionObject) : Guard := .all [
  .check "Versuch bezieht sich auf den bezeichneten Teilungsgegenstand" (a.object == r.item),
  SettlementContext.occursInTransition r.plan.context a.occurrence repetitionSource,a.historicalScope r,
  fact repetitionSource "Es handelt sich um einen ordnungsmäßigen Verkaufsversuch für diese Teilung" a.wasAProperAttempt,
  fact repetitionSource "Der konkret zugeordnete Versuch blieb erfolglos" (match a.outcome with
    | .failed => .yes | .succeeded => .no | .unknown => .unknown | .disputed => .disputed)]

structure RepeatSale where
  requester : String
  requested : Event
  attempt : SaleAttempt
  repeatsExactlyThisAttempt : Evidence := .unknown
  requesterWasParticipantAtRequest : Evidence := .unknown
  deriving Repr

structure MethodReview where
  object : DivisionObject
  petitioner : String
  equalKindPartsInCorrespondingSharesWithoutLoss : Evidence := .unknown
  partsOfEqualValueAndKind : Evidence := .unknown
  dispositionToThirdPartyForbidden : Evidence := .unknown
  receivableMayPresentlyBeCollected : Evidence := .unknown
  firstSale : Option SaleAttempt := none
  repetition : Option RepeatSale := none
  deriving Repr

def MethodReview.naturalDivision (r : MethodReview) : Guard :=
  fact naturalSource "Der Gegenstand zerfällt ohne Wertminderung in gleichartige, den Anteilen entsprechende Teile"
    r.equalKindPartsInCorrespondingSharesWithoutLoss

def MethodReview.collectible (r : MethodReview) : Guard :=
  match r.object.kind with
  | .receivable => fact collectionSource "Die konkret zur Masse gehörende Forderung ist bereits einziehbar"
      r.receivableMayPresentlyBeCollected
  | .unknown => gap collectionSource "Die mögliche Forderungseigenschaft und Einziehbarkeit sind geprüft"
  | _ => .bottom

def MethodReview.sale (r : MethodReview) : Guard :=
  .all [r.object.bound generalSource,.deny r.naturalDivision,.deny r.collectible]

def MethodReview.repetitionAllowed (r : MethodReview) : Guard :=
  .all [r.sale,r.object.plan.context.includes r.petitioner repetitionSource,
    match r.firstSale with
    | some a => a.failed r.object
    | none => gap repetitionSource "Ein erfolgloser erster Verkaufsversuch ist für diesen Gegenstand festgestellt"]

def MethodReview.repeatSaleCosts (r : MethodReview) : Guard :=
  match r.firstSale,r.repetition with
  | some first,some repeated =>
    let c := r.object.plan.context
    .all [
      .check "Teilungsgegenstand, beanspruchter Verfahrensschritt und Antragsteller sind bezeichnet"
        (!r.object.item.isEmpty && r.object.plan.issue == .formOfPartition && !repeated.requester.isEmpty),
      first.failed r.object,repeated.attempt.failed r.object,
      fact repetitionSource "Die konkret bezeichnete Person war zum Zeitpunkt des Verlangens an der Teilung rechtlich beteiligt"
        repeated.requesterWasParticipantAtRequest,
      repeated.requested.byCutoff repetitionSource "Die konkrete Wiederholung wurde vom bezeichneten Beteiligten verlangt" c.review.reviewedAt,
      (match first.occurrence.time,repeated.requested.time,repeated.attempt.occurrence.time with
      | some initial,some asked,some attempted => .check "Fehlgeschlagener erster Versuch, Wiederholungsverlangen und neuer Versuch liegen in dieser Reihenfolge"
          (initial < asked && asked < attempted)
      | _,_,_ => gap repetitionSource "Die Zeitfolge beider Versuche und des Wiederholungsverlangens ist festgestellt"),
      fact repetitionSource "Der erfolglose zweite Versuch wiederholt genau den beantragten ersten Verkaufsversuch"
        repeated.repeatsExactlyThisAttempt]
  | _,_ => gap repetitionSource "Voranfrage und konkret misslungener Wiederholungsversuch sind geprüft"

def MethodReview.rules (r : MethodReview) : List (Branch String) :=
  let c := r.object.plan.context
  let subject := r.object.item ++ " / " ++ c.review.agreement.contract.id
  let time := some c.review.reviewedAt
  let base := r.object.bound generalSource
  let internalSale := fact internalSaleSource "Die Veräußerung des konkret bezeichneten Gegenstands an einen Dritten ist unstatthaft"
    r.dispositionToThirdPartyForbidden
  let publicSale := Guard.all [r.sale,.deny internalSale]
  let requester := match r.repetition with | some x => x.requester | none => r.petitioner
  [emit "teilungsweg-fuer-ueberschuss-nach-vorschriften-ueber-die-gemeinschaft" subject
    "Der bezeichnete Überschuss wird nach den für die Gemeinschaft geltenden Teilungsvorschriften verteilt."
    [generalSource] base time,
   emit "teilung-in-natur-bei-wertgleicher-zerlegbarkeit" subject
    "Der konkret bezeichnete Gegenstand wird in den festgestellten, ohne Wertminderung zerlegbaren Anteilen in Natur geteilt."
    [generalSource,naturalSource] (.all [base,r.naturalDivision]) time,
   emit "gleiche-teile-werden-durch-das-los-zugeteilt" subject
    "Gleiche Teile werden im konkret beschriebenen Teilungsverfahren verlost."
    [lotsSource] (.all [base,r.naturalDivision,
      fact lotsSource "Die konkret zu verteilenden Teile sind untereinander gleich" r.partsOfEqualValueAndKind]) time,
   emit "pfandverkaufsverfahren-zur-teilung" subject
    "Der konkrete Gegenstand wird nach dem für ihn einschlägigen Pfandverkaufsverfahren verwertet. Der Erlös wird anschließend geteilt."
    [saleSource] (.all [publicSale,match r.object.kind with
      | .movable | .receivable => .top
      | .property => .bottom
      | .unknown => gap saleSource "Die für den gesetzlich einschlägigen Verkaufsweg maßgebliche Gegenstandsart ist geprüft"]) time,
   emit "grundstueck-durch-zwangsversteigerung-verwerten" subject
    "Das Grundstück ist zur Teilung im Zwangsversteigerungsverfahren zu verwerten. Der Erlös wird anschließend geteilt."
    [saleSource] (.all [publicSale,match r.object.kind with
      | .property => .top
      | .movable | .receivable => .bottom
      | .unknown => gap saleSource "Die Einordnung als Grundstück oder anderer Gegenstand ist geprüft"]) time,
   emit "versteigerung-unter-den-beteiligten-der-auseinandersetzung" subject
    "Bei unstatthafter Veräußerung an einen Dritten ist innerhalb der beteiligten Personen zu versteigern."
    [internalSaleSource] (.all [r.sale,internalSale]) time,
   emit "einziehbare-forderung-darf-nicht-verkauft-werden" subject
    "Die bereits einziehbare gemeinschaftliche Forderung darf zur Teilung nicht verkauft werden."
    [collectionSource] (.all [base,r.collectible]) time,
   emit "einziehbare-forderung-gemeinschaftlich-einziehen" (subject ++ " / " ++ r.petitioner)
    "Der bezeichnete Beteiligte kann gemeinschaftliche Einziehung der einziehbaren Forderung verlangen."
    [collectionSource,collectionDemandSource] (.all [base,r.collectible,c.includes r.petitioner collectionDemandSource]) time,
   emit "wiederholung-des-erfolglosen-verkaufsversuchs-verlangen" (subject ++ " / " ++ r.petitioner)
    "Der bezeichnete Beteiligte kann die Wiederholung des ersten erfolglosen Verkaufsversuchs verlangen."
    [repetitionSource] r.repetitionAllowed time,
   emit "kosten-erfolgloser-wiederholung-traegt-antragsteller" (subject ++ " / " ++ requester)
    "Mit dem Misslingen des wiederholten Versuchs fallen dessen Kosten dem Beteiligten zur Last, der die Wiederholung verlangt hatte."
    [repetitionSource] r.repeatSaleCosts (r.repetition.bind (·.attempt.occurrence.time))]

inductive PrivilegedOrigin where
  | inheritance | legacy | futureInheritance | gift | endowment
  deriving Repr

inductive TakeoverBasis where
  | personalUse (belongsToActorsExclusivePersonalUse : Evidence)
  | contributed (contributedBy : String) (didContributeThisItem : Evidence)
  | acquired (acquirer : String) (origin : PrivilegedOrigin) (event : Event) (legallyGainedByPreciselyThisRoute : Evidence)
  | unknown | disputed
  deriving Repr

def TakeoverBasis.source : TakeoverBasis → String
  | .personalUse _ => personalSource
  | .contributed .. => contributedSource
  | .acquired .. => privilegedSource
  | _ => personalSource

structure TakeoverReview where
  object : DivisionObject
  spouse : String
  basis : TakeoverBasis
  valueCents : Nat
  legallyRelevantValueAscertained : Evidence := .unknown
  assessment : Tick
  exercise : Event := {}
  legallyCompletedThisTakeover : Evidence := .unknown
  deriving Repr

def TakeoverReview.qualifiedOrigin (r : TakeoverReview) : Guard :=
  let source := r.basis.source
  let c := r.object.plan.context
  match r.basis with
  | .personalUse exclusive =>
    .all [(match r.object.kind with
      | .property | .movable => .top
      | .receivable => .bottom
      | .unknown => gap source "Die Sachqualität des zur Übernahme bezeichneten Gegenstands ist geprüft"),
      fact source "Die zugeordnete Sache ist ausschließlich zum persönlichen Gebrauch dieses Ehegatten bestimmt" exclusive]
  | .contributed contributor established => .all [
    .check "Der Übernehmende und der ursprünglich einbringende Ehegatte sind dieselbe Person" (r.spouse == contributor),
    fact source "Der Ehegatte brachte genau diesen Gegenstand in diese Gütergemeinschaft ein" established]
  | .acquired acquirer _ event established => .all [
    .check "Der Übernehmende ist derselbe Ehegatte, der den Gegenstand ursprünglich erworben hat" (r.spouse == acquirer),
    event.byCutoff source "Tatsächlicher früherer Erwerb dieses konkreten Gegenstands" c.review.reviewedAt,
    (match c.review.agreement.begins.time,c.undivided.ended.time,event.time with
    | some began,some ended,some actual =>
      if actual == ended then gap source "Der Erwerb erfolgte innerhalb derselben Zeitmarke noch während der Gütergemeinschaft"
      else .check "Der konkrete Erwerb fiel in die Zeit der Gütergemeinschaft" (began ≤ actual && actual < ended)
    | _,_,_ => gap source "Zeitliche Einordnung des Erwerbs zur damaligen Gütergemeinschaft ist geprüft"),
    fact source "Der frühere Erwerb des konkreten Gegenstands beruht auf genau der bezeichneten begünstigten Erwerbsart" established]
  | .unknown => gap source "Ein gesetzlicher Grund für die Übernahme des konkret bezeichneten Gegenstands ist geprüft"
  | .disputed => fact source "Ein möglicher Übernahmegrund ist streitig" .disputed

def TakeoverReview.mayTakeAgainstValue (r : TakeoverReview) : Guard :=
  let c := r.object.plan.context
  let source := r.basis.source
  .all [r.object.bound source,c.includes r.spouse source,
    .check "Das Recht wird von einem Ehegatten in seiner eigenen Rechtsstellung ausgeübt" (c.review.marriage.contains r.spouse),
    r.qualifiedOrigin]

def TakeoverReview.owesValue (r : TakeoverReview) : Guard :=
  let source := r.basis.source
  .all [r.mayTakeAgainstValue,
    r.exercise.byCutoff source "Die Übernahme dieses Gegenstands ist bis zum maßgeblichen Bewertungszeitpunkt festgestellt" r.assessment,
    (let c := r.object.plan.context.review
     if r.assessment ≤ c.agreement.contract.asOf then
       match r.exercise.time with
       | some atTime => .check "Die Übernahme folgte auf den zugeordneten Befund zur ungeteilten Masse" (c.reviewedAt ≤ atTime)
       | none => gap source "Der Zeitpunkt der Übernahme ist dem Bestand der ungeteilten Masse zugeordnet"
     else gap source "Die Bewertung fällt in den für die konkret gepinnte Fassung geprüften Zeitraum"),
    fact source "Der bezeichnete Ehegatte hat die Übernahme dieses Gegenstands wirksam ausgeübt" r.legallyCompletedThisTakeover,
    fact source "Der rechtlich maßgebliche Wert des übernommenen Gegenstands ist konkret beziffert" r.legallyRelevantValueAscertained]

def TakeoverReview.rules (r : TakeoverReview) : List (Branch String) :=
  let label := r.object.item ++ " / " ++ r.spouse
  [emit "ehegatte-darf-bezeichneten-gegenstand-gegen-wertersatz-uebernehmen" label
    "Der Ehegatte ist zur Übernahme des konkret bezeichneten Gegenstands gegen Ersatz seines Werts berechtigt."
    [r.basis.source] r.mayTakeAgainstValue (some r.object.plan.context.review.reviewedAt),
   emit "wertersatz-nach-vollzogener-uebernahme" label
    s!"Für die wirksam ausgeübte Übernahme sind {r.valueCents} Cent Wertersatz geschuldet."
    [r.basis.source] r.owesValue r.exercise.time]

end GermanLegalLean.BGB.CommunityDivisionMethod
