import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.BGB.CommunityPropertyOffsets

open FamilySupport CommunityAssetHoldings CommunitySoleManagement
open KinshipAndParentage (Event)

abbrev jointChildSource := "bgb.1444.1.1.manager-bears-excess-of-endowment-to-common-child"
abbrev otherChildSource := "bgb.1444.2.1.parent-bears-endowment-to-child-of-only-one-spouse"
abbrev consentExtentSource := "bgb.1444.2.1.other-parent-bears-extent-of-consent"
abbrev suitableExtentSource := "bgb.1444.2.1.other-parent-bears-extent-appropriate-to-pool"
abbrev usePrivateSource := "bgb.1445.1.1.manager-restores-value-of-pool-assets-used-for-own-private-property"
abbrev usePoolSource := "bgb.1445.2.1.manager-recovers-value-of-private-property-used-for-pool"

inductive FurnishingAct where
  | promise | actualProvision
  deriving Repr

def FurnishingAct.label : FurnishingAct → String
  | .promise => "Versprechen der Ausstattung"
  | .actualProvision => "Gewährung der Ausstattung"

inductive ChildOfSpouses where
  | common (established : Evidence)
  | ofOne (parent : String) (established : Evidence)
  | unknown | disputed
  deriving Repr

structure EndowmentMeasure where
  cents : Nat
  assessedForThisPoolAndEndowment : Evidence := .unknown
  deriving Repr

inductive AuthorizedExtent where
  | consent (statement : String) (parent : String) (endowment : String) (becameEffective : Event)
      (coveredTotalCents : Nat) (legalConsentForEntireExtent : Evidence)
  | noneEstablished (afterReview : Evidence)
  | unknown | disputed
  deriving Repr

structure EndowmentReview where
  management : SoleManagement
  id : String
  child : String
  kind : FurnishingAct
  occurrence : Event
  childOf : ChildOfSpouses
  valuationCents : Nat
  assessedAsEndowment : Evidence := .unknown
  valueActuallyFromThisPool : Evidence := .unknown
  valueDeterminedForThisAct : Evidence := .unknown
  measure : EndowmentMeasure
  consent : AuthorizedExtent
  assessment : Tick
  deriving Repr

def EndowmentReview.basis (r : EndowmentReview) (source : String) : Guard :=
  let g := r.management.community
  .all [r.management.authority source,
    .check "Ausstattungsvorgang und Kind werden im konkreten Gesamtgut zugeordnet"
      (!r.id.isEmpty && !r.child.isEmpty && !g.marriage.contains r.child &&
        g.reviewedAt ≤ r.assessment && r.assessment ≤ g.agreement.contract.asOf),
    r.occurrence.byCutoff source r.kind.label g.reviewedAt,
    (match r.occurrence.time with
    | some action => .check "Der Zeitpunkt der Vornahme ist dem damaligen Verwalter zugeordnet" (action == g.reviewedAt)
    | none => gap source "Die Vornahme der Ausstattung ist zeitlich bestimmt"),
    fact source "Die zugeordnete Zuwendung ist eine Ausstattung im rechtlichen Sinne" r.assessedAsEndowment,
    fact source "Die Ausstattung stammt für den geprüften Umfang aus dem bezeichneten Gesamtgut"
      r.valueActuallyFromThisPool,
    fact source "Der Wert der versprochenen oder gewährten Ausstattung ist für diesen konkreten Vorgang festgestellt"
      r.valueDeterminedForThisAct]

def EndowmentReview.common (r : EndowmentReview) : Guard := .all [
  r.basis jointChildSource,
  match r.childOf with
  | .common status => fact jointChildSource "Das Kind ist rechtlich gemeinschaftliches Kind dieser Ehegatten" status
  | .ofOne _ .yes => .bottom
  | .disputed | .ofOne _ .disputed => fact jointChildSource "Die Zuordnung als gemeinschaftliches Kind ist streitig" .disputed
  | _ => gap jointChildSource "Die rechtliche Zuordnung als gemeinschaftliches Kind ist festgestellt"]

def EndowmentReview.otherParent (r : EndowmentReview) (parent : String) : Guard := .all [
  r.basis otherChildSource,
  match r.childOf with
  | .ofOne exact status => .all [
    .check "Der betreffende Elternteil ist der einzige Elternteil unter diesen beiden Ehegatten"
      (parent == exact && r.management.community.marriage.contains parent),
    fact otherChildSource "Das Kind ist diesem Ehegatten rechtlich zugeordnet und ist kein gemeinschaftliches Kind" status]
  | .common .yes => .bottom
  | .disputed | .common .disputed => fact otherChildSource "Die rechtliche Elternzuordnung ist streitig" .disputed
  | _ => gap otherChildSource "Die rechtliche Elternzuordnung unter den Ehegatten ist festgestellt"]

def EndowmentReview.suitableMeasure (r : EndowmentReview) (source : String) : Guard :=
  fact source "Das dem konkret betroffenen Gesamtgut entsprechende Maß ist für diese Ausstattung rechtlich beziffert"
    r.measure.assessedForThisPoolAndEndowment

def EndowmentReview.commonExcess (r : EndowmentReview) : Nat :=
  r.valuationCents - r.measure.cents

def EndowmentReview.approvalExtent (r : EndowmentReview) : Guard :=
  let source := consentExtentSource
  match r.consent with
  | .consent statement parent gift effective _ confirmed =>
    if parent != r.management.other || gift != r.id || statement.isEmpty then
      gap source "Zustimmung und ihr Umfang gehören zu dieser Ausstattung durch den Verwalter"
    else .all [effective.byCutoff source "Die Zustimmung ist für diese Ausstattung rechtlich wirksam geworden" r.assessment,
      fact source "Der beurteilte Umfang der Zustimmung des anderen Elternteils ist rechtlich festgestellt" confirmed]
  | .noneEstablished .yes => fact source "Die vollständig geprüfte Akte enthält keine wirksame Zustimmung des anderen Elternteils" .yes
  | .noneEstablished .disputed | .disputed => fact source "Wirksame Zustimmung oder ihr Umfang ist streitig" .disputed
  | _ => gap source "Wirksame Zustimmung des anderen Elternteils zur bezeichneten Ausstattung ist geprüft"

def EndowmentReview.consentCents (r : EndowmentReview) : Nat :=
  match r.consent with
  | .consent _ _ _ _ cents _ => min r.valuationCents cents
  | _ => 0

def EndowmentReview.suitableCents (r : EndowmentReview) : Nat := min r.valuationCents r.measure.cents

def EndowmentReview.otherParentsShare (r : EndowmentReview) : Option Nat :=
  let right := r.otherParent r.management.other
  let appropriate := (r.suitableMeasure suitableExtentSource).established
  let consent := r.approvalExtent.established
  if !right.established then none
  else if appropriate && consent then some (max r.suitableCents r.consentCents)
  else if appropriate && r.suitableCents == r.valuationCents then some r.valuationCents
  else if consent && r.consentCents == r.valuationCents then some r.valuationCents
  else none

def EndowmentReview.rules (r : EndowmentReview) : List (Branch String) :=
  let subject := r.id ++ " / " ++ r.child
  let event := r.occurrence.time
  let other := r.otherParent r.management.other
  let approval := r.approvalExtent
  let suitable := r.suitableMeasure suitableExtentSource
  let extra := Guard.all [r.common,r.suitableMeasure jointChildSource,
    .check "Die Ausstattung übersteigt das für das Gesamtgut angemessene Maß" (0 < r.commonExcess)]
  let exact := Guard.all [other,
    .any [.all [approval,suitable],
      .all [approval,.check "Zustimmung umfasst die ganze Ausstattung" (r.consentCents == r.valuationCents)],
      .all [suitable,.check "Die ganze Ausstattung liegt innerhalb des angemessenen Maßes" (r.suitableCents == r.valuationCents)]]]
  [emit "mehrbetrag-der-ausstattung-gemeinsamen-kindes-traegt-verwalter" subject
    (if extra.established then s!"Der über das angemessene Maß hinausgehende Teil von {r.commonExcess} Cent fällt intern dem Verwalter zur Last."
      else "Dem Verwalter fällt der über das angemessene Maß hinausgehende Teil der Ausstattung zur Last, soweit ein solcher Betrag belegt ist.")
    [jointChildSource] extra event,
   emit "alleiniger-elternteil-als-verwalter-traegt-ausstattung" subject
    s!"Die aus dem Gesamtgut stammende Ausstattung von {r.valuationCents} Cent fällt intern dem verwaltenden Elternteil dieses Kindes zur Last."
    [otherChildSource] (r.otherParent r.management.manager) event,
   emit "nichtverwaltender-elternteil-traegt-zugestimmten-umfang" subject
    s!"Der nicht verwaltende Elternteil trägt intern mindestens den Bereich der wirksamen Zustimmung von {r.consentCents} Cent."
    [consentExtentSource] (.all [other,approval,.check "Nachgewiesener Zustimmungsumfang ist positiv" (0 < r.consentCents)]) event,
   emit "nichtverwaltender-elternteil-traegt-angemessenen-umfang" subject
    s!"Der nicht verwaltende Elternteil trägt intern mindestens den dem Gesamtgut entsprechenden Teil von {r.suitableCents} Cent."
    [suitableExtentSource] (.all [other,suitable,.check "Nachgewiesener angemessener Betrag ist positiv" (0 < r.suitableCents)]) event,
   emit "bestimmter-gesamtbetrag-des-nichtverwaltenden-elternteils" subject
    (match r.otherParentsShare with
    | some amount => s!"Der interne Anteil dieses Elternteils an der Ausstattung beträgt insgesamt {amount} Cent."
    | none => "Der Gesamtbetrag richtet sich nach dem angemessenen Teil und dem belegten Umfang der wirksamen Zustimmung.")
    [otherChildSource,consentExtentSource,suitableExtentSource] exact event]

inductive UseDirection where
  | poolForOwnPrivate | ownPrivateForPool
  deriving BEq, Repr

def UseDirection.source : UseDirection → String
  | .poolForOwnPrivate => usePrivateSource
  | .ownPrivateForPool => usePoolSource

structure AssetUseRecord where
  useId : String
  privateAsset : Classification
  direction : UseDirection
  occurred : Event
  valueCents : Nat
  sourceAndTargetLegallyVerified : Evidence := .unknown
  actualApplicationOfAssets : Evidence := .unknown
  valueVerifiedAtLegallyRelevantTime : Evidence := .unknown
  privateClassificationRelevantForThisUse : Evidence := .unknown
  deriving Repr

def AssetUseRecord.applies (r : AssetUseRecord) (c : Community) (actor source ownership : String)
    (authority : Guard) : Guard :=
  let f := r.privateAsset
  .all [authority,
    .check ownership
      (!r.useId.isEmpty && f.asset.spouse == actor && f.community.marriage == c.marriage &&
        f.community.agreement.contract.id == c.agreement.contract.id && f.community.reviewedAt ≤ c.reviewedAt),
    f.asset.current f.community source,.any [f.special,f.reserved],
    r.occurred.byCutoff source "Die beurteilte Verwendung ist tatsächlich erfolgt" c.reviewedAt,
    (match r.occurred.time with
    | some used => .check "Verwendung ist dem beurteilten Verwaltungsvorgang zeitlich zugeordnet" (used == c.reviewedAt)
    | none => gap source "Zeitpunkt der Verwendung ist ermittelt"),
    fact source "Herkunftsvermögen und Zielvermögen der bezeichneten Verwendung sind rechtlich bestimmt"
      r.sourceAndTargetLegallyVerified,
    fact source "Die bezeichnete Verwendung erfolgte tatsächlich in dieser Richtung" r.actualApplicationOfAssets,
    fact source "Der Wert des konkret Verwendeten ist zum rechtlich maßgeblichen Zeitpunkt festgestellt"
      r.valueVerifiedAtLegallyRelevantTime,
    fact source "Die zum Ereignis nachgewiesene private Zuordnung erfasst bei Herkunft aus Privatgut dessen Stand vor der Verwendung"
      r.privateClassificationRelevantForThisUse,
    .check "Die Verwendung hat einen positiven bezifferten Wert" (0 < r.valueCents)]

structure AssetUse where
  management : SoleManagement
  useId : String
  privateAsset : Classification
  direction : UseDirection
  occurred : Event
  valueCents : Nat
  sourceAndTargetLegallyVerified : Evidence := .unknown
  actualApplicationOfAssets : Evidence := .unknown
  valueVerifiedAtLegallyRelevantTime : Evidence := .unknown
  privateClassificationRelevantForThisUse : Evidence := .unknown
  deriving Repr

def AssetUse.applies (r : AssetUse) : Guard :=
  let source := r.direction.source
  let use : AssetUseRecord := ⟨r.useId,r.privateAsset,r.direction,r.occurred,r.valueCents,
    r.sourceAndTargetLegallyVerified,r.actualApplicationOfAssets,r.valueVerifiedAtLegallyRelevantTime,
    r.privateClassificationRelevantForThisUse⟩
  use.applies r.management.community r.management.manager source
    "Vorgang und Privatgut des Verwalters sind dieser Gütergemeinschaft zugeordnet" (r.management.authority source)

def AssetUse.rule (r : AssetUse) : Branch String :=
  let subject := r.useId ++ " / " ++ r.privateAsset.asset.id ++ " / " ++ r.management.manager
  match r.direction with
  | .poolForOwnPrivate =>
    emit "verwalter-ersetzt-wert-zum-gesamtgut" subject
      s!"Für das in eigenes Vorbehalts- oder Sondergut Verwendete hat der Verwalter {r.valueCents} Cent zum Gesamtgut zu ersetzen."
      [usePrivateSource] r.applies r.occurred.time
  | .ownPrivateForPool =>
    emit "verwalter-hat-ersatzanspruch-aus-dem-gesamtgut" subject
      s!"Für den in das Gesamtgut verwendeten Wert kann der Verwalter Ersatz von {r.valueCents} Cent aus dem Gesamtgut verlangen."
      [usePoolSource] r.applies r.occurred.time

end GermanLegalLean.BGB.CommunityPropertyOffsets
