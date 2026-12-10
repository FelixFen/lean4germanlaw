import GermanLegalLean.Statutes.BGB.CommunityAssetHoldings
import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.CommunityAssetAdministration

open FamilySupport MarriageContractEffects CommunityAssetHoldings
open KinshipAndParentage (Event)

abbrev indivisiblePoolShareSource := "bgb.1419.1.1.spouse-cannot-dispose-of-community-pool-share"
abbrev indivisibleAssetShareSource := "bgb.1419.1.1.spouse-cannot-dispose-of-share-of-pool-asset"
abbrev noPartitionSource := "bgb.1419.1.1.spouse-cannot-demand-partition"
abbrev jointSetOffSource := "bgb.1419.2.1.setoff-against-pool-claim-only-if-counterclaim-payable-from-pool"
abbrev incomePrioritySource := "bgb.1420.1.use-pool-income-before-reserved-income-for-family-support"
abbrev corpusPrioritySource := "bgb.1420.1.use-pool-capital-before-reserved-or-special-capital"
abbrev contractualManagerSource := "bgb.1421.1.designate-sole-or-joint-pool-management-in-marriage-contract"
abbrev defaultManagementSource := "bgb.1421.2.default-joint-management-without-contract-term"
abbrev continuedRestrictionSource := "bgb.1471.2.1.section-1419-remains-until-partition"

inductive Publicity where
  | notice (atTime : Tick) (knew grosslyNegligentlyUnaware : Evidence)
  | inheritedRegisters (entry : LegacyRegistration) (defense : ThirdPartyDefense)
  | unknown | disputed
  deriving Repr

structure ReservedVisibility where
  asset : String
  spouse : String
  third : String
  version : Publicity
  situation : ProtectedSituation
  precisePublicitySubjectUnderSection1412 : Evidence := .unknown
  reservedStatusHadLegalEffectAtTheRelevantEvent : Evidence := .unknown
  deriving Repr

def ReservedVisibility.effective (v : ReservedVisibility) (f : Classification) : Guard := .all [
  f.examinedAs reservedThirdSource true,
  .check "Vorbehaltsgut, beteiligter Ehegatte und Dritter im bezeichneten Vorgang sind einzeln zugeordnet"
    (v.asset == f.asset.id && v.spouse == f.asset.spouse && !v.third.isEmpty && !f.community.marriage.contains v.third),
  v.situation.bound f.community.reviewedAt,
  (match v.situation.start.time with
  | some time => f.reservedAt time
  | none => gap reservedThirdSource "Der maßgebliche Drittvorgang ist für die damalige Vermögenszuordnung datiert"),
  fact reservedThirdSource "Die Vorbehaltszuordnung wirkte für diesen Gegenstand bereits im maßgeblichen Drittvorgang"
    v.reservedStatusHadLegalEffectAtTheRelevantEvent,
  fact reservedThirdSource "Die konkrete Kenntnisfrage oder der Registerbezug erfasst den für die Drittwirkung rechtlich maßgeblichen Umstand nach § 1412"
    v.precisePublicitySubjectUnderSection1412,
  match v.version with
  | .notice atTime knew gross =>
    if v.situation.start.time != some atTime then
      gap reservedThirdSource "Kenntnis oder grob fahrlässige Unkenntnis ist am gesetzlichen Zeitpunkt geprüft"
    else if knew == .yes && gross == .yes then
      fact reservedThirdSource "Kenntnis und gleichzeitige grob fahrlässige Unkenntnis des maßgeblichen Umstands widersprechen sich" .disputed
    else .any [
      fact reservedThirdSource "Der Dritte kannte den für die Zuordnung als Vorbehaltsgut maßgeblichen Umstand" knew,
      fact reservedThirdSource "Der Dritte blieb aufgrund grober Fahrlässigkeit in Unkenntnis dieses maßgeblichen Umstands" gross]
  | .inheritedRegisters entry defense => .all [
    .check "Der Registerbeleg betrifft die maßgebliche Einwendung, Rechtsfolge, Person und Zeit"
      (defense.target.id == v.situation.id && defense.target.start.time == v.situation.start.time &&
        defense.target.source == v.situation.source && defense.spouse == v.spouse && defense.third == v.third),
    entry.supports defense f.community.agreement]
  | .unknown => gap reservedThirdSource "Die Kenntnis- und Übergangsvoraussetzungen sind für die Drittwirkung dieses Vorbehaltsguts aufgeklärt"
  | .disputed => fact reservedThirdSource "Die Publizitätsvoraussetzungen für die Drittwirkung sind streitig" .disputed]

def ReservedVisibility.rule (v : ReservedVisibility) (f : Classification) : Branch String :=
  emit "vorbehaltsgut-ist-drittem-in-konkretem-umfang-entgegenhaltbar" (v.asset ++ " / " ++ v.third ++ " / " ++ v.situation.id)
    "Die Zuordnung als Vorbehaltsgut ist bei dem bezeichneten Vorgang nach Maßgabe des § 1412 gegenüber dem Dritten wirksam."
    [reservedThirdSource] (v.effective f) v.situation.start.time

structure RetainedPoolAsset where
  asset : String
  verifiedAt : Tick
  remainedInThisUndividedPool : Evidence := .unknown
  deriving Repr

structure UndividedPool where
  prior : Community
  ended : Event
  endedThisCommunity : Evidence := .unknown
  unpartitionedPoolStillExists : Evidence := .unknown
  retained : Option RetainedPoolAsset := none
  deriving Repr

def UndividedPool.applies (u : UndividedPool) (g : Community) : Guard :=
  let source := continuedRestrictionSource
  let endedByReview := u.ended.byCutoff source "Die frühere Gütergemeinschaft wurde bis zum Prüfzeitpunkt beendet" g.reviewedAt
  if u.ended.occurred == .no && u.endedThisCommunity == .yes then
    fact source "Das ausdrücklich ausgebliebene Ereignis ist zugleich als wirksame Beendigung bezeichnet" .disputed
  else .all [u.prior.active source,
    .check "Die frühere und die ungeteilte Masse entstammen derselben Gütergemeinschaft"
      (u.prior.marriage == g.marriage && u.prior.agreement.contract.id == g.agreement.contract.id &&
        g.reviewedAt ≤ g.agreement.contract.asOf),
    endedByReview,
    fact source "Die konkret bezeichnete Gütergemeinschaft endete zu diesem Zeitpunkt" u.endedThisCommunity,
    (if endedByReview.established && u.endedThisCommunity == .yes &&
        (g.sameCommunityContinuesAtReview == .yes || g.sameCommunityContinuesAtReview == .disputed) then
      fact source "Beendigung und zugleich fortbestehende Gütergemeinschaft sind widersprüchlich belegt" .disputed
    else .top),
    (match u.ended.time with
    | some ending => .check "Der frühere Befund zum Bestand der Gütergemeinschaft liegt vor ihrer Beendigung" (u.prior.reviewedAt < ending)
    | none => gap source "Zeitpunkt der Beendigung ist festgestellt"),
    fact source "Die zugeordnete Masse ist im konkret bezeichneten Zeitpunkt noch nicht auseinandergesetzt"
      u.unpartitionedPoolStillExists]

def UndividedPool.retains (u : UndividedPool) (g : Community) (f : Classification) : Guard := .all [
  u.applies g,
  .check "Der Gegenstand wurde für den Zeitraum vor der Beendigung genau dieser Gütergemeinschaft eingeordnet"
    (f.community.marriage == u.prior.marriage && f.community.agreement.contract.id == u.prior.agreement.contract.id &&
      f.community.reviewedAt == u.prior.reviewedAt),
  f.currentCommunityAsset,
  match u.retained with
  | some entry =>
    if entry.asset == f.asset.id && entry.verifiedAt == g.reviewedAt then
      fact continuedRestrictionSource "Dieser Gegenstand gehört im Prüfzeitpunkt noch zu derselben ungeteilten Masse"
        entry.remainedInThisUndividedPool
    else gap continuedRestrictionSource "Fortbestand genau dieses Gegenstands in der ungeteilten Masse ist belegt"
  | none => gap continuedRestrictionSource "Die noch ungeteilte Masse enthält nach Prüfung weiterhin den konkreten Gegenstand"]

def UndividedPool.rule (u : UndividedPool) (g : Community) : Branch String :=
  emit "beschraenkungen-des-gesamtguts-bis-auseinandersetzung-fortwirkend"
    (g.marriage.marriage ++ " / " ++ g.agreement.contract.id)
    "Für das noch ungeteilte Gesamtgut gelten die Beschränkungen des § 1419 nach der Beendigung der Gütergemeinschaft fort."
    [continuedRestrictionSource] (u.applies g) (some g.reviewedAt)

inductive IndividualAction where
  | disposeOfUnpartitionedPoolShare
  | disposeOfShareInOnePoolAsset (asset : Classification)
  | demandPartition
  deriving Repr

structure IndividualActionReview where
  actor : String
  id : String
  action : IndividualAction
  actingPersonallyAsSpouseNotByOtherTitle : Evidence := .unknown
  intendedLegalActionMatchesThisClass : Evidence := .unknown
  undivided : Option UndividedPool := none
  deriving Repr

def IndividualActionReview.source (a : IndividualActionReview) : String :=
  match a.action with
  | .disposeOfUnpartitionedPoolShare => indivisiblePoolShareSource
  | .disposeOfShareInOnePoolAsset _ => indivisibleAssetShareSource
  | .demandPartition => noPartitionSource

def IndividualActionReview.barred (a : IndividualActionReview) (g : Community) : Guard :=
  let source := a.source
  let period := match a.undivided with
    | some u => u.applies g
    | none =>
      if g.sameCommunityContinuesAtReview == .no then
        gap continuedRestrictionSource "Nach Beendigung ist die Auseinandersetzung der konkret bezeichneten Masse geprüft"
      else g.active source
  .all [period,
    .check "Bezeichneter Antrag oder Gegenstand gehört zu der konkreten Handlung dieses Ehegatten"
      (g.marriage.contains a.actor && !a.id.isEmpty),
    fact source "Der Ehegatte handelt unter der ausschließlich aus seiner Beteiligung am Gesamtgut folgenden Stellung in dieser Sache"
      a.actingPersonallyAsSpouseNotByOtherTitle,
    fact source "Die konkrete Handlung entspricht der rechtlich bestimmten Verfügung über den Anteil oder dem Teilungsverlangen"
      a.intendedLegalActionMatchesThisClass,
    match a.action with
    | .disposeOfShareInOnePoolAsset f =>
      match a.undivided with
      | some u => u.retains g f
      | none =>
        if g.sameCommunityContinuesAtReview == .no then
          gap continuedRestrictionSource "Fortbestand des einzelnen Gegenstands in der ungeteilten Masse ist geprüft"
        else .all [
          .check "Der einzelne Gegenstand gehört zu derselben Gütergemeinschaft im bezeichneten Zeitpunkt"
            (f.community.marriage == g.marriage && f.community.agreement.contract.id == g.agreement.contract.id &&
              f.community.reviewedAt == g.reviewedAt),
          f.currentCommunityAsset]
    | _ => .top]

def IndividualActionReview.rule (a : IndividualActionReview) (g : Community) : Branch String :=
  let message := match a.action with
    | .disposeOfUnpartitionedPoolShare => "Der Ehegatte kann über seinen Anteil am gesamten Gesamtgut nicht verfügen."
    | .disposeOfShareInOnePoolAsset f => s!"Der Ehegatte kann über seinen Anteil am Gesamtgutsgegenstand {f.asset.id} nicht verfügen."
    | .demandPartition => "Der Ehegatte kann Teilung des ungeteilten Gesamtguts nicht verlangen."
  emit "einzelbefugnis-in-der-gesamthand-beschraenkt" (g.marriage.marriage ++ " / " ++ a.actor ++ " / " ++ a.id)
    message [a.source] (a.barred g) (some g.reviewedAt)

structure JointOffset where
  poolClaim : Classification
  offset : SetOff.Facts
  canDemandSatisfactionOfCounterclaimFromThisPool : Evidence := .unknown
  undivided : Option UndividedPool := none
  deriving Repr

def JointOffset.statutoryRequirement (o : JointOffset) : Guard :=
  let g := o.poolClaim.community
  let asset := match o.undivided with
    | some u => u.retains {g with reviewedAt := o.offset.current.atTime,sameCommunityContinuesAtReview := .no} o.poolClaim
    | none =>
      if g.sameCommunityContinuesAtReview == .no then gap continuedRestrictionSource "Die Forderung gehört noch zur ungeteilten Masse"
      else .all [
        o.poolClaim.currentCommunityAsset,
        .check "Die Gesamtgutszuordnung der Forderung gilt zum Zeitpunkt der Aufrechnungslage"
          (o.offset.current.atTime == g.reviewedAt)]
  .all [asset,
    .check "Die passive Forderung der Aufrechnungslage ist genau die Gesamtgutsforderung"
      (o.offset.current.claims.passive.obligation == o.poolClaim.asset.id),
    fact jointSetOffSource "Gerade für die Gegenforderung kann der Schuldner Berichtigung aus diesem Gesamtgut verlangen"
      o.canDemandSatisfactionOfCounterclaimFromThisPool]

def JointOffset.qualified (o : JointOffset) : Guard :=
  .all [o.statutoryRequirement,o.offset.ability]

def JointOffset.rule (o : JointOffset) : Branch String :=
  emit "aufrechnung-gegen-gesamtgutsforderung-im-geprueften-umfang-zulaessig"
    (o.offset.current.claims.subject ++ " / " ++ o.poolClaim.community.marriage.marriage)
    "Die Aufrechnungslage erfüllt für das zugeordnete Forderungspaar auch das Erfordernis der Berichtigung aus dem Gesamtgut."
    [jointSetOffSource] o.qualified (some o.offset.current.atTime)

inductive PriorityKind where
  | income
  | capitalVersusReserved
  | capitalVersusSpecial
  deriving Repr

def PriorityKind.source : PriorityKind → String
  | .income => incomePrioritySource
  | _ => corpusPrioritySource

def PriorityKind.terms : PriorityKind → String × String
  | .income => ("Einkünfte des Gesamtguts","Einkünfte des Vorbehaltsguts")
  | .capitalVersusReserved => ("Stamm des Gesamtguts","Stamm des Vorbehaltsguts")
  | .capitalVersusSpecial => ("Stamm des Gesamtguts","Stamm des Sonderguts")

structure SupportBudget where
  community : Community
  familyNeed : String
  unit : String
  kind : PriorityKind
  needWithinThisCategory : Option Nat := none
  preferredAvailable : Option Nat := none
  secondaryAvailable : Option Nat := none
  sumsLegallyAssignableToThisFamilyAndPeriod : Evidence := .unknown
  deriving Repr

def SupportBudget.usable (b : SupportBudget) : Guard :=
  let source := b.kind.source
  .all [b.community.active source,
    .check "Bezeichneter Familienunterhalt und die Vergleichseinheit sind zugeordnet" (!b.familyNeed.isEmpty && !b.unit.isEmpty),
    fact source "Der konkrete Bedarf und die verfügbaren Mittel sind für diesen Familienunterhalt und den beurteilten Zeitraum rechtlich ausgewiesen"
      b.sumsLegallyAssignableToThisFamilyAndPeriod]

structure Allocation where
  fromPool : Nat
  fromOtherFund : Nat
  openNeed : Nat
  deriving Repr, BEq, DecidableEq

def SupportBudget.allocate (b : SupportBudget) : Option Allocation := do
  if !b.usable.established then none else
    let need ← b.needWithinThisCategory
    let primary ← b.preferredAvailable
    let alternative ← b.secondaryAvailable
    let first := min need primary
    let second := min (need - first) alternative
    return ⟨first,second,need - first - second⟩

def SupportBudget.rules (b : SupportBudget) : List (Branch String) :=
  let (primary,secondary) := b.kind.terms
  let source := b.kind.source
  let subject := b.community.marriage.marriage ++ " / " ++ b.familyNeed
  [emit "gesetzliche-mittelreihenfolge-fuer-diesen-familienunterhalt" subject
    s!"Für diesen Teil des Familienunterhalts gehen {primary} den bezeichneten Mitteln {secondary} vor."
    [source] b.usable (some b.community.reviewedAt),
   emit "betrag-des-vorrangigen-und-subsidiaeren-mitteleinsatzes-ermittelt" subject
    (match b.allocate with
    | some a => s!"Vorrangiger Einsatz {a.fromPool}, weiterer Einsatz {a.fromOtherFund}, offener Bedarf {a.openNeed} {b.unit}."
    | none => "Diese Rangfolge kann bei beziffertem Bedarf und bestimmten Beträgen konkret berechnet werden.")
    [source] (.all [b.usable,if b.allocate.isSome then .top else
      gap source "Bedarf und beide Mittelbestände sind in derselben Einheit betragsmäßig festgestellt"]) (some b.community.reviewedAt)]

inductive ManagementChoice where
  | sole (spouse clause : String) (effective : Evidence)
  | joint (clause : String) (effective : Evidence)
  | noProvision (fullContractReviewed : Evidence)
  | unknown | disputed
  deriving Repr

inductive ManagementMode where
  | sole (spouse : String)
  | joint
  deriving Repr, BEq, DecidableEq

def ManagementChoice.explicit (choice : ManagementChoice) (g : Community) : Guard :=
  match choice with
  | .sole spouse clause evidence => .all [
    .check "Die Verwaltungsregel ist bezeichnet und bestimmt einen der beiden tatsächlichen Ehegatten"
      (g.marriage.contains spouse && !clause.isEmpty),
    fact contractualManagerSource "Die ehevertragliche Regel zur alleinigen Verwaltung gilt für das Gesamtgut" evidence]
  | .joint clause evidence => .all [.check "Die gemeinsam angeordnete Verwaltung ist konkret bezeichnet" !clause.isEmpty,
    fact contractualManagerSource "Die ehevertragliche Regel zur gemeinsamen Verwaltung gilt für das Gesamtgut" evidence]
  | .noProvision .yes => .bottom
  | .noProvision .disputed | .disputed => fact contractualManagerSource "Vertragliche Verwaltungsklausel ist streitig" .disputed
  | _ => gap contractualManagerSource "Eine die Verwaltung des Gesamtguts regelnde Klausel und ihr Umfang sind geprüft"

def ManagementChoice.fallback (choice : ManagementChoice) : Guard :=
  match choice with
  | .noProvision .yes => .top
  | .sole .. | .joint .. => .bottom
  | .disputed | .noProvision .disputed => fact defaultManagementSource "Das Fehlen einer Bestimmung zur Verwaltung ist streitig" .disputed
  | _ => gap defaultManagementSource "Die vollständige Prüfung des Ehevertrags ergibt, ob eine Bestimmung zur Verwaltung fehlt"

def ManagementChoice.mode (choice : ManagementChoice) (g : Community) : Option ManagementMode :=
  if !(g.active defaultManagementSource).established then none else
    match choice with
    | .sole spouse _ _ => if (choice.explicit g).established then some (.sole spouse) else none
    | .joint .. => if (choice.explicit g).established then some .joint else none
    | _ => if choice.fallback.established then some .joint else none

def ManagementChoice.rules (choice : ManagementChoice) (g : Community) : List (Branch String) :=
  let subject := g.marriage.marriage ++ " / " ++ g.agreement.contract.id
  [emit "ehevertrag-sieht-verwaltung-des-gesamtguts-vor" subject
    "Die Ehegatten sollen bei Vereinbarung der Gütergemeinschaft die alleinige oder gemeinsame Verwaltung im Ehevertrag bestimmen."
    [contractualManagerSource] (g.active contractualManagerSource) (some g.reviewedAt),
   emit "verwaltung-des-gesamtguts-aus-wirksamer-klausel" subject
    "Der Ehevertrag regelt die Verwaltung des Gesamtguts ausdrücklich."
    [contractualManagerSource] (.all [g.active contractualManagerSource,choice.explicit g]) (some g.reviewedAt),
   emit "ehegatten-verwalten-gesamtgut-ohne-klausel-gemeinschaftlich" subject
    "Fehlt die ehevertragliche Bestimmung, verwalten die Ehegatten das Gesamtgut kraft Gesetzes gemeinschaftlich."
    [defaultManagementSource] (.all [g.active defaultManagementSource,choice.fallback]) (some g.reviewedAt)]

end GermanLegalLean.BGB.CommunityAssetAdministration
