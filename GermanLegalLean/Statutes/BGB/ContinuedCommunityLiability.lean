import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets
import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances

namespace GermanLegalLean.BGB.ContinuedCommunityLiability

open FamilySupport CommunityAssetHoldings ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open CommunityLiquidationBalances (DebtKey)
open KinshipAndParentage (Event)

abbrev survivorDebtSource := "bgb.1488.1.survivors-obligations-are-continued-pool-liabilities"
abbrev deceasedDebtSource := "bgb.1488.1.deceased-obligations-in-former-pool-are-continued-pool-liabilities"
abbrev personalSource := "bgb.1489.1.1.survivor-personally-liable-for-continued-pool-debts"
abbrev hereditarySource := "bgb.1489.2.1.corresponding-heir-liability-if-solely-from-continuation"
abbrev entryPoolSource := "bgb.1489.2.1.pool-at-entry-replaces-inheritance-assets"
abbrev descendantsSource := "bgb.1489.3.1.continuation-does-not-create-descendants-personal-liability"

inductive ExistingDeceasedDebt where
  | joint (review : CommunityJointLiability.PoolReview)
  | sole (review : CommunityDebtLiability.PoolDebtReview)
  | separatelyEstablished (obligation : DebtKey) (community : String) (atTime : Tick)
      (legallyAssignedToMatrimonialPool : Evidence)
  | unknown | disputed
  deriving Repr

inductive ContinuedDebtOrigin where
  | ofSurvivor (legalBasis : String) (independentPersonalObligationEstablished : Evidence)
  | ofDeceased (previous : ExistingDeceasedDebt) (stillBurdensContinuedPool : Evidence)
  | other (independentObligationOutsideTheseRoutes : Evidence)
  | unknown | disputed
  deriving Repr

structure ContinuedDebtReview where
  context : ActiveContinuation
  debt : DebtKey
  origin : ContinuedDebtOrigin
  obligationExistsInThisLegalContext : Evidence := .unknown
  deriving Repr

def ContinuedDebtReview.deceasedTime (r : ContinuedDebtReview) (atTime : Tick) : Guard :=
  let d := r.context.review.death
  match d.former.agreement.begins.time,d.died.time with
  | some began,some died =>
    if atTime == died then fact deceasedDebtSource "Die frühere Gesamtgutsverbindlichkeit bestand innerhalb derselben Zeitmarke schon vor dem Todesfall"
      d.earlierCommunityRecordedBeforeDeathWithinSameTick
    else .check "Der frühere Gesamtgutsbefund liegt während exakt derselben ehelichen Gütergemeinschaft vor dem Todesfall"
      (began ≤ atTime && atTime < died)
  | _,_ => gap deceasedDebtSource "Frühere Gesamtgutsverbindlichkeit und Bestand derselben ehelichen Gütergemeinschaft sind zeitlich eingeordnet"

def ContinuedDebtReview.previousCommunity (r : ContinuedDebtReview) (key : DebtKey) (previous : Community) : Guard :=
  let d := r.context.review.death
  if key == r.debt && previous.marriage == d.former.marriage && previous.agreement.contract.id == d.former.agreement.contract.id &&
      previous.agreement.begins.time == d.former.agreement.begins.time then r.deceasedTime previous.reviewedAt
  else gap deceasedDebtSource "Die frühere Entscheidung betrifft exakt dieselbe Verbindlichkeit der zuvor ehelichen Gütergemeinschaft"

def ContinuedDebtReview.deceased (r : ContinuedDebtReview) (e : ExistingDeceasedDebt) : Guard :=
  let d := r.context.review.death
  let source := deceasedDebtSource
  .all [.check "Die zuvor verantwortliche Person dieser konkreten Verbindlichkeit ist der verstorbene Ehegatte"
      (r.debt.debtor == d.whoDied),
    match e with
    | .joint review =>
      let debt := review.debt
      .all [r.previousCommunity ⟨debt.id,debt.debtor,debt.creditor⟩ debt.management.community,review.recoverable]
    | .sole review =>
      let debt := review.debt
      .all [r.previousCommunity ⟨debt.debt,debt.debtor,debt.creditor⟩ debt.management.community,review.supportedFromPool]
    | .separatelyEstablished key agreement atTime found =>
      if key != r.debt || agreement != d.former.agreement.contract.id then
        gap source "Verbindlichkeit, Schuldner und Gläubiger sind dem festgestellten früheren Gesamtgut zugeordnet"
      else .all [r.deceasedTime atTime,
        fact source "Die konkrete Verbindlichkeit war nach dem geprüften Grund eine Verbindlichkeit des ehelichen Gesamtguts" found]
    | .unknown => gap source "Gesamtgutsverbindlichkeit in der vorherigen ehelichen Gütergemeinschaft ist abschließend geprüft"
    | .disputed => fact source "Die frühere Gesamtgutshaftung für diese konkrete Schuld ist streitig" .disputed]

def ContinuedDebtReview.debtSource (r : ContinuedDebtReview) : String :=
  match r.origin with | .ofDeceased .. => deceasedDebtSource | _ => survivorDebtSource

def ContinuedDebtReview.poolDebt (r : ContinuedDebtReview) : Guard :=
  let c := r.context
  let source := r.debtSource
  .all [c.active source,
    .check "Verbindlichkeit, bisheriger Schuldner und Gläubiger sind konkret und voneinander unterscheidbar bezeichnet"
      (!r.debt.id.isEmpty && !r.debt.creditor.isEmpty && r.debt.creditor != r.debt.debtor),
    fact source "Die rechtlich bezeichnete konkrete Verbindlichkeit besteht zum Bewertungszeitpunkt"
      r.obligationExistsInThisLegalContext,
    match r.origin with
    | .ofSurvivor ground holds => .all [
      .check "Der überlebende Ehegatte ist für diese konkrete Verbindlichkeit verpflichtet und ihr Grund ist bezeichnet"
        (r.debt.debtor == c.review.death.survivor && !ground.isEmpty),
      fact source "Die konkrete Verbindlichkeit des Überlebenden ist aufgrund ihres bezeichneten Rechtsgrunds nachgewiesen" holds]
    | .ofDeceased previous continues => .all [r.deceased previous,
      fact source "Die konkret zugeordnete frühere Gesamtgutsverbindlichkeit des Verstorbenen ist auf der maßgeblichen Haftungsebene weiterhin offen"
        continues]
    | .other verified => .deny (fact source "Die Verbindlichkeit hat einen im konkret geprüften Fall von § 1488 nicht erfassten anderen Ursprung" verified)
    | .unknown => gap source "Der rechtlich einschlägige Schuldner und gegebenenfalls frühere Gesamtgutshaftung sind geprüft"
    | .disputed => fact source "Der Rechtsgrund für die Zugehörigkeit zur fortgesetzten Masse ist streitig" .disputed]

def ContinuedDebtReview.rule (r : ContinuedDebtReview) : Branch String :=
  emit "konkrete-verbindlichkeit-ist-verbindlichkeit-der-fortgesetzten-masse"
    (r.context.continuedPool ++ " / " ++ r.debt.id ++ " / " ++ r.debt.creditor)
    "Die konkret zugeordnete Verbindlichkeit fällt unter die Verbindlichkeiten der fortgesetzten Gütergemeinschaft."
    [r.debtSource] r.poolDebt (some r.context.review.death.assessedAt)

inductive SurvivorLiabilityBasis where
  | causedOnlyByEntry (identifiedDebt : DebtKey) (atEntry : Tick) (noOtherPersonalGround : Evidence)
  | simultaneousIndependentGround (identifiedDebt : DebtKey) (ground : String) (previousOrIndependentLiability : Evidence)
  | unknown | disputed
  deriving Repr

structure InitialMember where
  item : String
  title : String
  acquiredBeforeOrAtEntry : Event
  belongedToThisShareOfInitialPool : Evidence := .unknown
  deriving Repr

structure OpeningPool where
  community : String
  fixedAt : Tick
  assets : List InitialMember
  listingOfInitialPoolIsComplete : Evidence := .unknown
  deriving Repr

structure SurvivorLiabilityReview where
  liability : ContinuedDebtReview
  survivor : String
  basis : SurvivorLiabilityBasis
  opening : OpeningPool
  deriving Repr

def SurvivorLiabilityReview.personal (r : SurvivorLiabilityReview) : Guard :=
  let c := r.liability.context
  .all [
    .check "Die persönlich haftende Person ist genau der Überlebende derselben fortgesetzten Gütergemeinschaft"
      (r.survivor == c.review.death.survivor),
    if c.continuedPoolStillExistsAtAssessment == .no then
      .all [c.opened,
        fact personalSource "Die konkret bezeichnete Forderung besteht im aktuellen rechtlichen Kontext" r.liability.obligationExistsInThisLegalContext,
        gap personalSource "Das Fortbestehen der während der Gütergemeinschaft entstandenen persönlichen Haftung ist nach Ende für die konkrete Forderung gesondert geprüft"]
    else r.liability.poolDebt]

def SurvivorLiabilityReview.onlyBecauseOfEntry (r : SurvivorLiabilityReview) : Guard :=
  let c := r.liability.context.review
  .all [r.personal,
    match r.basis with
    | .causedOnlyByEntry obligation atEntry noneOther =>
      if obligation == r.liability.debt && c.death.died.time == some atEntry then
        match r.liability.origin with
        | .ofSurvivor _ .yes =>
          if noneOther == .yes then fact hereditarySource
            "Eine unabhängig nachgewiesene persönliche Schuld und alleinige Entstehung durch Fortsetzung sind widersprüchlich belegt" .disputed
          else .bottom
        | _ => fact hereditarySource "Für genau diese Verbindlichkeit entstand die persönliche Haftung allein durch Eintritt der Fortsetzung"
            noneOther
      else gap hereditarySource "Der Befund zur allein fortsetzungsbedingten Haftung gehört zu dieser Verbindlichkeit und zum Eintritt"
    | .simultaneousIndependentGround obligation legalRoot evidence =>
      if obligation != r.liability.debt || legalRoot.isEmpty then
        gap hereditarySource "Die gesonderte persönliche Haftungsgrundlage betrifft genau die konkret bezeichnete Verbindlichkeit"
      else if evidence == .yes then .bottom
      else if evidence == .disputed then fact hereditarySource "Eine andere persönliche Haftungsgrundlage ist streitig" .disputed
      else gap hereditarySource "Eine ausschließlich fortsetzungsbedingte persönliche Haftung ist für die konkrete Verbindlichkeit geprüft"
    | .unknown => gap hereditarySource "Ob die persönliche Haftung auf dem Eintritt der Fortsetzung allein beruht, wurde geprüft"
    | .disputed => fact hereditarySource "Die eigenständige rechtliche Grundlage einer persönlichen Haftung ist streitig" .disputed]

def OpeningPool.identified (r : OpeningPool) (c : ActiveContinuation) : Guard :=
  if r.community == c.continuedPool && c.review.death.died.time == some r.fixedAt then .top
  else gap entryPoolSource "Die historische Bestandsliste gehört zu dieser Fortsetzung genau beim Zeitpunkt ihres Eintritts"

def InitialMember.entry (r : InitialMember) (p : OpeningPool) : Guard := .all [
  .check "Der für den Anfangsbestand relevante Gegenstand und sein Rechtstitel sind bezeichnet" (!r.item.isEmpty && !r.title.isEmpty),
  r.acquiredBeforeOrAtEntry.byCutoff entryPoolSource
    "Der konkrete Rechtserwerb liegt spätestens beim Eintritt der fortgesetzten Gütergemeinschaft" p.fixedAt,
  fact entryPoolSource "Der Gegenstand gehörte rechtlich zum Anfangsbestand nach den Regeln dieses fortgesetzten Gesamtguts"
    r.belongedToThisShareOfInitialPool]

def OpeningPool.byTitle (r : OpeningPool) (entries : List InitialMember) (title : String) : Guard :=
  let candidates := (entries.filter (·.title == title)).map (·.entry r)
  if candidates.any (·.established) && candidates.any (·.established false) then
    fact entryPoolSource "Zum selben Rechtstitel der Anfangsliste sind einander widersprechende Befunde belegt" .disputed
  else .any candidates

def OpeningPool.hasItem (r : OpeningPool) (c : ActiveContinuation) (item : String) : Guard := .all [
  r.identified c,
  .check "Das geprüfte Objekt ist als konkrete Vermögensposition bezeichnet" !item.isEmpty,
  let entries := r.assets.filter (·.item == item)
  if entries.isEmpty then
    if r.listingOfInitialPoolIsComplete == .yes then .bottom
    else if r.listingOfInitialPoolIsComplete == .disputed then
      fact entryPoolSource "Vollständigkeit des Anfangsbestands ist streitig" .disputed
    else gap entryPoolSource "Der konkret geprüfte Gegenstand ist im vollständigen Anfangsbestand der Haftungsmasse abgeglichen"
  else .any ((entries.map (·.title)).eraseDups.map (r.byTitle entries ·))]

def OpeningPool.hasExactTitle (r : OpeningPool) (c : ActiveContinuation) (item title : String) : Guard := .all [
  r.identified c,
  .check "Der konkret beanspruchte Titel der bezeichneten Vermögensposition ist bestimmt" (!item.isEmpty && !title.isEmpty),
  let entries := r.assets.filter (fun p => p.item == item && p.title == title)
  if entries.isEmpty then
    if r.listingOfInitialPoolIsComplete == .yes then .bottom
    else gap entryPoolSource "Der konkret beanspruchte Rechtstitel ist mit der rechtlich vollständigen Anfangsliste abgeglichen"
  else r.byTitle entries title]

def SurvivorLiabilityReview.rules (r : SurvivorLiabilityReview) (item : String) : List (Branch String) :=
  let d := r.liability
  let subject := d.context.continuedPool ++ " / " ++ d.debt.id ++ " / " ++ d.debt.creditor
  let time := some d.context.review.death.assessedAt
  [d.rule,
    emit "ueberlebender-haftet-persoenlich-fuer-fortgesetzte-gesamtgutsschuld" (subject ++ " / " ++ r.survivor)
      "Der überlebende Ehegatte haftet persönlich gegenüber dem bezeichneten Gläubiger für diese Verbindlichkeit der fortgesetzten Gütergemeinschaft."
      [personalSource] r.personal time,
    emit "entsprechende-erbenhaftung-bei-erst-durch-fortsetzung-begruendeter-persoenlicher-haftung" subject
      "Für diese ausschließlich durch die Fortsetzung entstandene persönliche Haftung gelten die Regeln über die Haftung eines Erben für Nachlassverbindlichkeiten entsprechend."
      [hereditarySource] r.onlyBecauseOfEntry time,
    emit "anfangsbestand-des-fortgesetzten-gesamtguts-tritt-an-die-stelle-des-nachlasses" subject
      "Für die entsprechende Erbenhaftung tritt der Bestand des fortgesetzten Gesamtguts im Zeitpunkt des Eintritts an die Stelle des Nachlasses."
      [entryPoolSource] r.onlyBecauseOfEntry d.context.review.death.died.time,
    emit "konkreter-gegenstand-im-anfangsbestand-der-vergleichbaren-haftungsmasse" (subject ++ " / " ++ item)
      "Für den bezeichneten Gegenstand gehörte mindestens ein belegter Rechtstitel zum Anfangsbestand der entsprechenden Haftungsmasse."
      [entryPoolSource] (.all [r.onlyBecauseOfEntry,r.opening.hasItem d.context item]) (some r.opening.fixedAt)]

def SurvivorLiabilityReview.titleRule (r : SurvivorLiabilityReview) (item title : String) : Branch String :=
  let d := r.liability
  emit "konkret-bezeichneter-rechtstitel-im-anfangsbestand" (d.context.continuedPool ++ " / " ++ item ++ " / " ++ title)
    "Der konkret bezeichnete Rechtstitel der Vermögensposition gehört zum für diese Verbindlichkeit maßgeblichen Anfangsbestand."
    [entryPoolSource] (.all [r.onlyBecauseOfEntry,r.opening.hasExactTitle d.context item title])
    (some r.opening.fixedAt)

def ContinuedDebtReview.descendantNotPersonalFromContinuation (r : ContinuedDebtReview) (person : String) : Guard :=
  let c := r.context
  .all [
    r.poolDebt,
    .check "Die Stellung wird für einen Abkömmling und getrennt von der persönlichen Haftung des Überlebenden geprüft"
      (person != c.review.death.survivor && person != c.review.death.whoDied),
    c.participant person descendantsSource]

def ContinuedDebtReview.descendantRule (r : ContinuedDebtReview) (person : String) : Branch String :=
  emit "fortsetzung-allein-begruendet-keine-persoenliche-haftung-des-anteilsberechtigten-abkoemmlings"
    (r.context.continuedPool ++ " / " ++ r.debt.id ++ " / " ++ person)
    "Durch die fortgesetzte Gütergemeinschaft allein entsteht für diesen anteilsberechtigten Abkömmling keine persönliche Haftung für die bezeichnete Verbindlichkeit."
    [descendantsSource] (r.descendantNotPersonalFromContinuation person) (some r.context.review.death.assessedAt)

end GermanLegalLean.BGB.ContinuedCommunityLiability
