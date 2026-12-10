import GermanLegalLean.Statutes.BGB.CommunityDebtLiability

namespace GermanLegalLean.BGB.CommunityInternalDebts

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunityDebtLiability
open KinshipAndParentage (Event)

abbrev allocationSource := "bgb.1441.1.internal-incidence-of-listed-community-debts"
abbrev tortSource := "bgb.1441.1.1.1.spouse-bears-debt-from-own-post-entry-tort"
abbrev prosecutionSource := "bgb.1441.1.1.1.spouse-bears-debt-from-criminal-process-for-own-tort"
abbrev propertySource := "bgb.1441.1.1.2.spouse-bears-debt-related-to-own-reserved-or-separate-property"
abbrev earlierPropertySource := "bgb.1441.1.1.2.internal-property-debt-can-precede-community-or-classification"
abbrev associatedLitigationSource := "bgb.1441.1.1.3.spouse-bears-litigation-costs-over-covered-debt"
abbrev incomeSource := "bgb.1442.1.exception-for-special-property-charges-usually-paid-from-income"
abbrev poolBusinessSource := "bgb.1442.2.exception-for-liability-from-business-run-for-the-pool"
abbrev poolBusinessRightSource := "bgb.1442.2.exception-for-liability-from-right-or-possession-of-pool-business"

structure Tort where
  id : String
  actor : String
  committed : Event
  qualifiesAsTort : Evidence := .unknown
  followedStartWithinSameTick : Evidence := .unknown
  deriving Repr

def Tort.afterCommencement (t : Tort) (d : Debt) (source : String) : Guard := .all [
  .check "Unerlaubte Handlung und konkret verantwortlicher Ehegatte sind bezeichnet" (!t.id.isEmpty && t.actor == d.debtor),
  d.originTime t.committed source,
  (match d.management.community.agreement.begins.time,t.committed.time with
  | some start,some committed =>
    if start == committed then
      fact source "Die unerlaubte Handlung wurde bei derselben Zeitmarke nach Eintritt der Gütergemeinschaft begangen"
        t.followedStartWithinSameTick
    else .check "Die unerlaubte Handlung wurde nach Eintritt dieser Gütergemeinschaft begangen" (start < committed)
  | _,_ => gap source "Beginn der Gütergemeinschaft und unerlaubte Handlung sind zeitlich zugeordnet"),
  fact source "Die konkret bezeichnete Handlung erfüllt den Tatbestand einer unerlaubten Handlung" t.qualifiesAsTort]

structure CriminalProceeding where
  docket : String
  directedAgainst : String
  initiated : Event
  underlyingTort : Tort
  preciselyForThatAct : Evidence := .unknown
  debtFromThisProceeding : Evidence := .unknown
  deriving Repr

def CriminalProceeding.fits (p : CriminalProceeding) (d : Debt) : Guard := .all [
  p.underlyingTort.afterCommencement d prosecutionSource,
  .check "Strafverfahren und beschuldigter Ehegatte sind genau dieser Verbindlichkeit zugeordnet"
    (!p.docket.isEmpty && p.directedAgainst == d.debtor),
  d.originTime p.initiated prosecutionSource,
  (match p.underlyingTort.committed.time,p.initiated.time with
  | some act,some opened => .check "Das Strafverfahren wurde wegen einer zeitlich vorausliegenden Tat eingeleitet" (act ≤ opened)
  | _,_ => gap prosecutionSource "Handlung und Einleitung des Strafverfahrens sind zeitlich zugeordnet"),
  fact prosecutionSource "Das bezeichnete Strafverfahren richtet sich gerade wegen dieser unerlaubten Handlung gegen diesen Ehegatten"
    p.preciselyForThatAct,
  fact prosecutionSource "Die Verbindlichkeit stammt aus dem konkret bezeichneten Strafverfahren" p.debtFromThisProceeding]

structure PrivateRelationship where
  agreement : String
  property : String
  classification : Classification
  classifiedAsPrivateSince : Event
  debtIncurred : Event
  liabilityFromRelationToThisProperty : Evidence := .unknown
  classificationDateLegallyRelevant : Evidence := .unknown
  deriving Repr

def PrivateRelationship.classificationSequence (p : PrivateRelationship) : Guard :=
  let f := p.classification
  match f.asset.originAt f.community,p.classifiedAsPrivateSince.time with
  | some acquired,some classified =>
    if acquired ≤ classified then .top
    else fact propertySource "Der behauptete Beginn der privaten Zuordnung liegt vor dem Erwerb des Gegenstands" .disputed
  | _,_ => gap propertySource "Erwerb des Gegenstands und Beginn der privaten Vermögenszuordnung sind zeitlich verbunden"

def PrivateRelationship.fits (p : PrivateRelationship) (d : Debt) : Guard :=
  let c := d.management.community
  let item := p.classification.asset
  let subject := p.classification.community
  .all [d.originTime p.debtIncurred propertySource,
    fact propertySource "Die Verbindlichkeit ist aus einem Rechtsverhältnis zu gerade diesem Vermögensgegenstand entstanden"
      p.liabilityFromRelationToThisProperty,
    if p.agreement == c.agreement.contract.id && subject.agreement.contract.id == p.agreement &&
        subject.marriage == c.marriage && subject.reviewedAt ≤ c.reviewedAt &&
        p.property == item.id && item.spouse == d.debtor then
      .all [p.classifiedAsPrivateSince.byCutoff propertySource "Der Beginn der rechtlich maßgeblichen Vermögenszuordnung ist festgestellt"
          subject.reviewedAt,
        p.classificationSequence,
        fact propertySource "Der Zeitpunkt der Zuordnung des Vermögensgegenstands ist für diese Innenverteilung rechtlich erheblich"
          p.classificationDateLegallyRelevant,
        item.current subject propertySource,.any [p.classification.special,p.classification.reserved]]
    else gap propertySource "Die Rechtsbeziehung ist dem konkret maßgeblichen Sonder- oder Vorbehaltsgut dieses Ehegatten zugeordnet"]

def PrivateRelationship.beforeChange (p : PrivateRelationship) (d : Debt) : Guard :=
  .all [p.fits d,
    if !p.classificationSequence.established then p.classificationSequence else
      match p.debtIncurred.time,d.management.community.agreement.begins.time,p.classifiedAsPrivateSince.time with
      | some due,some began,some classified =>
        .check "Die Schuld entstand vor Eintritt der Gütergemeinschaft oder vor der rechtlich maßgeblichen privaten Vermögenszuordnung"
          (due < began || due < classified)
      | _,_,_ => gap earlierPropertySource "Entstehung der Schuld, Eintritt der Gütergemeinschaft und private Vermögenszuordnung sind zeitlich belegt"]

inductive DirectGround where
  | tort (conduct : Tort) (debtFromThisAct : Evidence)
  | prosecution (caseHistory : CriminalProceeding)
  | privateProperty (relation : PrivateRelationship)
  deriving Repr

def DirectGround.source : DirectGround → String
  | .tort .. => tortSource
  | .prosecution _ => prosecutionSource
  | .privateProperty _ => propertySource

def DirectGround.fits (g : DirectGround) (d : Debt) : Guard :=
  match g with
  | .tort t caused => .all [t.afterCommencement d tortSource,
    fact tortSource "Die konkret zugeordnete Verbindlichkeit stammt aus gerade dieser unerlaubten Handlung" caused]
  | .prosecution p => p.fits d
  | .privateProperty p => p.fits d

structure LitigatedGround where
  docket : String
  underlying : Debt
  causeInDispute : DirectGround
  legallyAllocatedCostsFromThisLitigation : Evidence := .unknown
  exactLitigatedConnection : Evidence := .unknown
  remainsCoveredWithoutEstablishedUnderlyingDebt : Evidence := .unknown
  deriving Repr

def LitigatedGround.fits (g : LitigatedGround) (d : Debt) : Guard :=
  let c := d.management.community
  .all [.check "Sache, Kostenverbindlichkeit und streitgegenständliche Forderung betreffen denselben Ehegatten und dieselbe Gütergemeinschaft"
      (g.underlying.management.community.agreement.contract.id == c.agreement.contract.id &&
        g.underlying.management.community.marriage == c.marriage &&
        g.underlying.debtor == d.debtor && g.underlying.management.community.reviewedAt ≤ c.reviewedAt && !g.docket.isEmpty &&
        !g.underlying.debt.isEmpty && g.underlying.debt != d.debt),
    fact associatedLitigationSource "Die konkret geprüften Kosten stammen aus dem bezeichneten Rechtsstreit"
      g.legallyAllocatedCostsFromThisLitigation,
    fact associatedLitigationSource "Gegenstand des Rechtsstreits war gerade eine Verbindlichkeit der in § 1441 Nr. 1 oder 2 bezeichneten Art"
      g.exactLitigatedConnection,
    .any [
      fact associatedLitigationSource "Die streitgegenständliche Grundverbindlichkeit ist nachgewiesen"
        g.underlying.independentlyEstablishedDebtAgainstExactlyThisSpouse,
      fact associatedLitigationSource "Der Rechtsstreit fällt auch ohne nachgewiesene Grundverbindlichkeit nach gesonderter Beurteilung unter § 1441 Nr. 3"
        g.remainsCoveredWithoutEstablishedUnderlyingDebt],
    g.causeInDispute.fits g.underlying]

inductive AllocationGround where
  | direct (cause : DirectGround)
  | litigation (cause : LitigatedGround)
  | absent (checkedAndRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

def AllocationGround.source : AllocationGround → String
  | .direct g => g.source
  | .litigation _ => associatedLitigationSource
  | _ => allocationSource

def AllocationGround.concernsExceptions : AllocationGround → Bool
  | .direct (.privateProperty _) | .litigation _ => true
  | _ => false

structure SpecialCharges where
  classification : Classification
  asset : String
  debt : String
  concernsTheseSpecialPropertyCharges : Evidence := .unknown
  usuallyPaidFromItsIncome : Evidence := .unknown
  deriving Repr

def SpecialCharges.excepted (s : SpecialCharges) (d : Debt) : Guard :=
  let c := d.management.community
  if s.debt != d.debt || s.asset != s.classification.asset.id ||
      s.classification.asset.spouse != d.debtor ||
      s.classification.community.marriage != c.marriage ||
      s.classification.community.agreement.contract.id != c.agreement.contract.id ||
      s.classification.community.reviewedAt != c.reviewedAt then
    gap incomeSource "Lasten und Sondergutszuordnung betreffen dieselbe Verbindlichkeit dieses Ehegatten zum Prüfzeitpunkt"
  else .all [s.classification.examinedAs incomeSource false,
    fact incomeSource "Die Verbindlichkeit zählt zu den Lasten des konkret bezeichneten Sonderguts" s.concernsTheseSpecialPropertyCharges,
    fact incomeSource "Solche Lasten werden üblicherweise aus den zugeordneten Einkünften beglichen" s.usuallyPaidFromItsIncome]

inductive ChargeAssessment where
  | linked (charge : SpecialCharges)
  | ruledOut (checked : Evidence)
  | unknown | disputed
  deriving Repr

def ChargeAssessment.applies (c : ChargeAssessment) (d : Debt) : Guard :=
  match c with
  | .linked charge => charge.excepted d
  | .ruledOut .yes => .bottom
  | .ruledOut .disputed | .disputed => fact incomeSource "Finanzierung der Sondergutslast aus Einkünften ist streitig" .disputed
  | _ => gap incomeSource "Eine üblicherweise aus Einkünften beglichene Last des Sonderguts ist geprüft"

inductive PoolBusinessCause where
  | operation
  | right (item : String)
  | possession (item : String)
  deriving Repr

def PoolBusinessCause.source : PoolBusinessCause → String
  | .operation => poolBusinessSource
  | _ => poolBusinessRightSource

structure PoolBusinessDebt where
  debt : String
  enterprise : String
  agreement : String
  atTime : Tick
  ground : PoolBusinessCause
  runForTheAccountOfThePool : Evidence := .unknown
  debtCausedByNamedRoute : Evidence := .unknown
  deriving Repr

def PoolBusinessDebt.excepted (b : PoolBusinessDebt) (d : Debt) (trigger : Option Event) : Guard :=
  let source := b.ground.source
  let c := d.management.community
  if b.debt != d.debt || b.agreement != c.agreement.contract.id then
    gap source "Erwerbsgeschäft und Verbindlichkeit sind genau diesem Gesamtgut zugeordnet"
  else match trigger with
  | some arose =>
    if arose.time == some b.atTime then
      .all [d.duringThisCommunity arose source,
        .check "Erwerbsgeschäft und bei Recht oder Besitz sein konkreter Gegenstand sind bezeichnet"
          (!b.enterprise.isEmpty &&
            (match b.ground with | .operation => true | .right item | .possession item => !item.isEmpty)),
        fact source "Dieses Erwerbsgeschäft wurde bei der für die Schuld maßgeblichen Entstehung für Rechnung des Gesamtguts geführt"
          b.runForTheAccountOfThePool,
        fact source "Die Verbindlichkeit entstand aus dem geprüften Betrieb, Recht oder Besitz dieses Erwerbsgeschäfts"
          b.debtCausedByNamedRoute]
    else gap source "Der Befund zum Betrieb für Rechnung des Gesamtguts gehört zum ursächlichen Zeitpunkt und nicht bloß zur späteren Prüfung"
  | none => gap source "Das für diese Verbindlichkeit maßgebliche Entstehungsereignis ist eingeordnet"

inductive BusinessAssessment where
  | linked (business : PoolBusinessDebt)
  | ruledOut (checked : Evidence)
  | unknown | disputed
  deriving Repr

def BusinessAssessment.applies (b : BusinessAssessment) (d : Debt) (trigger : Option Event) : Guard :=
  match b with
  | .linked business => business.excepted d trigger
  | .ruledOut .yes => .bottom
  | .ruledOut .disputed | .disputed => fact poolBusinessSource "Entstehung aus dem Betrieb für Rechnung des Gesamtguts ist streitig" .disputed
  | _ => gap poolBusinessSource "Entstehung aus dem Betrieb für Rechnung des Gesamtguts oder aus dessen Rechten oder Besitz ist geprüft"

structure InternalDebtReview where
  pool : PoolDebtReview
  ground : AllocationGround
  charge : ChargeAssessment
  business : BusinessAssessment
  deriving Repr

def InternalDebtReview.baseAllocation (r : InternalDebtReview) : Guard :=
  .all [r.pool.supportedFromPool,
    match r.ground with
    | .direct g => g.fits r.pool.debt
    | .litigation g => g.fits r.pool.debt
    | .absent .yes => .bottom
    | .absent .disputed | .disputed => fact r.ground.source "Einschlägiger Innenzuordnungsgrund ist streitig" .disputed
    | _ => gap r.ground.source "Der Grund für die Innenzuordnung der Gesamtgutsverbindlichkeit ist geprüft"]

def InternalDebtReview.incomeException (r : InternalDebtReview) : Guard := .all [
  .check "Der ursprüngliche Innenzuordnungsgrund fällt unter § 1441 Nr. 2 oder 3" r.ground.concernsExceptions,
  r.baseAllocation,r.charge.applies r.pool.debt]

def InternalDebtReview.originatingEvent (r : InternalDebtReview) : Option Event :=
  match r.ground,r.pool.origin with
  | .direct (.privateProperty relation),_ => some relation.debtIncurred
  | .litigation ground,.costs costs =>
    if ground.docket == costs.docket then some costs.costEvent else none
  | _,_ => none

def InternalDebtReview.businessException (r : InternalDebtReview) : Guard := .all [
  .check "Der ursprüngliche Innenzuordnungsgrund fällt unter § 1441 Nr. 2 oder 3" r.ground.concernsExceptions,
  r.baseAllocation,r.business.applies r.pool.debt r.originatingEvent]

def InternalDebtReview.individuallyAssigned (r : InternalDebtReview) : Guard := .all [
  r.baseAllocation,.deny (.any [r.incomeException,r.businessException])]

def InternalDebtReview.rules (r : InternalDebtReview) : List (Branch String) :=
  let d := r.pool.debt
  let subject := d.debt ++ " / " ++ d.debtor
  let time := some d.management.community.reviewedAt
  let core := emit "gesamtgutsverbindlichkeit-traegt-ehegatte-im-innenverhaeltnis" subject
    "Diese Gesamtgutsverbindlichkeit fällt im Innenverhältnis dem Ehegatten zur Last, in dessen Person sie entstanden ist."
    [allocationSource,r.ground.source].eraseDups r.individuallyAssigned time
  let exceptions := [
    emit "innenzuordnung-weicht-bei-einkunftsfinanzierter-sondergutslast" subject
      "Bei der bezeichneten Last des Sonderguts greift die Ausnahme zur Innenzuordnung nach § 1441 Nr. 2 oder 3."
      [incomeSource] r.incomeException time,
    emit "innenzuordnung-weicht-bei-betrieb-fuer-rechnung-des-gesamtguts" subject
      "Die auf den Betrieb für Rechnung des Gesamtguts zurückgehende Verbindlichkeit fällt unter die Ausnahme zu § 1441 Nr. 2 oder 3."
      [match r.business with | .linked business => business.ground.source | _ => poolBusinessSource]
      r.businessException time]
  let older := match r.ground with
    | .direct (.privateProperty p) =>
      [emit "innenzuordnung-auch-fuer-vorher-entstandene-verbindlichkeit" subject
        "Diese zugeordnete Schuld fällt dem Ehegatten im Innenverhältnis auch bei Entstehung vor Gütergemeinschaft oder vor privater Vermögenszuordnung zur Last."
        [earlierPropertySource] (.all [r.individuallyAssigned,p.beforeChange d]) time]
    | _ => []
  core :: exceptions ++ older

end GermanLegalLean.BGB.CommunityInternalDebts
