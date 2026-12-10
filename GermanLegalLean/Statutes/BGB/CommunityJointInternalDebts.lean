import GermanLegalLean.Statutes.BGB.CommunityJointLiability
import GermanLegalLean.Statutes.BGB.CommunityInternalDebts

namespace GermanLegalLean.BGB.CommunityJointInternalDebts

open FamilySupport
open CommunityJointLiability
open CommunityInternalDebts (AllocationContext Tort CriminalProceeding PrivateRelationship ChargeAssessment BusinessAssessment)
open KinshipAndParentage (Event)

abbrev allocationSource := "bgb.1463.1.internal-incidence-of-listed-community-debts"
abbrev tortSource := "bgb.1463.1.1.1.spouse-bears-debt-from-own-post-entry-tort"
abbrev prosecutionSource := "bgb.1463.1.1.1.spouse-bears-debt-from-criminal-process-for-own-tort"
abbrev propertySource := "bgb.1463.1.1.2.spouse-bears-debt-related-to-own-reserved-or-separate-property"
abbrev earlierPropertySource := "bgb.1463.1.1.2.internal-property-debt-can-precede-community-or-classification"
abbrev associatedLitigationSource := "bgb.1463.1.1.3.spouse-bears-litigation-costs-over-covered-debt"
abbrev incomeSource := "bgb.1464.1.exception-for-special-property-charges-usually-paid-from-income"
abbrev poolBusinessSource := "bgb.1464.2.exception-for-liability-from-business-run-for-the-pool"
abbrev poolBusinessRightSource := "bgb.1464.2.exception-for-liability-from-right-or-possession-of-pool-business"

def allocationContext (d : Debt) : AllocationContext :=
  ⟨d.management.community,d.id,d.debtor⟩

inductive DirectGround where
  | tort (conduct : Tort) (debtFromThisAct : Evidence)
  | prosecution (history : CriminalProceeding)
  | privateProperty (relation : PrivateRelationship)
  deriving Repr

def DirectGround.source : DirectGround → String
  | .tort .. => tortSource
  | .prosecution _ => prosecutionSource
  | .privateProperty _ => propertySource

def DirectGround.fits (g : DirectGround) (d : Debt) : Guard :=
  let context := allocationContext d
  match g with
  | .tort t causal => .all [t.afterCommencementFor context tortSource,
    fact tortSource "Die bezeichnete Verbindlichkeit entstand gerade aus dieser unerlaubten Handlung" causal]
  | .prosecution history => history.fitsFor context prosecutionSource
  | .privateProperty relation =>
    if relation.classification.community.agreement.begins.time != context.community.agreement.begins.time then
      gap propertySource "Die Beurteilung gehört zur konkreten Gütergemeinschaft und ihrer zeitlichen Zuordnung"
    else relation.fitsFor context propertySource

structure LitigatedGround where
  docket : String
  portion : String
  underlying : Debt
  causeInDispute : DirectGround
  costsActuallyAttributedToThisDispute : Evidence := .unknown
  exactLitigatedConnection : Evidence := .unknown
  coversLitigatedClaimWithoutEstablishedDebt : Evidence := .unknown
  deriving Repr

def LitigatedGround.costReview (g : LitigatedGround) (pool : PoolReview) : Option LitigationCost :=
  let matching := pool.origin.components.filterMap (fun origin => match origin with
    | .litigation cost => if cost.docket == g.docket then some cost else none
    | _ => none)
  match matching with | [cost] => some cost | _ => none

def LitigatedGround.fits (g : LitigatedGround) (pool : PoolReview) : Guard :=
  let d := pool.debt
  let c := d.management.community
  let u := g.underlying.management.community
  .all [
    .check "Kostenanteil, Rechtsstreit und streitgegenständliche Forderung betreffen denselben Ehegatten und dieselbe Gütergemeinschaft"
      (!g.docket.isEmpty && !g.portion.isEmpty && !g.underlying.id.isEmpty && g.underlying.id != d.id &&
        g.underlying.debtor == d.debtor && u.marriage == c.marriage && u.agreement.contract.id == c.agreement.contract.id &&
        u.agreement.begins.time == c.agreement.begins.time && u.reviewedAt ≤ c.reviewedAt),
    (match g.costReview pool with
    | some recorded => recorded.fits d
    | none => gap associatedLitigationSource "Gesamtgutsverbindlichkeit erfasst genau die konkrete Kostenschuld dieses Rechtsstreits"),
    fact associatedLitigationSource "Gerade der bezeichnete Teil der Kosten stammt aus dem zugeordneten Rechtsstreit"
      g.costsActuallyAttributedToThisDispute,
    fact associatedLitigationSource "Der Rechtsstreit betrifft gerade die Verbindlichkeit der in § 1463 Nummer 1 oder 2 bezeichneten Art"
      g.exactLitigatedConnection,
    .any [
      fact associatedLitigationSource "Die konkret streitgegenständliche Grundverbindlichkeit ist belegt" g.underlying.claimAgainstThisSpouse,
      fact associatedLitigationSource "Die konkret streitgegenständliche Forderung fällt auch ohne belegte Grundverbindlichkeit nach gesonderter Prüfung unter § 1463 Nummer 3"
        g.coversLitigatedClaimWithoutEstablishedDebt],
    g.causeInDispute.fits g.underlying]

inductive AllocationGround where
  | direct (cause : DirectGround)
  | litigation (cause : LitigatedGround)
  | absent (checked : Evidence)
  | unknown | disputed
  deriving Repr

def AllocationGround.source : AllocationGround → String
  | .direct cause => cause.source
  | .litigation _ => associatedLitigationSource
  | _ => allocationSource

def AllocationGround.concernsExceptions : AllocationGround → Bool
  | .direct (.privateProperty _) | .litigation _ => true
  | _ => false

structure InternalDebtReview where
  pool : PoolReview
  ground : AllocationGround
  charge : ChargeAssessment
  business : BusinessAssessment
  deriving Repr

def InternalDebtReview.baseAllocation (r : InternalDebtReview) : Guard := .all [
  r.pool.recoverable,
  match r.ground with
  | .direct cause => cause.fits r.pool.debt
  | .litigation cause => cause.fits r.pool
  | .absent .yes => .bottom
  | .absent .disputed | .disputed => fact allocationSource "Der konkrete Innenzuordnungsgrund ist streitig" .disputed
  | _ => gap allocationSource "Die Grundlage der Zuordnung dieser Gesamtgutsverbindlichkeit ist bestimmt"]

def InternalDebtReview.originatingEvent (r : InternalDebtReview) : Option Event :=
  match r.ground with
  | .direct (.privateProperty relation) => some relation.debtIncurred
  | .litigation cause => (cause.costReview r.pool).map (·.arose)
  | _ => none

def InternalDebtReview.incomeException (r : InternalDebtReview) : Guard := .all [
  .check "Die Innenzuordnung folgt grundsätzlich aus § 1463 Nummer 2 oder 3" r.ground.concernsExceptions,
  r.baseAllocation,r.charge.appliesFor (allocationContext r.pool.debt) incomeSource]

def InternalDebtReview.businessException (r : InternalDebtReview) : Guard := .all [
  .check "Die Innenzuordnung folgt grundsätzlich aus § 1463 Nummer 2 oder 3" r.ground.concernsExceptions,
  r.baseAllocation,r.business.appliesFor (allocationContext r.pool.debt) r.originatingEvent poolBusinessSource poolBusinessRightSource]

def InternalDebtReview.individuallyAssigned (r : InternalDebtReview) : Guard :=
  .all [r.baseAllocation,.deny (.any [r.incomeException,r.businessException])]

def InternalDebtReview.burdenAtEnd (r : InternalDebtReview) (atEnd : Tick)
    (continuesUntilThatEnd : Evidence) : InternalBurden :=
  let d := r.pool.debt
  if r.individuallyAssigned.established && d.management.community.reviewedAt ≤ atEnd &&
      atEnd ≤ d.management.community.agreement.contract.asOf then
    .individually d.debtor d.id atEnd continuesUntilThatEnd
  else .unknown

def InternalDebtReview.rules (r : InternalDebtReview) : List (Branch String) :=
  let d := r.pool.debt
  let subject := d.id ++ " / " ++ d.debtor
  let time := some d.management.community.reviewedAt
  let poolBusinessExceptionSource := match r.business with
    | .linked business => match business.ground with | .operation => poolBusinessSource | _ => poolBusinessRightSource
    | _ => poolBusinessSource
  let base := [
    emit "ehegatte-traegt-gemeinschaftsschuld-im-innenverhaeltnis" subject
      "Im Innenverhältnis fällt die bezeichnete Gesamtgutsverbindlichkeit dem Ehegatten zur Last, in dessen Person sie entstand."
      [allocationSource,r.ground.source].eraseDups r.individuallyAssigned time,
    emit "innenausnahme-fuer-einkunftsfinanzierte-sondergutslast" subject
      "Auf die aus Sondergutseinkünften üblicherweise beglichene Last findet die Innenzuordnung nach § 1463 Nummer 2 oder 3 keine Anwendung."
      [incomeSource] r.incomeException time,
    emit "innenausnahme-fuer-erwerbsgeschaeft-auf-rechnung-des-gesamtguts" subject
      "Die Zuordnung nach § 1463 Nummer 2 oder 3 weicht wegen des konkret bezeichneten Erwerbsgeschäfts für Rechnung des Gesamtguts."
      [poolBusinessExceptionSource] r.businessException time]
  let historical := match r.ground with
    | .direct (.privateProperty relation) =>
      [emit "innenzuordnung-erfasst-auch-aeltere-verbindlichkeit-zu-vorbehalts-oder-sondergut" subject
        "Die heute dem bezeichneten Vermögensgegenstand zugeordnete Verbindlichkeit fiel schon vor Eintritt der Gemeinschaft oder vor ihrer privaten Vermögenszuordnung an."
        [earlierPropertySource]
        (.all [r.individuallyAssigned,relation.beforeChangeFor (allocationContext d) propertySource earlierPropertySource]) time]
    | _ => []
  base ++ historical

end GermanLegalLean.BGB.CommunityJointInternalDebts
