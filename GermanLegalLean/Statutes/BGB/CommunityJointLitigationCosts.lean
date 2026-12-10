import GermanLegalLean.Statutes.BGB.CommunityJointInternalDebts
import GermanLegalLean.Statutes.BGB.CommunityInternalCosts

namespace GermanLegalLean.BGB.CommunityJointLitigationCosts

open FamilySupport CommunityJointLiability CommunityJointInternalDebts
open CommunityInternalCosts (Parties GeneralCostAllocation)
open KinshipAndParentage (Event)

abbrev betweenSpousesSource := "bgb.1465.1.1.inter-spouse-case-costs-follow-general-law"
abbrev thirdPartySource := "bgb.1465.2.1.spouse-generally-bears-own-third-party-litigation-costs"
abbrev judgmentSource := "bgb.1465.2.2.costs-charge-pool-when-judgment-operates-against-it"
abbrev justifiedPersonalSource := "bgb.1465.2.2.justified-costs-of-personal-matter-charge-the-pool"
abbrev justifiedPoolDebtSource := "bgb.1465.2.2.justified-costs-of-pool-debt-litigation-charge-the-pool"
abbrev preservedSource := "bgb.1465.2.2.preserve-1463-number-3-and-1464"

structure CostBasis where
  debt : Debt
  docket : String
  portion : String
  parties : Parties
  incurred : Event
  proceededAt : Event
  managementWhileProceeding : HistoricalManagement
  verifiedCostsFromExactlyThisLitigation : Evidence := .unknown
  deriving Repr

def CostBasis.matches (c : CostBasis) (source : String) : Guard := .all [
  c.debt.baseline source,
  .check "Rechtsstreit und der geprüfte Kostenanteil sind genau bezeichnet" (!c.docket.isEmpty && !c.portion.isEmpty),
  c.debt.occurred c.incurred source,
  c.debt.during c.proceededAt source,
  c.managementWhileProceeding.applies c.debt c.proceededAt source,
  fact source "Die rechtswirksam entstandene Kostenschuld betrifft genau den bezeichneten Teil dieses Rechtsstreits"
    c.verifiedCostsFromExactlyThisLitigation]

def CostBasis.betweenSpouses (c : CostBasis) : Guard :=
  let source := betweenSpousesSource
  let marriage := c.debt.management.community.marriage
  .all [c.matches source,
    match c.parties with
    | .betweenSpouses first second => .check "Der Rechtsstreit wurde zwischen genau diesen beiden Ehegatten geführt"
        (first != second && marriage.contains first && marriage.contains second)
    | .againstThird .. => .bottom
    | .unknown => gap source "Die Parteien des Rechtsstreits sind festgestellt"
    | .disputed => fact source "Die Parteien des Rechtsstreits sind streitig" .disputed]

def CostBasis.spouseAgainstThird (c : CostBasis) : Guard :=
  let source := thirdPartySource
  let marriage := c.debt.management.community.marriage
  .all [c.matches source,
    match c.parties with
    | .againstThird actor third => .check "Der bezeichnete Ehegatte führte den Prozess mit einem Dritten"
        (actor == c.debt.debtor && !third.isEmpty && !marriage.contains third)
    | .betweenSpouses .. => .bottom
    | .unknown => gap source "Rollen des prozessführenden Ehegatten und der dritten Person sind festgestellt"
    | .disputed => fact source "Parteienrollen im Rechtsstreit sind streitig" .disputed]

def CostBasis.allocationByGeneralRules (c : CostBasis) (g : GeneralCostAllocation) : Guard := .all [
  c.betweenSpouses,
  if g.docket == c.docket && g.portion == c.portion && c.debt.management.community.marriage.contains g.assignedSpouse then
    fact betweenSpousesSource "Die allgemeinen Kostenvorschriften ordnen diesem Ehegatten gerade diesen Kostenanteil zu"
      g.generalRulesAssignThisPortion
  else gap betweenSpousesSource "Rechtsstreit, Kostenanteil und Zuordnung durch die allgemeinen Kostenvorschriften stimmen überein"]

def CostBasis.byGeneralRules (c : CostBasis) (g : GeneralCostAllocation) : Branch String :=
  emit "kosten-zwischen-ehegatten-nach-allgemeinen-vorschriften" (c.docket ++ " / " ++ c.portion ++ " / " ++ g.assignedSpouse)
    "Diesen Kostenanteil im Rechtsstreit der Ehegatten untereinander trägt der nach allgemeinen Vorschriften verpflichtete Ehegatte."
    [betweenSpousesSource] (c.allocationByGeneralRules g) c.incurred.time

inductive MatterReview where
  | personal (docket spouse : String) (concernsThisSpousesPersonalMatter : Evidence)
  | debtOfPool (docket : String) (liability : PoolReview) (exactClaimInDispute : Evidence)
  | neither (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

def MatterReview.qualified (matter : MatterReview) (c : CostBasis) : Guard :=
  match matter with
  | .personal docket spouse concerns =>
    if docket == c.docket && spouse == c.debt.debtor then
      fact justifiedPersonalSource "Dieser Rechtsstreit betrifft eine persönliche Angelegenheit des prozessführenden Ehegatten" concerns
    else gap justifiedPersonalSource "Die persönliche Angelegenheit gehört zu diesem Rechtsstreit und diesem Ehegatten"
  | .debtOfPool docket review exact =>
    let d := review.debt
    let former := d.management.community
    let current := c.debt.management.community
    if docket == c.docket && d.id != c.debt.id && d.debtor == c.debt.debtor &&
        former.marriage == current.marriage && former.agreement.contract.id == current.agreement.contract.id &&
        former.agreement.begins.time == current.agreement.begins.time && former.reviewedAt ≤ current.reviewedAt then
      .all [review.recoverable,
        fact justifiedPoolDebtSource "Gegenstand des Rechtsstreits war die genau zugeordnete Gesamtgutsverbindlichkeit dieses Ehegatten" exact]
    else gap justifiedPoolDebtSource "Die bezeichnete Verbindlichkeit betrifft genau diesen Rechtsstreit und diesen Ehegatten"
  | .neither .yes => .bottom
  | .neither .disputed | .disputed => fact justifiedPersonalSource "Die maßgebliche Verfahrensangelegenheit ist streitig" .disputed
  | _ => gap justifiedPersonalSource "Persönliche Angelegenheit oder streitgegenständliche Gesamtgutsverbindlichkeit ist konkret bestimmt"

inductive PreservedAllocation where
  | accordingTo1463 (internal : InternalDebtReview)
  | noneFound (checked : Evidence)
  | unknown | disputed
  deriving Repr

def PreservedAllocation.applies (p : PreservedAllocation) (c : CostBasis) : Guard :=
  let source := preservedSource
  match p with
  | .accordingTo1463 internal =>
    let d := internal.pool.debt
    let former := d.management.community
    let current := c.debt.management.community
    match internal.ground with
    | .litigation ground =>
      if ground.docket == c.docket && ground.portion == c.portion && d.id == c.debt.id &&
          d.debtor == c.debt.debtor && d.creditor == c.debt.creditor &&
          former.marriage == current.marriage && former.agreement.contract.id == current.agreement.contract.id &&
          former.agreement.begins.time == current.agreement.begins.time && former.reviewedAt == current.reviewedAt then
        match ground.costReview internal.pool with
        | some cost =>
          if cost.arose.time == c.incurred.time then internal.individuallyAssigned
          else gap source "Die zugeordnete Kostenschuld entstand zum konkret geprüften Zeitpunkt"
        | none => gap source "Die aufrechterhaltene Innenzuordnung gehört zu der bezeichneten Kostenschuld"
      else gap source "Die Sonderzuordnung betrifft denselben Gläubiger und Kostenanteil des bezeichneten Rechtsstreits"
    | _ => gap source "Auf genau diese Prozesskosten ist die Prüfung nach § 1463 Nummer 3 bezogen"
  | .noneFound .yes => .bottom
  | .noneFound .disputed | .disputed => fact source "Innenzuordnung nach § 1463 Nummer 3 oder Wirkung des § 1464 sind streitig" .disputed
  | _ => gap source "Die Innenzuordnung nach § 1463 Nummer 3 einschließlich ihrer Ausnahmen ist für den Kostenanteil geprüft"

inductive JudgmentReview where
  | examined (docket : String) (atTime : Tick) (operatesAgainstPool : Evidence)
  | unknown | disputed
  deriving Repr

structure CostsReview where
  basis : CostBasis
  matter : MatterReview
  preserved : PreservedAllocation
  judgment : JudgmentReview := .unknown
  expenditureJustified : Evidence := .unknown
  deriving Repr

def CostsReview.judgmentGround (r : CostsReview) : Guard :=
  match r.judgment with
  | .examined docket atTime effect =>
    if docket == r.basis.docket && atTime == r.basis.debt.management.community.reviewedAt then
      fact judgmentSource "Genau das Urteil in diesem Rechtsstreit wirkt gegenüber dem bezeichneten Gesamtgut" effect
    else gap judgmentSource "Die Wirkung des Urteils ist gerade für diesen Rechtsstreit und den Bewertungszeitpunkt geklärt"
  | .unknown => gap judgmentSource "Die Wirkung des zugeordneten Urteils gegenüber dem Gesamtgut ist geprüft"
  | .disputed => fact judgmentSource "Die Wirkung des zugeordneten Urteils gegenüber dem Gesamtgut ist streitig" .disputed

def CostsReview.justifiedGround (r : CostsReview) : Guard := .all [
  r.matter.qualified r.basis,
  fact justifiedPersonalSource "Die Aufwendung des konkreten Kostenanteils war den Umständen nach geboten" r.expenditureJustified]

def CostsReview.unaffected (r : CostsReview) : Guard := r.preserved.applies r.basis

def CostsReview.poolBears (r : CostsReview) : Guard := .all [
  r.basis.spouseAgainstThird,.any [r.judgmentGround,r.justifiedGround],.deny r.unaffected]

def CostsReview.spouseBears (r : CostsReview) : Guard := .all [
  r.basis.spouseAgainstThird,.any [r.unaffected,.deny (.any [r.judgmentGround,r.justifiedGround])]]

def CostsReview.rules (r : CostsReview) : List (Branch String) :=
  let c := r.basis
  let subject := c.docket ++ " / " ++ c.portion ++ " / " ++ c.debt.debtor
  let time := some c.debt.management.community.reviewedAt
  let common := [
    emit "prozessfuehrender-ehegatte-traegt-diesen-kostenanteil" subject
      "Im Innenverhältnis trägt der prozessführende Ehegatte den konkret bezeichneten Kostenanteil seines Rechtsstreits mit dem Dritten."
      (if r.unaffected.established then [thirdPartySource,preservedSource] else [thirdPartySource]) r.spouseBears time,
    emit "kosten-traegt-gesamtgut-infolge-wirksamkeit-des-urteils" subject
      "Aufgrund des gegenüber dem Gesamtgut wirksamen Urteils fallen die bezeichneten Kosten im Innenverhältnis dem Gesamtgut zur Last."
      [judgmentSource] (.all [r.poolBears,r.judgmentGround]) time,
    emit "innenzuordnung-nach-1463-und-1464-bleibt-wirksam" subject
      "Die konkret geprüfte Innenzuordnung nach § 1463 Nummer 3 bleibt einschließlich der Ausnahmen aus § 1464 wirksam."
      [preservedSource] (.all [c.spouseAgainstThird,r.unaffected]) time]
  match r.matter with
  | .personal .. => common ++ [
    emit "gebotene-kosten-einer-persoenlichen-angelegenheit-traegt-gesamtgut" subject
      "Die den Umständen nach gebotenen Kosten des Rechtsstreits um die persönliche Angelegenheit fallen dem Gesamtgut zur Last."
      [justifiedPersonalSource] (.all [r.poolBears,r.justifiedGround]) time]
  | .debtOfPool .. => common ++ [
    emit "gebotene-kosten-des-streits-ueber-diese-gesamtgutsschuld-traegt-gesamtgut" subject
      "Die den Umständen nach gebotenen Kosten des Rechtsstreits um die bezeichnete Gesamtgutsverbindlichkeit fallen dem Gesamtgut zur Last."
      [justifiedPoolDebtSource] (.all [r.poolBears,r.justifiedGround]) time]
  | _ => common

end GermanLegalLean.BGB.CommunityJointLitigationCosts
