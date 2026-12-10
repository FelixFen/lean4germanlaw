import GermanLegalLean.Statutes.BGB.CommunityInternalDebts

namespace GermanLegalLean.BGB.CommunityInternalCosts

open FamilySupport CommunityAssetHoldings CommunityDebtLiability CommunityInternalDebts
open KinshipAndParentage (Event)

abbrev betweenSpousesSource := "bgb.1443.1.1.inter-spouse-case-costs-follow-general-law"
abbrev thirdPartySource := "bgb.1443.2.1.non-managing-spouse-generally-bears-third-party-litigation-costs"
abbrev judgmentSource := "bgb.1443.2.2.costs-charge-pool-when-judgment-operates-against-it"
abbrev justifiedPersonalSource := "bgb.1443.2.2.justified-costs-of-personal-matter-charge-the-pool"
abbrev justifiedPoolDebtSource := "bgb.1443.2.2.justified-costs-of-pool-debt-litigation-charge-the-pool"
abbrev preservedSource := "bgb.1443.2.2.preserve-1441-number-3-and-1442"

inductive Parties where
  | betweenSpouses (first second : String)
  | againstThird (spouse third : String)
  | unknown | disputed
  deriving Repr

structure CostBasis where
  debt : Debt
  docket : String
  portion : String
  parties : Parties
  incurred : Event
  proceededAt : Event
  managementWhileProceeding : ManagementAtEvent
  verifiedCostsFromExactlyThisLitigation : Evidence := .unknown
  deriving Repr

def CostBasis.matches (c : CostBasis) (source : String) : Guard := .all [
  c.debt.baseline source,
  .check "Kostenschuld, Verfahrensakte und gegebenenfalls der zugeordnete Kostenanteil sind bezeichnet"
    (!c.docket.isEmpty && !c.portion.isEmpty),
  c.debt.originTime c.incurred source,
  fact source "Die nachgewiesene Kostenschuld betrifft genau diesen bestimmten Teil des Rechtsstreits"
    c.verifiedCostsFromExactlyThisLitigation]

def CostBasis.betweenSpouses (c : CostBasis) : Guard :=
  let source := betweenSpousesSource
  let marriage := c.debt.management.community.marriage
  .all [c.matches source,
    match c.parties with
    | .betweenSpouses first second => .check "Der Rechtsstreit wurde zwischen genau diesen beiden Ehegatten geführt"
        (marriage.contains first && marriage.contains second && first != second)
    | .againstThird .. => .bottom
    | .unknown => gap source "Parteien des konkreten Rechtsstreits sind ermittelt"
    | .disputed => fact source "Parteien des konkreten Rechtsstreits sind streitig" .disputed]

def CostBasis.otherSpouseAgainstThird (c : CostBasis) : Guard :=
  let source := thirdPartySource
  let m := c.debt.management
  .all [c.matches source,
    match c.parties with
    | .againstThird actor third => .check "Der nicht verwaltende Ehegatte führte den bezeichneten Rechtsstreit mit einem Dritten"
        (c.debt.debtor == actor && !third.isEmpty && !m.community.marriage.contains third)
    | .betweenSpouses .. => .bottom
    | .unknown => gap source "Parteienrolle des nicht verwaltenden Ehegatten in diesem Verfahren ist geprüft"
    | .disputed => fact source "Parteienrolle des nicht verwaltenden Ehegatten ist streitig" .disputed,
    c.debt.originTime c.proceededAt source,
    c.managementWhileProceeding.applyFor c.debt c.proceededAt source (fun atProceeding =>
      .check "Der Ehegatte verwaltete das Gesamtgut bei Führung dieses Prozesses nicht" (c.debt.debtor == atProceeding.other))]

structure GeneralCostAllocation where
  docket : String
  portion : String
  assignedSpouse : String
  generalRulesAssignThisPortion : Evidence := .unknown
  deriving Repr

def GeneralCostAllocation.assigned (g : GeneralCostAllocation) (c : CostBasis) : Guard :=
  let source := betweenSpousesSource
  .all [c.betweenSpouses,
    if g.docket == c.docket && g.portion == c.portion && c.debt.management.community.marriage.contains g.assignedSpouse then
      fact source "Die allgemeinen Kostenvorschriften weisen dem Ehegatten genau diesen Teil der Kosten zu"
        g.generalRulesAssignThisPortion
    else gap source "Allgemeine Kostenentscheidung und dieser Kostenanteil gehören zum selben Rechtsstreit"]

inductive MatterReview where
  | personal (docket : String) (concernsThisSpousesPersonalMatter : Evidence)
  | debtOfPool (docket : String) (pool : PoolDebtReview) (exactClaimInDispute : Evidence)
  | neither (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

def MatterReview.exception (matter : MatterReview) (c : CostBasis) : Guard :=
  match matter with
  | .personal docket concerns =>
    if docket == c.docket then fact justifiedPersonalSource "Der Rechtsstreit betrifft eine persönliche Angelegenheit dieses Ehegatten" concerns
    else gap justifiedPersonalSource "Die persönliche Angelegenheit gehört zum geprüften Rechtsstreit"
  | .debtOfPool docket pool exact =>
    let p := pool.debt
    let m := c.debt.management.community
    if docket == c.docket && p.debtor == c.debt.debtor && p.debt != c.debt.debt &&
        p.management.community.marriage == m.marriage && p.management.community.agreement.contract.id == m.agreement.contract.id &&
        p.management.community.reviewedAt ≤ m.reviewedAt then
      .all [pool.supportedFromPool,
        fact justifiedPoolDebtSource "Im Rechtsstreit wurde gerade die zugeordnete Gesamtgutsverbindlichkeit dieses Ehegatten geprüft" exact]
    else gap justifiedPoolDebtSource "Das andere festgestellte Schuldverhältnis gehört zum geprüften Rechtsstreit"
  | .neither .yes => .bottom
  | .neither .disputed | .disputed => fact justifiedPersonalSource "Grund des Rechtsstreits ist streitig" .disputed
  | _ => gap justifiedPersonalSource "Persönliche Angelegenheit oder Bezug zu einer Gesamtgutsverbindlichkeit sind konkret geprüft"

inductive PreservedAllocation where
  | under1441 (internal : InternalDebtReview)
  | noneFound (checked : Evidence)
  | unknown | disputed
  deriving Repr

def PreservedAllocation.applies (p : PreservedAllocation) (c : CostBasis) : Guard :=
  let source := preservedSource
  match p with
  | .under1441 internal =>
    let d := internal.pool.debt
    let context := c.debt.management.community
    match internal.ground with
    | .litigation origin =>
      if origin.docket == c.docket && d.debt == c.debt.debt && d.debtor == c.debt.debtor &&
          d.management.community.marriage == context.marriage &&
          d.management.community.agreement.contract.id == context.agreement.contract.id &&
          d.management.community.reviewedAt == context.reviewedAt then
        internal.individuallyAssigned
      else gap source "Fortgeltende Innenzuordnung nach §§ 1441, 1442 erfasst konkret diesen Kostenanteil und denselben Rechtsstreit"
    | _ => gap source "Für gerade diese Prozesskosten wird die Regelung des § 1441 Nr. 3 geprüft"
  | .noneFound .yes => .bottom
  | .noneFound .disputed | .disputed => fact source "Fortgeltende Innenzuordnung nach § 1441 Nr. 3 oder Wirkung des § 1442 sind streitig" .disputed
  | _ => gap source "Die Fortgeltung der Innenzuordnung aus § 1441 Nr. 3 einschließlich ihrer Ausnahmen ist für diese Kosten geprüft"

structure CostReview where
  basis : CostBasis
  matter : MatterReview
  preserved : PreservedAllocation
  judgmentBindsPool : Evidence := .unknown
  expenditureJustified : Evidence := .unknown
  deriving Repr

def CostReview.judgmentGround (r : CostReview) : Guard :=
  fact judgmentSource "Das Urteil im bezeichneten Rechtsstreit ist gegenüber dem Gesamtgut wirksam" r.judgmentBindsPool

def CostReview.justifiedGround (r : CostReview) : Guard := .all [
  r.matter.exception r.basis,
  fact justifiedPersonalSource "Gerade für den geprüften Kostenanteil war die Aufwendung nach den Umständen geboten"
    r.expenditureJustified]

def CostReview.unaffected (r : CostReview) : Guard := r.preserved.applies r.basis

def CostReview.poolBears (r : CostReview) : Guard := .all [
  r.basis.otherSpouseAgainstThird,.any [r.judgmentGround,r.justifiedGround],.deny r.unaffected]

def CostReview.spouseBears (r : CostReview) : Guard := .all [
  r.basis.otherSpouseAgainstThird,.any [r.unaffected,.deny (.any [r.judgmentGround,r.justifiedGround])]]

def GeneralCostAllocation.rule (g : GeneralCostAllocation) (c : CostBasis) : Branch String :=
  emit "eheprozess-kosten-nach-allgemeiner-kostenzuordnung" (c.docket ++ " / " ++ c.portion ++ " / " ++ g.assignedSpouse)
    "Diesen Kostenanteil des Rechtsstreits untereinander trägt im Innenverhältnis der nach allgemeinen Vorschriften verpflichtete Ehegatte."
    [betweenSpousesSource] (g.assigned c) c.incurred.time

def CostReview.rules (r : CostReview) : List (Branch String) :=
  let c := r.basis
  let subject := c.docket ++ " / " ++ c.portion ++ " / " ++ c.debt.debtor
  let time := some c.debt.management.community.reviewedAt
  let applies := r.poolBears
  let grounds := [
    emit "nichtverwaltender-ehegatte-traegt-zugeordneten-kostenanteil" subject
      "Im Innenverhältnis trägt der nicht verwaltende Ehegatte diesen Teil der Kosten seines Rechtsstreits mit dem Dritten."
      (if r.unaffected.established then [thirdPartySource,preservedSource] else [thirdPartySource]) r.spouseBears time,
    emit "kosten-traegt-gesamtgut-bei-wirksamem-urteil" subject
      "Die Kosten fallen im Innenverhältnis dem Gesamtgut aufgrund des ihm gegenüber wirksamen Urteils zur Last."
      [judgmentSource] (.all [applies,r.judgmentGround]) time,
    emit "anderweitige-innenzuordnung-fuer-diese-rechtsstreitskosten-bleibt-wirksam" subject
      "Die Zuordnung der konkret bezeichneten Prozesskosten nach § 1441 Nr. 3 bleibt einschließlich der Prüfung nach § 1442 wirksam."
      [preservedSource] (.all [c.otherSpouseAgainstThird,r.unaffected]) time]
  let justified := match r.matter with
    | .personal .. =>
      [emit "gebotene-kosten-persoenlicher-angelegenheit-traegt-gesamtgut" subject
        "Die den Umständen nach gebotenen Kosten der persönlichen Angelegenheit fallen im Innenverhältnis dem Gesamtgut zur Last."
        [justifiedPersonalSource] (.all [applies,r.justifiedGround]) time]
    | .debtOfPool .. =>
      [emit "gebotene-kosten-gesamtgutsverbindlichkeit-traegt-gesamtgut" subject
        "Die den Umständen nach gebotenen Kosten des Streits um die Gesamtgutsverbindlichkeit fallen im Innenverhältnis dem Gesamtgut zur Last."
        [justifiedPoolDebtSource] (.all [applies,r.justifiedGround]) time]
    | _ => []
  grounds ++ justified

end GermanLegalLean.BGB.CommunityInternalCosts
