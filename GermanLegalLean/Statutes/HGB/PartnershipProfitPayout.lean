import GermanLegalLean.Statutes.HGB.PartnershipAccountsApproval

namespace GermanLegalLean.HGB.PartnershipProfitPayout

open BGB.AvoidanceGrounds (Observation)
open Std.Internal (Rat)

abbrev claimSource := "hgb.122.1.1.pay-profit-share-from-approved-accounts"
abbrev harmSource := "hgb.122.1.2.limit-payout-to-prevent-manifest-harm"
abbrev contributionSource := "hgb.122.1.2.withhold-unpaid-due-contribution"

structure Demand where
  companyId : String
  partner : String
  accountsId : String
  received : Observation
  deriving Repr

inductive HarmLimit where
  | none
  | provenCeiling (maximumCents : Nat)
  | unresolved
  deriving Repr

structure Contribution where
  remainingCents : Nat
  validlyAgreed : Evidence
  due : Observation
  deriving Repr

structure Claim where
  approval : PartnershipAccountsApproval.Approval
  distribution : PartnershipAnnualAccounts.Distribution
  recipient : String
  statutoryPayoutApplies : Evidence
  paymentDemand : Demand
  harmLimit : HarmLimit
  contributions : List Contribution
  contributionHistoryComplete : Evidence
  deriving Repr

def Claim.shareCents (c : Claim) : Option Rat :=
  let a := c.approval
  a.accounts.shareCents a.governance a.year c.distribution c.recipient

def Claim.accrues (c : Claim) : Guard := .all [
  c.approval.bindsCompanyInternally,
  .fact "Der gesetzliche Auszahlungsanspruch gilt für den konkreten Gewinnanteil"
    c.statutoryPayoutApplies [claimSource],
  .check "Die anspruchsberechtigte Person gehört zur Gesellschaft"
    (c.approval.governance.roster.any (·.partner == c.recipient)),
  match c.shareCents with
  | some amount => .check "Der festgestellte Gewinnanteil ist positiv" (0 < amount)
  | none => .fact "Der Gewinnanteil der anspruchsberechtigten Person ist ungeklärt" .unknown [claimSource]]

def Claim.due (c : Claim) : Guard :=
  let d := c.paymentDemand
  .all [c.accrues,
    .check "Die Zahlungsaufforderung betrifft den konkreten Gewinnanteil derselben Gesellschaft"
      (d.companyId == c.approval.governance.companyId && d.partner == c.recipient &&
        d.accountsId == c.approval.accounts.statementId),
    d.received.seen c.approval.governance.asOf "Der berechtigte Gesellschafter hat die Auszahlung verlangt" [claimSource],
    PartnershipChallengeProcedure.ordered c.approval.defects.resolution.adopted d.received claimSource]

def Claim.capAgainstHarm (c : Claim) (amount : Rat) : Option Rat :=
  match c.harmLimit with
  | .none => some amount
  | .provenCeiling maximum =>
    let ceiling := Std.Internal.mkRat (Int.ofNat maximum) 1
    some (if amount ≤ ceiling then amount else ceiling)
  | .unresolved => none

def Contribution.unpaidDue (contribution : Contribution) (c : Claim) : Guard := .all [
  .check "Der vereinbarte Beitrag ist teilweise oder vollständig offen" (contribution.remainingCents > 0),
  .fact "Der Beitrag wurde gesellschaftsvertraglich wirksam vereinbart" contribution.validlyAgreed [contributionSource],
  contribution.due.seen c.approval.governance.asOf "Der Beitrag ist bis zum Prüfzeitpunkt fällig geworden" [contributionSource]]

def Claim.unpaidContributionsCents (c : Claim) : Option Nat :=
  if c.contributionHistoryComplete != .yes then none
  else c.contributions.foldlM (fun total contribution =>
    let state := contribution.unpaidDue c
    if state.established then some (total + contribution.remainingCents)
    else if state.established false then some total
    else none) 0

def Claim.limitedAgainstHarm (c : Claim) : Guard := .all [
  c.accrues,
  match c.shareCents with
  | some total =>
    match c.capAgainstHarm total with
    | some cap => .check "Eine volle Auszahlung wäre für die Gesellschaft offensichtlich schädlich" (cap < total)
    | none => .fact "Ob die Auszahlung die Gesellschaft offenbar schädigt, steht noch nicht fest" .unknown [harmSource]
  | none => .fact "Der zu prüfende Gewinnanteil ist ungeklärt" .unknown [harmSource]]

def Claim.limitedByContribution (c : Claim) : Guard := .all [
  c.accrues,
  match c.unpaidContributionsCents with
  | some due => .check "Mindestens ein vereinbarter fälliger Beitrag ist noch nicht entrichtet" (due > 0)
  | none => .fact "Die Höhe fälliger unbeglichener Beiträge steht noch nicht fest" .unknown [contributionSource]]

def Claim.payableCents (c : Claim) : Option Rat := do
  if !c.due.established then none
  else
    let amount ← c.shareCents
    let cap ← c.capAgainstHarm amount
    if cap == 0 then return cap
    else
      let reserve ← c.unpaidContributionsCents
      let value := Std.Internal.mkRat (Int.ofNat reserve) 1
      let afterContribution := if amount ≤ value then 0 else amount - value
      return if cap ≤ afterContribution then cap else afterContribution

end GermanLegalLean.HGB.PartnershipProfitPayout
