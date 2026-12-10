import Std.Internal.Rat
import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure

namespace GermanLegalLean.HGB.PartnershipInterest

open BGB.AvoidanceGrounds (Moment Observation)
open Std.Internal (Rat mkRat)

abbrev reimbursementSource := "hgb.119.1.1.reimbursement-at-commercial-statutory-rate"
abbrev contributionSource := "hgb.119.2.1.withheld-due-contribution"
abbrev cashDeliverySource := "hgb.119.2.1.withheld-company-receipts"
abbrev withdrawalSource := "hgb.119.2.1.unauthorized-withdrawal-for-own-account"
abbrev furtherLossSource := "hgb.119.2.2.additional-loss-remains-recoverable"

def statutoryBasisPoints : Nat := 500

structure AccrualSlice where
  elapsedYears : Rat
  principalCents : Nat
  deriving Repr

def AccrualSlice.amountCents (s : AccrualSlice) : Option Rat :=
  if s.elapsedYears < 0 then none
  else some (s.elapsedYears * mkRat (Int.ofNat (s.principalCents * statutoryBasisPoints)) 10000)

structure Context where
  company : GeneralPartnership.Company
  member : PartnershipChallengeStanding.Membership
  statutoryRuleApplies : Evidence
  deriving Repr

def Context.asOf (c : Context) : Moment := c.company.business.atTime

def Context.scope (c : Context) (id : String) (event : Observation) (source : String) : Guard :=
  let check : PartnershipResolutionDefects.Resolution := ⟨c.company,id,event,.no⟩
  .all [.check "Geldvorgang und Beteiligte sind bestimmt" (!id.isEmpty && !c.member.holder.isEmpty),
    event.seen c.asOf "Der maßgebliche Geldvorgang ist bis zum Prüfzeitpunkt eingetreten" [source],
    .fact "Die gesetzliche Verzinsungspflicht gilt für diesen Sachverhalt" c.statutoryRuleApplies [source],
    match event.when? with
    | none => .fact "Der maßgebliche Zeitpunkt ist ungeklärt" .unknown [source]
    | some time =>
      let atEvent := { c.company with business := { c.company.business with atTime := time } }
      .all [atEvent.isGeneralPartnership,c.member.atTime check time source]]

inductive ReimburseKind where
  | expenditure | loss | unresolved
  deriving Repr

structure Reimbursement where
  id : String
  kind : ReimburseKind
  incurred : Observation
  principalCents : Nat
  withinCompanyBusiness : Evidence
  eligibleUnder716 : Evidence
  deriving Repr

def Reimbursement.commercialRateApplies (r : Reimbursement) (c : Context) : Guard := .all [
  c.scope r.id r.incurred reimbursementSource,
  .check "Es gibt einen positiven Geldbetrag" (r.principalCents > 0),
  .fact "Die Aufwendung oder der Verlust fällt unter die Geschäftsbesorgung für die Gesellschaft"
    r.withinCompanyBusiness [reimbursementSource],
  match r.kind with
  | .expenditure | .loss => .fact "Der Gesellschaft obliegt die Verzinsung einer ersatzfähigen Aufwendung oder eines ersatzfähigen Verlusts nach § 716 Abs. 4 Satz 2 BGB"
      r.eligibleUnder716 [reimbursementSource]
  | .unresolved => .fact "Aufwendung oder Verlust ist ungeklärt" .unknown [reimbursementSource]]

def Reimbursement.interestStart (r : Reimbursement) (c : Context) : Option BGB.Deadlines.Date :=
  if (r.commercialRateApplies c).established then r.incurred.when?.map Moment.day else none

inductive WithholdingCause where
  | contribution (agreed : Evidence) (due : Observation) (paid : Observation)
  | companyReceipt (earmarkedForCompany : Evidence) (due : Observation) (delivered : Observation)
  | withdrawal (authorized : Evidence) (forOwnAccount : Evidence) (removed : Observation)
  deriving Repr

def WithholdingCause.source : WithholdingCause → String
  | .contribution .. => contributionSource
  | .companyReceipt .. => cashDeliverySource
  | .withdrawal .. => withdrawalSource

def WithholdingCause.event : WithholdingCause → Observation
  | .contribution _ due _ | .companyReceipt _ due _ => due
  | .withdrawal _ _ removed => removed

def afterDue (due paid : Observation) (source : String) : Guard :=
  match due.when?, paid with
  | some day, .occurred date =>
    .check "Die Leistung erfolgte nach dem maßgeblichen Fälligkeitszeitpunkt"
      (day.noLaterThan date && !date.noLaterThan day)
  | some _, .absent => .top
  | _, _ => .fact "Ob die Leistung bis zur Fälligkeit erbracht wurde, ist ungeklärt" .unknown [source]

def WithholdingCause.qualifies : WithholdingCause → Guard
  | .contribution agreed due paid => .all [
    .fact "Der nicht rechtzeitig erbrachte Geldbeitrag ist vereinbart" agreed [contributionSource],
    afterDue due paid contributionSource]
  | .companyReceipt earmarked due delivered => .all [
    .fact "Das eingenommene Geld steht der Gesellschaft zu und ist an ihre Kasse abzuliefern"
      earmarked [cashDeliverySource],
    afterDue due delivered cashDeliverySource]
  | .withdrawal authorized own _ => .all [
    .deny (.fact "Die Entnahme aus der Gesellschaftskasse ist erlaubt" authorized [withdrawalSource]),
    .fact "Der Gesellschafter entnimmt Geld für sich selbst" own [withdrawalSource]]

structure Withholding where
  id : String
  principalCents : Nat
  actualLiquidFunds : Evidence
  cause : WithholdingCause
  furtherLossIsProven : Evidence
  requirementsOfFurtherDamages : Evidence
  deriving Repr

def Withholding.owesInterest (w : Withholding) (c : Context) : Guard := .all [
  c.scope w.id w.cause.event w.cause.source,
  .check "Ein positiver Betrag wird der Gesellschaft vorenthalten" (w.principalCents > 0),
  .fact "Der untersuchte Betrag betrifft liquide Geldmittel der Gesellschaft" w.actualLiquidFunds [w.cause.source],
  w.cause.qualifies]

def Withholding.interestStart (w : Withholding) (c : Context) : Option BGB.Deadlines.Date :=
  if (w.owesInterest c).established then w.cause.event.when?.map Moment.day else none

def Withholding.furtherDamages (w : Withholding) (c : Context) : Guard := .all [
  w.owesInterest c,
  .fact "Es besteht ein durch das Vorenthalten verursachter, durch die Zinsen noch nicht ausgeglichener Schaden"
    w.furtherLossIsProven [furtherLossSource],
  .fact "Die weiteren Voraussetzungen des geltend gemachten Schadensersatzanspruchs sind erfüllt"
    w.requirementsOfFurtherDamages [furtherLossSource]]

end GermanLegalLean.HGB.PartnershipInterest
