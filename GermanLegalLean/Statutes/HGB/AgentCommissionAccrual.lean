import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.AgentCommissionAccrual

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date)
open Std.Time

abbrev principalSource := "hgb.87a.1.1.principal-performance"
abbrev advanceSource := "hgb.87a.1.2.advance-under-alternate-arrangement"
abbrev advanceDueSource := "hgb.87a.1.2.latest-advance-date"
abbrev customerSource := "hgb.87a.1.3.mandatory-customer-performance-trigger"
abbrev lossSource := "hgb.87a.2.1.established-third-party-nonperformance"
abbrev repaymentSource := "hgb.87a.2.1.return-payments-received"
abbrev failedSource := "hgb.87a.3.1.nonexecution-or-deviation-by-principal"
abbrev excusedSource := "hgb.87a.3.2.unattributable-nonexecution"
abbrev dueSource := "hgb.87a.4.1.settlement-month-end"
abbrev mandatorySource := "hgb.87a.5.1.ineffectiveness-of-adverse-terms"

/-- Letzter Kalendertag des Monats nach dem angegebenen Versatz. -/
def monthEnd (day : Date) (offset : Nat) : Date :=
  let first := PlainDate.ofYearMonthDayClip day.year day.month 1
  (first.addMonthsClip (Month.Offset.ofNat (offset + 1))).subDays 1

inductive Deviation where
  | none | nonexecution | differentExecution | unresolved
  deriving Repr

inductive ClauseSubject where
  | thirdPartyLoss | returnOfPayments | principalNonexecution | maturity | other | unresolved
  deriving Repr

/-- Alle Leistungs- und Ausfallbefunde beziehen sich auf dieselbe abgrenzbare Tranche. -/
structure Review where
  assessment : CompanyRegister.Assessment
  entitledUnder87 : Evidence
  tranche : String
  agreedCommissionCents : Nat
  principalExecuted : Observation
  customerExecuted : Observation
  alternateAccrual : Evidence
  agreedAccrualSatisfied : Evidence
  advanceEarlierDue : Option Date
  commissionPaidCents : Option Nat
  finalCustomerNonperformance : Observation
  customerLossIndependentOfPrincipalBreach : Evidence
  principalDeviation : Deviation
  deviationEstablishedAt : Observation
  attributableToPrincipal : Evidence
  settlementDueIn : Option Date
  clauseSubject : ClauseSubject
  adverseDeviation : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .check "Die beurteilte Geschäfts- und Provisionstranche ist bestimmt" (!r.tranche.isEmpty),
  .fact "Für diese Tranche liegt ein provisionsfähiges Geschäft nach § 87 HGB vor" r.entitledUnder87 [source]]

def Review.principalTrigger (r : Review) : Guard := .all [
  r.scope principalSource,
  r.principalExecuted.seen r.assessment.asOf "Der Unternehmer hat den geprüften Teil ausgeführt" [principalSource],
  .deny (.fact "Eine wirksame abweichende Entstehungsregel ist vereinbart" r.alternateAccrual [advanceSource])]

def Review.advanceEntitlement (r : Review) : Guard := .all [
  r.scope advanceSource,
  .fact "Der Anspruch entsteht nach einer abweichenden Vereinbarung" r.alternateAccrual [advanceSource],
  r.principalExecuted.seen r.assessment.asOf "Der Unternehmer hat die konkrete Tranche ausgeführt" [advanceSource]]

def Review.advanceDueDate (r : Review) : Option Date := do
  let performed ← r.principalExecuted.when?
  let latest := monthEnd performed.day 1
  return (r.advanceEarlierDue.map (fun d => if compare d latest == .lt then d else latest)).getD latest

def Review.advanceMatured (r : Review) : Guard := .all [
  r.advanceEntitlement,
  match r.advanceDueDate with
  | some day => .check "Der Fälligkeitstag für den angemessenen Vorschuss ist erreicht" ((compare day r.assessment.asOf.day).isLE)
  | none => .fact "Fälligkeitstag des Vorschusses nicht bestimmbar" .unknown [advanceDueSource]]

def Review.customerTrigger (r : Review) : Guard := .all [
  r.scope customerSource,
  r.customerExecuted.seen r.assessment.asOf "Der Dritte hat die konkrete Tranche ausgeführt" [customerSource]]

def Review.customerLoss (r : Review) : Guard := .all [
  r.scope lossSource,
  r.finalCustomerNonperformance.seen r.assessment.asOf
    "Für diese Tranche steht endgültige Nichtleistung des Dritten fest" [lossSource],
  .fact "Der Ausfall des Dritten beruht nicht auf einer vom Unternehmer zu vertretenden Abweichung"
    r.customerLossIndependentOfPrincipalBreach [lossSource,failedSource]]

def Review.repayment (r : Review) : Guard := .all [
  r.customerLoss,
  match r.commissionPaidCents with
  | some amount => .check "Für den weggefallenen Teil wurde tatsächlich Provision empfangen" (amount > 0)
  | none => .fact "Empfangener Provisionsbetrag dieser Tranche ist ungeklärt" .unknown [repaymentSource]]

def Review.repayableCents (r : Review) : Option Nat :=
  if r.repayment.established then r.commissionPaidCents
  else if r.repayment.established false then some 0 else none

def Review.principalFailure (r : Review) : Guard := .all [
  r.scope failedSource,
  r.deviationEstablishedAt.seen r.assessment.asOf "Die nicht vertragsgemäße Ausführung steht fest" [failedSource],
  match r.principalDeviation with
  | .nonexecution | .differentExecution => .top
  | .none => .bottom
  | .unresolved => .fact "Abweichung vom abgeschlossenen Geschäft ist ungeklärt" .unknown [failedSource]]

def Review.excusedLoss (r : Review) : Guard := .all [
  r.principalFailure,
  match r.principalDeviation with
  | .nonexecution => .top
  | .unresolved => .fact "Nichtausführung ist ungeklärt" .unknown [excusedSource]
  | _ => .bottom,
  .deny (.fact "Der Unternehmer hat die Umstände der Nichtausführung zu vertreten" r.attributableToPrincipal [excusedSource])]

def Review.earned (r : Review) : Guard := .all [
  r.scope principalSource,
  .any [r.principalTrigger,r.customerTrigger,r.principalFailure,
    .all [.fact "Abweichende Entstehungsregel" r.alternateAccrual [advanceSource],
          .fact "Die vereinbarte Entstehungsvoraussetzung liegt vor" r.agreedAccrualSatisfied [advanceSource]]],
  .deny r.customerLoss, .deny r.excusedLoss]

def Review.earnedCents (r : Review) : Option Nat :=
  if r.earned.established then some r.agreedCommissionCents
  else if r.earned.established false then some 0 else none

def Review.commissionMatured (r : Review) : Guard := .all [
  r.earned,
  match r.settlementDueIn with
  | some month => .check "Letzter Tag des gesetzlich maßgeblichen Abrechnungsmonats ist erreicht"
      ((compare (monthEnd month 0) r.assessment.asOf.day).isLE)
  | none => .fact "Nach § 87c Abs. 1 maßgeblicher Abrechnungsmonat ist ungeklärt" .unknown [dueSource]]

def Review.adverseClauseVoid (r : Review) : Guard := .all [
  r.scope mandatorySource,
  match r.clauseSubject with
  | .thirdPartyLoss | .principalNonexecution | .maturity => .top
  | .returnOfPayments | .other => .bottom
  | .unresolved => .fact "Gegenstand der abweichenden Vereinbarung" .unknown [mandatorySource],
  .fact "Die Abweichung benachteiligt den Handelsvertreter" r.adverseDeviation [mandatorySource]]

end GermanLegalLean.HGB.AgentCommissionAccrual
