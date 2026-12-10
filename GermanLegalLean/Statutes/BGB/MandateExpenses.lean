import GermanLegalLean.Statutes.BGB.MandatePerformance
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.ReimbursementAndRemoval

namespace GermanLegalLean.BGB.MandateExpenses

open MandatePerformance
open Obligations (Datum)
open ReimbursementAndRemoval (ExpenseKey OutstandingDebt ReleaseCase)

abbrev interestSource := "bgb.668.1.interest-from-use-for-oneself"
abbrev advanceSource := "bgb.669.1.advance-for-necessary-expenses-on-request"
abbrev reimbursementSource := "bgb.670.1.reimburse-reasonably-necessary-outlays"

structure MoneyUse where
  funds : AssetReceipt
  use : Point
  portion : String
  usedBy : String
  qualifiesAsMoney : Evidence := .unknown
  useOfThisMoneyForOwnPurpose : Evidence := .unknown
  legalDutyToReturnAtUse : Evidence := .unknown
  legalDutyToUseForPrincipalAtUse : Evidence := .unknown
  /-- The legal reason and date can be established while the actual amount remains open. -/
  cents : Datum Nat := .unknown
  deriving Repr

def MoneyUse.actualPositiveUse (u : MoneyUse) : Guard :=
  match u.cents with
  | .found 0 =>
    if u.useOfThisMoneyForOwnPurpose == .yes || u.useOfThisMoneyForOwnPurpose == .disputed then
      fact interestSource "Ein Eigenverbrauch ist angegeben, aber für genau diese Verwendung sind null Cent festgestellt" .disputed
    else .check "Für die konkrete Eigenverwendung ist ein positiver Geldbetrag belegt" false
  | _ => fact interestSource "Der Beauftragte hat genau diesen Geldbetrag für sich verwendet" u.useOfThisMoneyForOwnPurpose

def MoneyUse.interestOwed (u : MoneyUse) (m : Mandate) : Guard := .all [
  u.funds.point.bound m.ref m.asOf interestSource "Der Empfang des bezeichneten Geldes ist festgestellt",
  u.use.bound m.ref m.asOf interestSource "Verwendung des bezeichneten Geldes ist erfolgt",
  distinctEvents u.funds.point.event u.use.event interestSource,
  m.scopedAt u.use.event.atTime interestSource,
  .check "Diese Verwendung folgt auf den Empfang des Geldes"
    (u.funds.point.event.atTime ≤ u.use.event.atTime),
  .check "Beauftragter und verwendete Geldposition sind bestimmt"
    (u.funds.obtainedBy == m.ref.agent && u.usedBy == m.ref.agent && !u.funds.asset.isEmpty && !u.portion.isEmpty),
  fact interestSource "Die Position ist Geld" u.qualifiesAsMoney,
  u.actualPositiveUse,
  .any [fact interestSource "Für diesen Betrag bestand bei der Verwendung eine Herausgabepflicht an den Auftraggeber"
      u.legalDutyToReturnAtUse,
    fact interestSource "Für diesen Betrag bestand bei der Verwendung eine Pflicht zur Verwendung für den Auftraggeber"
      u.legalDutyToUseForPrincipalAtUse]]

def MoneyUse.initInterestAt (u : MoneyUse) (m : Mandate) : Option Tick :=
  if (u.interestOwed m).established then some u.use.event.atTime else none

def MoneyUse.interestBase (u : MoneyUse) (m : Mandate) : Guard := .all [
  u.interestOwed m,
  u.cents.checked "Höhe des tatsächlich für sich verwendeten Betrags in Cent" [interestSource] fun cents =>
    .check s!"Bezeichnete verzinsliche Teilposition beträgt {cents} Cent" (0 < cents)]

def MoneyUse.statutoryDefaultRate (u : MoneyUse) (m : Mandate) (differentRate : Evidence) : Guard :=
  let interestDebt : Obligations.StatutoryInterest := {
    obligation := ⟨u.portion,⟨m.ref.principal,m.ref.agent⟩,.yes⟩,
    bearsInterestUnderLawOrTransaction := .yes, differentRateIsDetermined := differentRate }
  .all [u.interestOwed m,(Obligations.defaultInterestRule interestDebt).guard]

theorem interest_start_is_the_established_use (u : MoneyUse) (m : Mandate) (atTime : Tick) :
    u.initInterestAt m = some atTime ↔ (u.interestOwed m).Holds true ∧ atTime = u.use.event.atTime := by
  unfold MoneyUse.initInterestAt
  rw [← Guard.established_iff]
  cases (u.interestOwed m).established <;> simp [eq_comm]

structure Advance where
  ref : Ref
  expense : String
  request : Message
  requiredForThisMandate : Evidence := .unknown
  expenseStillFutureForMandate : Evidence := .unknown
  deriving Repr

def Advance.requestGrounds (a : Advance) (m : Mandate) : Guard := .all [
  .check "Auftrag und konkrete Aufwendung sind bestimmt" (a.ref == m.ref && !a.expense.isEmpty),
  a.request.bound m.ref m.asOf m.ref.agent m.ref.principal a.expense advanceSource
    "Der Beauftragte hat Vorschuss für diese Aufwendung verlangt",
  m.scopedAt a.request.point.event.atTime advanceSource,
  fact advanceSource "Die Aufwendung ist zur Ausführung dieses Auftrags erforderlich" a.requiredForThisMandate]

inductive ExpenseKind where
  | paidOrExpendedAsset
  | incurredLiability (debt : OutstandingDebt)
  | unknown | disputed
  deriving Repr

structure Outlay where
  ref : Ref
  expense : String
  occurrence : Point
  expendedBy : String
  kind : ExpenseKind
  spentForExecutingThisMandate : Evidence := .unknown
  couldReasonablyConsiderNecessary : Evidence := .unknown
  coversWholeExpensePosition : Evidence := .unknown
  deriving Repr

def Outlay.fullExpenseBefore (o : Outlay) (a : Advance) (m : Mandate) : Guard :=
  let requestedAt := a.request.point.event.atTime
  .all [ .check "Festgestellter Aufwand betrifft genau die einmalig oder insgesamt beantragte Position desselben Auftrags"
      (o.ref == a.ref && o.expense == a.expense && o.expendedBy == m.ref.agent),
    o.occurrence.bound m.ref m.asOf advanceSource "Tatsächliche Aufwendung für die bezeichnete Position ist belegt",
    m.scopedAt o.occurrence.event.atTime advanceSource,
    distinctEvents o.occurrence.event a.request.point.event advanceSource,
    if o.occurrence.event.atTime == requestedAt then
      gap advanceSource "Reihenfolge der Aufwendung und des Verlangens bei derselben Zeitmarke ist offen"
    else .check "Diese Aufwendung erfolgte vor dem Vorschussverlangen" (o.occurrence.event.atTime < requestedAt),
    fact advanceSource "Die tatsächliche Aufwendung erfolgte zum Zweck dieser Auftragsausführung" o.spentForExecutingThisMandate,
    fact advanceSource "Die Ausgabe wurde für diese Position vollständig bezahlt oder wirksam eingegangen" o.coversWholeExpensePosition]

def Advance.owed (a : Advance) (m : Mandate) (knownOutlay : Option Outlay := none) : Guard :=
  let alreadySpent := knownOutlay.elim .bottom (fun o => o.fullExpenseBefore a m)
  .all [a.requestGrounds m,
    if alreadySpent.established && a.expenseStillFutureForMandate == .yes then
      fact advanceSource "Für dieselbe vollständige Ausgabe stehen einander eine frühere Aufwendung und die behauptete Zukunft des Aufwands zum Zeitpunkt des Verlangens gegenüber" .disputed
    else .all [fact advanceSource "Die Ausgabe stand bei diesem Verlangen für die Ausführung noch bevor"
        a.expenseStillFutureForMandate,.deny alreadySpent]]

def Outlay.basis (o : Outlay) (m : Mandate) : Guard := .all [
  .check "Die tatsächliche Aufwendung des Beauftragten ist demselben Auftrag zugeordnet"
    (o.ref == m.ref && !o.expense.isEmpty && o.expendedBy == m.ref.agent),
  o.occurrence.bound m.ref m.asOf reimbursementSource "Die bezeichnete Aufwendung ist tatsächlich erfolgt",
  m.scopedAt o.occurrence.event.atTime reimbursementSource,
  fact reimbursementSource "Die bezeichnete Aufwendung erfolgte zum Zweck der Ausführung dieses Auftrags"
    o.spentForExecutingThisMandate,
  fact reimbursementSource "Der Beauftragte durfte diese Aufwendung nach den damaligen Umständen für erforderlich halten"
    o.couldReasonablyConsiderNecessary]

def Outlay.reimbursedAsExpense (o : Outlay) (m : Mandate) : Guard := .all [
  o.basis m,
  fact reimbursementSource "Ein Vermögensaufwand ist tatsächlich erbracht" (match o.kind with
    | .paidOrExpendedAsset => .yes
    | .incurredLiability _ => .no
    | .unknown => .unknown
    | .disputed => .disputed)]

def Outlay.releaseBasis (o : Outlay) (m : Mandate) (debt : OutstandingDebt) : Guard := .all [
  o.basis m,
  .check "Verbindlichkeit und bezeichnete Aufwendung beruhen auf demselben Vorgang"
    (debt.assumption.name == o.occurrence.event.name && debt.assumption.atTime == o.occurrence.event.atTime)]

def Outlay.releaseRule (o : Outlay) (m : Mandate) (debt : OutstandingDebt) : ReleaseCase :=
  let key : ExpenseKey := ⟨o.expense,m.ref.agent,m.ref.principal,m.ref.business⟩
  ⟨key,m.asOf,m.offer.pinnedLawApplies,.yes,debt,{}⟩

def Outlay.onLiability (o : Outlay) (m : Mandate) (f : ReleaseCase → Guard) : Guard :=
  match o.kind with
  | .incurredLiability debt => .all [o.releaseBasis m debt,f (o.releaseRule m debt)]
  | .paidOrExpendedAsset => .bottom
  | .unknown => gap reimbursementSource "Eingehen einer konkreten Drittverbindlichkeit ist ungeklärt"
  | .disputed => fact reimbursementSource "Eingehen einer Drittverbindlichkeit ist streitig" .disputed

def Outlay.claimsRelease (o : Outlay) (m : Mandate) : Guard :=
  o.onLiability m ReleaseCase.release

def Outlay.principalMayGiveSecurity (o : Outlay) (m : Mandate) : Guard :=
  o.onLiability m ReleaseCase.mayGiveSecurity

end GermanLegalLean.BGB.MandateExpenses
