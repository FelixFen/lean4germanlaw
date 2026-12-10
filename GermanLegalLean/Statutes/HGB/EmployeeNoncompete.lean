import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.HGB.EmployeeNoncompete

abbrev writingSource := "hgb.74.1.1.signed-post-employment-restraint"
abbrev deliverySource := "hgb.74.1.1.deliver-employer-signed-terms"
abbrev promiseSource := "hgb.74.2.1.promise-compensation-throughout"
abbrev minimumSource := "hgb.74.2.1.half-of-last-contractual-benefits-each-year"

structure Period where
  lastComparableBenefits : Nat
  compensation : Nat
  deriving Repr

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  restrictsCommercialActivityAfterEnd : Evidence
  form : BGB.Form.Facts
  instrumentDeliveredTo : String
  delivered : Evidence
  employersSignature : Evidence
  containsAgreedTerms : Evidence
  compensationPromised : Evidence
  coversWholeDuration : Evidence
  periods : List Period
  periodsComplete : Evidence
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.relationship.employee,r.relationship.operation.atTime,r.relationship.operation.pinnedVersionApplies⟩

def Review.scope (r : Review) : Guard := .all [
  r.relationship.qualifies,
  .fact "Vereinbarung beschränkt die gewerbliche Tätigkeit nach Ende des Dienstverhältnisses"
    r.restrictsCommercialActivityAfterEnd [writingSource]]


/-- Die aus § 126 BGB übernommene Formprüfung wird in der Quellenakte der
    Schriftformaussage des § 74 Abs. 1 HGB zugeordnet. -/
private def writingEvidence : Guard → Guard
  | .atom p => .atom { p with sources := if p.sources.isEmpty then [] else [writingSource] }
  | .constant b => .constant b
  | .neg g => .neg (writingEvidence g)
  | .conj l r => .conj (writingEvidence l) (writingEvidence r)
  | .disj l r => .disj (writingEvidence l) (writingEvidence r)

def Review.inWriting (r : Review) : Guard := .all [
  r.scope,
  .check "Schriftform einer Vereinbarung beider Parteien" r.form.declarations.isContract,
  writingEvidence (BGB.Form.writtenForm r.form)]

def Review.instrumentDelivered (r : Review) : Guard := .all [
  r.scope,
  .check "Die Übergabe betrifft den gebundenen Handlungsgehilfen" (r.instrumentDeliveredTo == r.relationship.employee),
  .fact "Urkunde ausgehändigt" r.delivered [deliverySource],
  .fact "Urkunde trägt die Unterschrift des Prinzipals" r.employersSignature [deliverySource],
  .fact "Urkunde enthält die vereinbarten Wettbewerbsbestimmungen" r.containsAgreedTerms [deliverySource]]

def Review.promiseThroughout (r : Review) : Guard := .all [
  r.scope,
  .fact "Eine Karenzentschädigung ist zugesagt" r.compensationPromised [promiseSource],
  .fact "Die Zusage gilt für die gesamte Verbotsdauer" r.coversWholeDuration [promiseSource]]

def Review.satisfiesMinimum (r : Review) : Guard := .all [
  r.promiseThroughout,
  .fact "Die Vergleichszeiträume decken jedes Verbotsjahr und einen etwaigen kürzeren Schlusszeitraum ab"
    r.periodsComplete [minimumSource],
  .check "Jeder erfasste Zeitraum erreicht die Hälfte seiner zeitanteiligen letzten Vertragsbezüge"
    (!r.periods.isEmpty && r.periods.all (fun p => decide (2 * p.compensation ≥ p.lastComparableBenefits)))]

def Review.voidForMissingPromise (r : Review) : Guard := .all [
  r.scope, .deny (.fact "Eine Entschädigung ist überhaupt zugesagt" r.compensationPromised [promiseSource])]

def Review.employerCanInvokeUnder74 (r : Review) : Guard :=
  .all [r.inWriting, r.instrumentDelivered, r.satisfiesMinimum]

def Review.employeeMayElectPerformance (r : Review) : Guard := .all [
  r.inWriting,
  .fact "Eine Entschädigung ist dem Grunde nach zugesagt" r.compensationPromised [promiseSource],
  .deny (r.employerCanInvokeUnder74)]

end GermanLegalLean.HGB.EmployeeNoncompete
