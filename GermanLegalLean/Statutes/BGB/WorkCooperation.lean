import GermanLegalLean.Statutes.BGB.WorkContracts
import GermanLegalLean.Statutes.BGB.CreditorDefault

namespace GermanLegalLean.BGB.WorkCooperation

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open CreditorDefault (Facts)
open WorkContracts (Review WorkRef)

abbrev compensationSource := "bgb.642.1.1.compensation-for-default-caused-by-missing-cooperation"
abbrev assessmentSource := "bgb.642.2.1.assessment-by-duration-fee-savings-and-other-earnings"

structure ReviewOfOmission where
  ref : WorkRef
  performanceItem : String
  requiredAction : String
  default : Facts
  omissionWasCauseWhereDefaultBasedOnOffer : Evidence := .unknown
  deriving Repr

def ReviewOfOmission.bound (o : ReviewOfOmission) (r : Review) (source : String) : Guard :=
  let expected : CreditorDefault.Performance := ⟨o.ref.id,o.performanceItem,o.ref.work,o.ref.contractor,o.ref.customer⟩
  .all [r.inCase o.ref source,
    .check "Annahmeverzug betrifft diese Werkleistung und denselben Besteller" (o.default.key == expected),
    .check "Die notwendige Mitwirkungshandlung gehört zur genau bezeichneten Werkleistung"
      (!o.requiredAction.isEmpty && o.requiredAction == o.default.cooperation.action),
    match r.asOf.tick?,r.concluded.when?.bind Moment.tick? with
    | some review,some start => .check "Eintritt und geprüfte Akte zum Verzug gehören in die Zeit dieses Werkvertrags"
        (start ≤ o.default.time && o.default.asOf ≤ review)
    | _,_ => .fact "Eintritt und Prüfzeit des Annahmeverzugs sind diesem Werkvertrag zugeordnet" .unknown [source]]

def ReviewOfOmission.causedDefault (o : ReviewOfOmission) (r : Review) : Guard :=
  let f := o.default
  let source := compensationSource
  let performed := f.cooperation.performed.guard "Erforderliche Handlung liegt zum Eintritt vor" [source] fun event =>
    event.bound f.key f.time "Die konkret erforderliche Mitwirkung wurde rechtzeitig erbracht" source
  .all [o.bound r source,f.entryGuard,f.cooperation.needed source,.deny performed,
    .any [f.cooperationMissed false,f.cooperationMissed true,
      .all [f.nonacceptanceDefault,.fact "Gerade die fehlende Mitwirkung verursachte den festgestellten Annahmeverzug"
        o.omissionWasCauseWhereDefaultBasedOnOffer [source]]]]

structure DurationEvidence where
  ref : WorkRef
  requiredAction : String
  began : Moment
  firstExcluded : Moment
  completeForThisInterval : Evidence := .unknown
  deriving Repr

def DurationEvidence.seconds? (x : DurationEvidence) : Option Nat := do
  let start ← x.began.tick?
  let stop ← x.firstExcluded.tick?
  if start < stop then some (stop-start) else none

def DurationEvidence.qualifies (x : DurationEvidence) (o : ReviewOfOmission) (r : Review) : Guard :=
  let source := assessmentSource
  .all [r.inCase x.ref source,
    .check "Die Zeitspanne gehört zum Annahmeverzug durch dieselbe fehlende Handlung"
      (x.ref == o.ref && x.requiredAction == o.requiredAction && x.began.tick? == some o.default.time),
    .check "Der endliche entschädigungsrelevante Zeitraum ist bereits vollständig vergangen"
      (x.firstExcluded.noLaterThan r.asOf),
    .fact "Annahmeverzug bestand für die anrechenbare Zeit zusammenhängend fort"
      x.completeForThisInterval [source],
    match x.firstExcluded.tick?,x.seconds? with
    | some ending,some _ => o.default.activeGuard (ending-1)
    | _,_ => .check "Der Zeitraum des Verzugs ist in seiner Reihenfolge bestimmt und positiv" false]

structure AmountReview where
  interval : DurationEvidence
  agreedFeeCents : Datum Nat := .unknown
  valueForPeriodCents : Datum Nat := .unknown
  savedExpensesCents : Datum Nat := .unknown
  alternateEarnableCents : Datum Nat := .unknown
  allocatedByDurationAndFee : Evidence := .unknown
  offsetsAttributedWithoutOverlap : Evidence := .unknown
  deriving Repr

def AmountReview.basis (x : AmountReview) (o : ReviewOfOmission) (r : Review) : Guard := .all [
  o.causedDefault r,x.interval.qualifies o r,
  .fact "Der Vergütungsanteil ist in diesem Fall aus Dauer und vereinbarter Vergütung bestimmt"
    x.allocatedByDurationAndFee [assessmentSource],
  .fact "Die angegebenen Ersparnisse und möglichen anderweitigen Erwerbe sind kausal und ohne Doppelzählung erfasst"
    x.offsetsAttributedWithoutOverlap [assessmentSource]]

def AmountReview.netCents (x : AmountReview) (o : ReviewOfOmission) (r : Review) : Option Nat := do
  if !(x.basis o r).established then none else do
    let _ ← x.agreedFeeCents.value?
    let value ← x.valueForPeriodCents.value?
    let saved ← x.savedExpensesCents.value?
    let alternate ← x.alternateEarnableCents.value?
    return value - (saved + alternate)

end GermanLegalLean.BGB.WorkCooperation
