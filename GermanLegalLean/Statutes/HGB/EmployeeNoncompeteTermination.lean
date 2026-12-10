import GermanLegalLean.Statutes.HGB.EmployeeCompensationBasis
import GermanLegalLean.Statutes.BGB.ExtraordinaryServiceTermination

namespace GermanLegalLean.HGB.EmployeeNoncompeteTermination

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.ExtraordinaryServiceTermination (ForCause)

abbrev employeeSource := "hgb.75.1.1.employee-termination-after-employer-breach"
abbrev electionSource := "hgb.75.1.1.written-election-within-one-month"
abbrev dismissalSource := "hgb.75.2.1.employee-election-after-dismissal"
abbrev causeSource := "hgb.75.2.1.significant-personal-cause"
abbrev fullSource := "hgb.75.2.1.full-benefits-offered-on-dismissal"
abbrev basisSource := "hgb.75.2.2.full-benefits-under-section-74b"
abbrev employerSource := "hgb.75.3.1.employer-election-after-employee-breach"

private def referred (source : String) : Guard → Guard
  | .atom p => .atom { p with sources := if p.sources.isEmpty then [] else [source] }
  | .constant b => .constant b
  | .neg g => .neg (referred source g)
  | .conj l r => .conj (referred source l) (referred source r)
  | .disj l r => .disj (referred source l) (referred source r)

structure Election where
  sender : String
  recipient : String
  declaration : BGB.Form.Facts
  disclaimsCovenant : Evidence
  received : Observation
  place : String
  holidays : BGB.Deadlines.Holidays
  deriving Repr

structure FullOffer where
  received : Observation
  synchronousWithNotice : Evidence
  bindingPromise : Evidence
  wholeDuration : Evidence
  allPeriodsShown : Evidence
  periods : List EmployeeNoncompete.Period
  deriving Repr

structure Review where
  basis : EmployeeCompensationBasis.Review
  notice : ForCause
  employmentEndsByThisNotice : Evidence
  extraordinary : Evidence
  breachCausedTermination : Evidence
  breachingPerson : String
  significantPersonalReasonForDismissal : Evidence
  election : Election
  offer : FullOffer
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  ⟨r.basis.covenant.relationship.employee,r.notice.review.relationship.agreement.asOf,
    r.basis.covenant.relationship.operation.pinnedVersionApplies⟩

def Review.employee (r : Review) := r.basis.covenant.relationship.employee
def Review.employer (r : Review) := r.basis.covenant.relationship.operation.business.operator

def Review.noticeBy (r : Review) (sender recipient source : String) : Guard :=
  let n := r.notice.review
  .all [r.basis.covenant.scope, referred source (n.inScope source),
    .check "Zugang der Kündigung seit Inkrafttreten der Neufassung am 1. Januar 2025"
      ((compare (date("2025-01-01") : BGB.Deadlines.Date) n.received.day).isLE),
    .check "Die Kündigung betrifft das Dienstverhältnis zwischen diesem Prinzipal und diesem Gehilfen"
      (n.key.ref.provider == r.employee && n.key.ref.recipient == r.employer),
    .check "Der Kündigende und der Kündigungsempfänger sind zugeordnet"
      (n.notice.sender == sender && n.notice.recipient == recipient),
    .fact "Diese Kündigung löst das Dienstverhältnis auf" r.employmentEndsByThisNotice [source]]

def Review.afterBreach (r : Review) (sender recipient source : String) : Guard := .all [
  r.noticeBy sender recipient source,
  .fact "Die Kündigung erfolgt außerordentlich nach § 626 BGB" r.extraordinary [source],
  referred source r.notice.effect,
  .check "Die Vertragsverletzung stammt vom gekündigten Vertragsteil" (r.breachingPerson == recipient),
  .fact "Die außerordentliche Kündigung beruht auf diesem Vertragsverstoß" r.breachCausedTermination [source]]

def Review.elected (r : Review) (sender recipient : String) : Guard :=
  let e := r.election
  let notice := r.notice.review.received
  .all [r.basis.covenant.scope,
    .check "Die Lossagung stammt vom Berechtigten und richtet sich an die Gegenpartei"
      (e.sender == sender && e.recipient == recipient),
    .fact "Die Erklärung löst die beiderseitige Wettbewerbsabrede" e.disclaimsCovenant [electionSource],
    .check "Einseitige Erklärung des kündigenden oder nach Absatz 2 berechtigten Vertragsteils"
      (!e.declaration.declarations.isContract),
    referred electionSource (BGB.Form.writtenForm e.declaration),
    e.received.seen r.assessment.asOf "Die Lossagung ist der Gegenpartei zugegangen" [electionSource],
    match e.received with
    | .absent => .bottom
    | _ => match e.received.when? with
      | none => .fact "Der Zugang der Erklärung steht zeitlich nicht fest" .unknown [electionSource]
      | some receipt => .all [
      .check "Die Erklärung liegt frühestens bei Zugang der Kündigung vor" (notice.noLaterThan receipt),
      match BGB.Deadlines.periodEnd notice.day .event (.months 1) with
      | .error _ => .fact "Das Ende der Monatsfrist ist offen" .unknown [electionSource]
      | .ok regular =>
        if compare receipt.day regular.lastDay != .gt then .top else
          match (BGB.Deadlines.evaluate .statute (.period notice.day .event (.months 1)
              (.declaration (if e.place.isEmpty then none else some e.place))) e.holidays).lastDay? with
          | some last => .check "Der Zugang liegt noch vor Ablauf der nach § 193 BGB bestimmten Frist"
              (compare receipt.day last != .gt)
          | none => .fact "Der örtliche Werktagskalender für den Erklärungszugang ist offen" .unknown [electionSource]]]

def Review.employeeTerminates (r : Review) : Guard := r.afterBreach r.employee r.employer employeeSource

def Review.employeeRelease (r : Review) : Guard := .all [r.employeeTerminates,r.elected r.employee r.employer]

def Review.personalException (r : Review) : Guard := .all [r.noticeBy r.employer r.employee dismissalSource,
  .fact "Für diese Kündigung liegt ein erheblicher Anlass in der Person des Gehilfen vor"
    r.significantPersonalReasonForDismissal [causeSource]]

def Review.fullOffer (r : Review) : Guard := .all [
  r.noticeBy r.employer r.employee dismissalSource,
  r.offer.received.seen r.assessment.asOf "Das verbindliche Angebot ist dem Gehilfen zugegangen" [fullSource],
  match r.offer.received.when? with
  | some t => .check "Die Zusage ging spätestens mit der Kündigung zu" (t.noLaterThan r.notice.review.received)
  | none => .fact "Der Zeitpunkt der Zusage ist nicht belegt" .unknown [fullSource],
  .fact "Die Zusage ist sachlich und zeitlich derselben Kündigung zugeordnet"
    r.offer.synchronousWithNotice [fullSource],
  .fact "Der Prinzipal hat die volle Leistungsbereitschaft verbindlich erklärt" r.offer.bindingPromise [fullSource],
  .fact "Die Leistungszusage gilt für die gesamte Verbotsdauer" r.offer.wholeDuration [fullSource],
  .fact "Die Vergleichswerte decken alle Zeiträume und die vollen letzten Vertragsleistungen ab"
    r.offer.allPeriodsShown [fullSource],
  .check "Die Zusage erreicht in jedem Bezugszeitraum die vollen letzten Vertragsleistungen"
    (!r.offer.periods.isEmpty && r.offer.periods.all (fun p => decide (p.lastComparableBenefits ≤ p.compensation)))]

def Review.releaseAfterDismissal (r : Review) : Guard := .all [
  r.noticeBy r.employer r.employee dismissalSource,.deny r.personalException,.deny r.fullOffer,
  r.elected r.employee r.employer]

def Review.section74bApplies (r : Review) : Guard := r.fullOffer

def Review.paymentCalculatedUnder74b (r : Review) : Guard := .all [
  r.section74bApplies,r.basis.monthEndReached,r.basis.basisWithoutExpenses]

def Review.employerRelease (r : Review) : Guard := .all [
  r.afterBreach r.employer r.employee employerSource,r.elected r.employer r.employee]

end GermanLegalLean.HGB.EmployeeNoncompeteTermination
