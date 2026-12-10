import GermanLegalLean.Statutes.HGB.CommercialFirm
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication

namespace GermanLegalLean.HGB.InsolvencyRegister

open BGB.AvoidanceGrounds (Moment Observation)

abbrev openingSource := "hgb.32.1.1.register-opening-ex-officio"
abbrev reversalSource := "hgb.32.1.2.1.register-reversal-of-opening"
abbrev safeguardSource := "hgb.32.1.2.2.register-qualified-preliminary-measure"
abbrev selfAdministrationSource := "hgb.32.1.2.3.register-self-administration-orders"
abbrev conclusionSource := "hgb.32.1.2.4.register-discontinuance-and-closure"
abbrev supervisionSource := "hgb.32.1.2.5.register-plan-supervision"
abbrev publicitySource := "hgb.32.2.1.exclude-section-fifteen"

inductive DisposalRestriction where
  | generalProhibition | administratorConsent | none | unresolved
  deriving Repr

def DisposalRestriction.qualifies : DisposalRestriction → Guard
  | .generalProhibition | .administratorConsent => .top
  | .none => .bottom
  | .unresolved => .fact "Allgemeines Verfügungsverbot oder Zustimmungsvorbehalt ist ungeklärt"
    .unknown [safeguardSource]

inductive Event where
  | opened | openingReversed
  | provisionalAdministrator (restriction : DisposalRestriction)
  | safeguardLifted (previousRestriction : DisposalRestriction)
  | selfAdministrationOrdered | selfAdministrationLifted | specificTransactionsRequireConsent
  | proceedingsDiscontinued | proceedingsClosed
  | planSupervisionOrdered | planSupervisionLifted
  | applicationOnly | rejectedForLackOfAssets | unrelated | unresolved
  deriving Repr

def Event.source : Event → String
  | .opened => openingSource
  | .openingReversed => reversalSource
  | .provisionalAdministrator _ | .safeguardLifted _ => safeguardSource
  | .selfAdministrationOrdered | .selfAdministrationLifted | .specificTransactionsRequireConsent => selfAdministrationSource
  | .proceedingsDiscontinued | .proceedingsClosed => conclusionSource
  | .planSupervisionOrdered | .planSupervisionLifted => supervisionSource
  | _ => openingSource

def Event.covered : Event → Guard
  | .opened | .openingReversed | .selfAdministrationOrdered | .selfAdministrationLifted
  | .specificTransactionsRequireConsent | .proceedingsDiscontinued | .proceedingsClosed
  | .planSupervisionOrdered | .planSupervisionLifted => .top
  | .provisionalAdministrator restriction | .safeguardLifted restriction => restriction.qualifies
  | .applicationOnly | .rejectedForLackOfAssets | .unrelated => .bottom
  | .unresolved => .fact "Art der insolvenzrechtlichen Registertatsache ist ungeklärt" .unknown [openingSource]

structure Decision where
  proceeding : String
  debtor : String
  event : Event
  effective : Observation
  legallyEffective : Evidence
  deriving Repr

def Decision.recordableAt (d : Decision) (atTime : Moment) : Guard := .all [
  d.event.covered,
  d.effective.seen atTime "Die insolvenzgerichtliche Entscheidung ist wirksam geworden" [d.event.source],
  .fact "Die insolvenzgerichtliche Entscheidung für diese Registertatsache ist rechtswirksam"
    d.legallyEffective [d.event.source]]

structure DebtorReview where
  firm : CommercialFirm.Assessment
  proceeding : String
  decision : Decision
  deriving Repr

def DebtorReview.scope (r : DebtorReview) (source : String) : Guard := .all [
  r.firm.operation.identityScope source,
  r.firm.merchantBasis.establishes r.firm.operation source,
  .check "Die aktuelle Registerregel nach dem DiRUG gilt am Prüfzeitpunkt"
    (CommercialRegisterPublication.dirugStart.noLaterThan r.firm.operation.atTime),
  .check "Die Registertatsache betrifft das Verfahren über das Vermögen desselben Kaufmanns"
    (!r.proceeding.isEmpty && r.decision.proceeding == r.proceeding &&
      r.decision.debtor == r.firm.operation.business.operator)]

def DebtorReview.recordExOfficio (r : DebtorReview) : Guard := .all [
  r.scope r.decision.event.source,
  r.decision.recordableAt r.firm.operation.atTime]

def DebtorReview.excludesPublicity (r : DebtorReview) : Guard :=
  .all [r.scope publicitySource, r.decision.event.covered]

end GermanLegalLean.HGB.InsolvencyRegister
