import GermanLegalLean.Statutes.HGB.CompanyRegister
import GermanLegalLean.Statutes.BGB.EarnestAndContractualPenalty

namespace GermanLegalLean.HGB.EmployeeCovenantPenalty

open BGB.AvoidanceGrounds (Moment Observation)

abbrev electionSource := "hgb.75c.1.1.penalty-election-and-damages"
abbrev reductionSource := "hgb.75c.1.2.reduction"
abbrev specialSource := "hgb.75c.2.1.forfeited-penalty-alone"
abbrev exclusionSource := "hgb.75c.2.1.exclusion-of-performance-and-additional-damages"

open BGB.EarnestAndContractualPenalty.Penalty (Enforcement ReductionFacts)

/-- Die BGB-Ableitung belegt die Verweisung in § 75c. Quellenfreie
    Sachverhaltsprüfungen behalten ihre Kennzeichnung. -/
private def referredEvidence (source : String) : Guard → Guard
  | .atom p => .atom { p with sources := if p.sources.isEmpty then [] else [source] }
  | .constant b => .constant b
  | .neg g => .neg (referredEvidence source g)
  | .conj l r => .conj (referredEvidence source l) (referredEvidence source r)
  | .disj l r => .disj (referredEvidence source l) (referredEvidence source r)

structure Review where
  assessment : CompanyRegister.Assessment
  employee : String
  commercialEmployee : Evidence
  covenantDuty : String
  postEmploymentNoncompete : Evidence
  independentBindingBasis : Evidence
  reduction : ReductionFacts
  deriving Repr

def Review.enforcement (r : Review) : Enforcement := r.reduction.enforcement

def Review.scope (r : Review) : Guard :=
  let f := r.enforcement
  .all [r.assessment.scope electionSource,
    .check "Die gesicherte Pflicht und beide Parteien gehören zur bezeichneten Wettbewerbsabrede"
      (f.clause.key.duty == r.covenantDuty && f.clause.key.beneficiary == r.assessment.subject &&
        f.clause.key.liable == r.employee),
    .fact "Der Strafschuldner ist Handlungsgehilfe des Strafgläubigers" r.commercialEmployee [electionSource],
    .fact "Gesichert ist die nachvertraglich übernommene Wettbewerbsunterlassung"
      r.postEmploymentNoncompete [electionSource],
    f.nonperformance electionSource, referredEvidence electionSource (f.clause.effective electionSource)]

def Review.penaltyInstead (r : Review) : Guard := .all [
  r.scope,referredEvidence electionSource (r.enforcement.breach.forfeited r.enforcement.clause r.enforcement.clause.asOf)]

def Review.performanceExcludedByElection (r : Review) : Guard := .all [
  r.scope,referredEvidence electionSource (r.enforcement.atDemand electionSource (fun _ => r.enforcement.nonperformance electionSource))]

def Review.specialBasis (r : Review) : Guard := .all [r.scope,
  .fact "Eine selbständige Rechtsgrundlage lässt das Verbot ohne Entschädigungszusage verbindlich sein"
    r.independentBindingBasis [specialSource]]

def Review.damageRule (r : Review) (id : String) : Guard := .all [
  r.scope,.deny r.specialBasis,
  referredEvidence electionSource (.any ((r.enforcement.damageRules.filter (·.id == id)).map (·.guard)))]

def Review.reductionAvailable (r : Review) : Guard := .all [
  r.scope,referredEvidence reductionSource (r.reduction.review r.enforcement.clause.asOf false)]

def Review.specialPenaltyOnly (r : Review) : Guard := .all [r.specialBasis,r.penaltyInstead]

end GermanLegalLean.HGB.EmployeeCovenantPenalty
