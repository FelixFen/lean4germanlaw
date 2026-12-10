import GermanLegalLean.Statutes.BGB.TortEquitableCompensation
import GermanLegalLean.Statutes.BGB.TortOrganizationalLiability

namespace GermanLegalLean.BGB.TortSupervisionRecovery

open TortEquitableCompensation TortOrganizationalLiability
open TortFoundations (Harm)
open TortSpecialGrounds (TortGround)
open Obligations (Datum)

structure SupervisionPosition where
  duty : SupervisionDuty
  excuse : DueCareDefence
  deriving Repr

structure SupervisionFile where
  positions : List SupervisionPosition
  date : Tick
  theRelevantSupervisoryClaimsWereFullyExamined : Evidence := .unknown
  aggregateCollectibleCoverageWithoutDoubleCountingWasExamined : Evidence := .unknown
  obtainable : Datum Nat
  fullyObtainable : Evidence := .unknown
  deriving Repr

def SupervisionFile.recovery (file : SupervisionFile) (harm : Harm) (currency : String) (asOf : Tick) : SupervisionRecovery :=
  let unknown := SupervisionRecovery.mk harm.key asOf currency .unknown .unknown .unknown
  let disputed := {unknown with
    obtainableForThisDamage := .disputed
    legallyObtainableAmountFromSupervisorsWasExamined := .disputed}
  if file.date != asOf || !file.positions.all (fun p => p.duty.duty.bound harm && p.excuse.duty == p.duty.duty) then unknown
  else
    let liable := file.positions.map (fun p => p.duty.compensation p.excuse harm asOf)
    let keys := file.positions.map (·.duty.duty)
    if keys.length != keys.eraseDups.length ||
        liable.any (fun g => g.gaps.any (·.evidence == Evidence.disputed)) ||
        file.theRelevantSupervisoryClaimsWereFullyExamined == .disputed then disputed
    else if file.theRelevantSupervisoryClaimsWereFullyExamined != .yes then unknown
    else if liable.all (·.established false) then
      if file.fullyObtainable == .yes || (match file.obtainable with | .found n => n > 0 | _ => false) then disputed
      else ⟨harm.key,asOf,currency,.found 0,.yes,.unknown⟩
    else if liable.any (·.established) && (liable.all (fun g => g.established || g.established false) || file.fullyObtainable == .yes) then
      ⟨harm.key,asOf,currency,file.obtainable,file.aggregateCollectibleCoverageWithoutDoubleCountingWasExamined,file.fullyObtainable⟩
    else unknown

def _root_.GermanLegalLean.BGB.TortEquitableCompensation.EquitableClaim.withSupervisionFinding
    (claim : EquitableClaim) (file : SupervisionFile) (asOf : Tick) : EquitableClaim :=
  {claim with supervision := file.recovery claim.ground.harm claim.currency asOf}

end GermanLegalLean.BGB.TortSupervisionRecovery
