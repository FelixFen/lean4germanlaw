import GermanLegalLean.Statutes.BGB.TortAccountability

namespace GermanLegalLean.BGB.TortEquitableCompensation

open TortFoundations TortSpecialGrounds TortAccountability
open Obligations (Datum)
open SuretyAgreement (fact gap)

abbrev qualifyingTortSource := "bgb.829.1.damage-in-a-described-tort-despite-exclusion-under-827-or-828"
abbrev supervisionSource := "bgb.829.1.compensation-only-to-the-extent-recovery-from-a-supervisor-cannot-be-obtained"
abbrev equitySource := "bgb.829.1.compensation-only-to-the-extent-equity-requires-having-regard-to-the-parties"
abbrev supportSource := "bgb.829.1.compensation-preserves-adequate-own-support-and-legal-maintenance-obligations"

structure SupervisionRecovery where
  incident : IncidentKey
  assessedAt : Tick
  currency : String
  obtainableForThisDamage : Datum Nat
  legallyObtainableAmountFromSupervisorsWasExamined : Evidence := .unknown
  recoverableInFull : Evidence := .unknown
  deriving Repr

structure EquityAssessment where
  incident : IncidentKey
  assessedAt : Tick
  currency : String
  warrantedAmount : Datum Nat
  partiesAndCircumstancesAreProperlyWeighed : Evidence := .unknown
  deriving Repr

structure MaintenanceProtection where
  incident : IncidentKey
  assessedAt : Tick
  currency : String
  availableResources : Datum Nat
  needsForAdequateOwnSupport : Datum Nat
  statutoryMaintenanceDuties : Datum Nat
  comparableSamePeriodAndSeparateNeeds : Evidence := .unknown
  deriving Repr

def MaintenanceProtection.unreserved (resources : MaintenanceProtection) : Datum Nat :=
  match resources.availableResources,resources.needsForAdequateOwnSupport,resources.statutoryMaintenanceDuties with
  | .found available,.found ownSupport,.found legalMaintenance => .found (available - (ownSupport + legalMaintenance))
  | .found available,.found ownSupport,_ => if available ≤ ownSupport then .found 0 else
      match resources.statutoryMaintenanceDuties with
      | .disputed => .disputed
      | _ => .unknown
  | .found available,_,.found legalMaintenance => if available ≤ legalMaintenance then .found 0 else
      match resources.needsForAdequateOwnSupport with
      | .disputed => .disputed
      | _ => .unknown
  | .disputed,_,_ | _,.disputed,_ | _,_,.disputed => .disputed
  | _,_,_ => .unknown

structure EquitableClaim where
  ground : TortGround
  accountability : Accountability
  otherwiseQualifyingApartFromPersonalAccountability : Evidence := .unknown
  assessedDamage : Datum Nat
  currency : String
  supervision : SupervisionRecovery
  equity : EquityAssessment
  resources : MaintenanceProtection
  deriving Repr

def EquitableClaim.qualifiesByKind (claim : EquitableClaim) (asOf : Tick) : Guard :=
  .all [claim.ground.beforeAccountability asOf,claim.accountability.excludesFor claim.ground asOf,
    fact qualifyingTortSource "Der Fall entspricht im Übrigen dem konkret bezeichneten Tatbestand der §§ 823 bis 826"
      claim.otherwiseQualifyingApartFromPersonalAccountability]

def EquitableClaim.afterSupervision (claim : EquitableClaim) (asOf : Tick) : Datum Nat :=
  let outside := claim.supervision
  if outside.incident != claim.ground.harm.key || outside.assessedAt != asOf ||
      outside.currency != claim.currency || claim.currency.isEmpty then .unknown
  else if outside.legallyObtainableAmountFromSupervisorsWasExamined == .disputed then .disputed
  else if outside.legallyObtainableAmountFromSupervisorsWasExamined != .yes then .unknown
  else if outside.recoverableInFull == .disputed then .disputed
  else match claim.assessedDamage,outside.obtainableForThisDamage with
  | .found damage,.found coverage =>
    if (outside.recoverableInFull == .yes && coverage < damage) ||
        (outside.recoverableInFull == .no && damage ≤ coverage) then .disputed
    else .found (damage - coverage)
  | .disputed,_ | _,.disputed => .disputed
  | _,_ => if outside.recoverableInFull == .yes then .found 0 else .unknown

def EquitableClaim.warranted (claim : EquitableClaim) (asOf : Tick) : Datum Nat :=
  let view := claim.equity
  if view.incident != claim.ground.harm.key || view.assessedAt != asOf ||
      view.currency != claim.currency || claim.currency.isEmpty then .unknown
  else if view.partiesAndCircumstancesAreProperlyWeighed == .disputed then .disputed
  else if view.partiesAndCircumstancesAreProperlyWeighed != .yes then .unknown
  else view.warrantedAmount

def EquitableClaim.spareFunds (claim : EquitableClaim) (asOf : Tick) : Datum Nat :=
  let view := claim.resources
  if view.incident != claim.ground.harm.key || view.assessedAt != asOf ||
      view.currency != claim.currency || claim.currency.isEmpty then .unknown
  else if view.comparableSamePeriodAndSeparateNeeds == .disputed then .disputed
  else if view.comparableSamePeriodAndSeparateNeeds != .yes then .unknown
  else view.unreserved

def EquitableClaim.amount (claim : EquitableClaim) (asOf : Tick) : Datum Nat :=
  if !(claim.qualifiesByKind asOf).established then .unknown
  else match claim.afterSupervision asOf,claim.warranted asOf,claim.spareFunds asOf with
  | .found 0,_,_ | _,.found 0,_ | _,_,.found 0 => .found 0
  | .disputed,_,_ | _,.disputed,_ | _,_,.disputed => .disputed
  | .found outstanding,.found warranted,.found funds => .found (min outstanding (min warranted funds))
  | _,_,_ => .unknown

def positiveAmount (value : Datum Nat) (source label : String) : Guard :=
  match value with
  | .found amount => .check (label ++ s!" beträgt {amount} Geldeinheiten") (amount > 0)
  | .disputed => fact source (label ++ " ist streitig") .disputed
  | .unknown => gap source label

def EquitableClaim.outstandingFromSupervision (claim : EquitableClaim) (asOf : Tick) : Guard :=
  positiveAmount (claim.afterSupervision asOf) supervisionSource "Nicht vom Aufsichtspflichtigen erlangbarer Schadensersatz"

def EquitableClaim.consequence (claim : EquitableClaim) (asOf : Tick) : Branch (Datum Nat) :=
  let amount := claim.amount asOf
  let consequence := Guard.all [claim.outstandingFromSupervision asOf,
    positiveAmount (claim.warranted asOf) equitySource "Nach Abwägung der konkreten Umstände durch Billigkeit gebotener Ausgleich",
    positiveAmount (claim.spareFunds asOf) supportSource "Mittel oberhalb des angemessenen Unterhalts und der gesetzlichen Unterhaltspflichten"]
  ⟨"equitable-compensation",[],claim.ground.harm.key.loss,
    amount,.all [claim.qualifiesByKind asOf,consequence],some asOf⟩

end GermanLegalLean.BGB.TortEquitableCompensation
