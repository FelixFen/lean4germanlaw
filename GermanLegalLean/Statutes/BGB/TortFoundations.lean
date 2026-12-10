import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.TortFoundations

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev rightsSource := "bgb.823.1.1.damage-from-culpable-unlawful-infringement-of-a-protected-right"
abbrev protectiveLawSource := "bgb.823.2.1.damage-from-violation-of-a-law-protecting-the-injured-person"
abbrev independentFaultSource := "bgb.823.2.2.a-violation-possible-without-fault-still-requires-fault-for-damages"
abbrev falseCreditSource := "bgb.824.1.1.false-factual-statement-apt-to-harm-credit-or-livelihood-can-create-liability"
abbrev constructiveKnowledgeSource := "bgb.824.1.1.liability-can-extend-to-falsity-that-the-speaker-should-have-known"
abbrev legitimateInterestSource := "bgb.824.2.1.communication-may-be-privileged-where-the-speaker-lacks-knowledge-and-an-interest-is-legitimate"
abbrev sexualAutonomySource := "bgb.825.1.damage-caused-by-the-specified-inducement-of-sexual-acts"
abbrev immoralDamageSource := "bgb.826.1.intentional-damage-caused-in-a-manner-contrary-to-good-morals"

structure IncidentKey where
  incident : String
  conductId : String
  responsible : String
  injured : String
  loss : String
  deriving BEq, Repr

def IncidentKey.identified (key : IncidentKey) : Bool :=
  !key.incident.isEmpty && !key.conductId.isEmpty && !key.loss.isEmpty &&
    !key.responsible.isEmpty && !key.injured.isEmpty && key.responsible != key.injured

structure Harm where
  key : IncidentKey
  conduct : Occurrence
  damage : Occurrence
  actualInjuryOrEconomicDamage : Evidence := .unknown
  legallyAttributableToThisConduct : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Harm.established (harm : Harm) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Schädigende Handlung, Schaden und beide Beteiligte sind bestimmt"
      (harm.key.identified && harm.key.conductId == harm.conduct.name),
    harm.conduct.observed asOf "Festgestellte Handlung oder rechtlich relevantes Unterlassen" [source],
    harm.damage.observed asOf "Tatsächlich eingetretener Schaden" [source],
    .check "Die schädigende Handlung geht dem konkreten Schaden voraus oder fällt zeitlich mit ihm zusammen"
      (harm.conduct.atTime ≤ harm.damage.atTime),
    fact source "Der maßgebliche erfasste Schaden ist tatsächlich eingetreten" harm.actualInjuryOrEconomicDamage,
    fact source "Der Schaden ist der konkret bezeichneten Handlung rechtlich kausal zurechenbar"
      harm.legallyAttributableToThisConduct,
    fact source "Die gepinnte Normfassung ist für den konkreten Vorgang anwendbar" harm.pinnedLawApplies]

inductive ProtectedInterest where
  | life | body | health | freedom | property | otherRight (designation : String)
  deriving BEq, Repr

structure RightInjury where
  incident : IncidentKey
  interest : ProtectedInterest
  violation : Occurrence
  legalRightOfInjuredPerson : Evidence := .unknown
  infringementActuallyOccurred : Evidence := .unknown
  infringementWasCausedByThisConduct : Evidence := .unknown
  unlawfullyInfringedInThisScope : Evidence := .unknown
  particularDamageFollowsThisInfringement : Evidence := .unknown
  deriving Repr

def RightInjury.applies (injury : RightInjury) (harm : Harm) (asOf : Tick) : Guard :=
  if injury.incident != harm.key then gap rightsSource "Konkretes verletztes Recht der geschädigten Person in diesem Vorgang"
  else .all [injury.violation.observed asOf "Tatsächlich dokumentierte Rechtsgutsverletzung" [rightsSource],
    .check "Verletzung und zugeordneter Schaden liegen zeitlich nach der jeweiligen Handlung"
      (harm.conduct.atTime ≤ injury.violation.atTime && injury.violation.atTime ≤ harm.damage.atTime),
    match injury.interest with
    | .otherRight name => .check "Das sonstige Recht ist konkret bezeichnet" !name.isEmpty
    | _ => .top,
    fact rightsSource "Das erfasste Rechtsgut gehört der geschädigten Person oder schützt sie in diesem Fall"
      injury.legalRightOfInjuredPerson,
    fact rightsSource "Das konkret bestimmte Rechtsgut wurde tatsächlich verletzt" injury.infringementActuallyOccurred,
    fact rightsSource "Gerade die Handlung der geprüften Person ist für diese Rechtsgutsverletzung rechtlich ursächlich"
      injury.infringementWasCausedByThisConduct,
    fact rightsSource "Gerade die Rechtsgutsverletzung war widerrechtlich" injury.unlawfullyInfringedInThisScope,
    fact rightsSource "Der konkrete Schaden beruht auf der bezeichneten Rechtsgutsverletzung"
      injury.particularDamageFollowsThisInfringement]

inductive FaultTarget where
  | right (interest : ProtectedInterest)
  | protectiveNorm (provision : String)
  | damage
  deriving BEq, Repr

inductive FaultStandard where | intent | intentOrNegligence
  deriving BEq, Repr

structure Fault where
  incident : IncidentKey
  target : FaultTarget
  examinedConductAt : Tick
  actedIntentionally : Evidence := .unknown
  wasNegligent : Evidence := .unknown
  deriving Repr

def Fault.assesses (fault : Fault) (harm : Harm) (target : FaultTarget) : Bool :=
  fault.incident == harm.key && fault.target == target && fault.examinedConductAt == harm.conduct.atTime

def Fault.applies (fault : Fault) (harm : Harm) (expected : FaultTarget) (standard : FaultStandard)
    (source : String) : Guard :=
  if !fault.assesses harm expected then
    gap source "Verschulden der bezeichneten Person gerade für die geprüfte Verletzung und Handlung"
  else
    let intent := fact source "Vorsatz für den maßgeblichen Tatbestand wurde konkret festgestellt" fault.actedIntentionally
    match standard with
    | .intent => intent
    | .intentOrNegligence => .any [intent,fact source "Fahrlässigkeit für den maßgeblichen Tatbestand wurde konkret festgestellt" fault.wasNegligent]

def rightInfringement (harm : Harm) (injury : RightInjury) (fault : Fault) (asOf : Tick) : Guard :=
  .all [harm.established asOf rightsSource,injury.applies harm asOf,
    fault.applies harm (.right injury.interest) .intentOrNegligence rightsSource]

structure ProtectiveLawBreach where
  incident : IncidentKey
  provision : String
  violated : Occurrence
  designedToProtectThisPersonAndRisk : Evidence := .unknown
  legallyViolatedInThisIncident : Evidence := .unknown
  thisViolationCausedTheQualifiedLoss : Evidence := .unknown
  normCanBeViolatedWithoutFault : Evidence := .unknown
  positiveFindingOfBreachAlreadyProvesRequiredFault : Evidence := .unknown
  deriving Repr

def ProtectiveLawBreach.violationApplies (breach : ProtectiveLawBreach) (harm : Harm) (asOf : Tick) : Guard :=
  if breach.incident != harm.key || breach.provision.isEmpty then
    gap protectiveLawSource "Verletzung des bestimmten Schutzgesetzes gerade zum Nachteil der erfassten Person"
  else .all [breach.violated.observed asOf "Sachlich festgestellter Schutzgesetzverstoß" [protectiveLawSource],
    .check "Der Schutzgesetzverstoß ist der Handlung und dem späteren Schaden zeitlich zugeordnet"
      (harm.conduct.atTime ≤ breach.violated.atTime && breach.violated.atTime ≤ harm.damage.atTime),
    fact protectiveLawSource "Das konkrete Gesetz bezweckt den Schutz dieser Person vor dem geprüften Risiko"
      breach.designedToProtectThisPersonAndRisk,
    fact protectiveLawSource "Die konkrete Handlung verletzt das einschlägige Schutzgesetz"
      breach.legallyViolatedInThisIncident,
    fact protectiveLawSource "Der Schaden ist gerade aus diesem Schutzgesetzverstoß hervorgegangen"
      breach.thisViolationCausedTheQualifiedLoss]

def ProtectiveLawBreach.separateFaultRequired (breach : ProtectiveLawBreach) (harm : Harm) (asOf : Tick) : Guard :=
  .all [breach.violationApplies harm asOf,
    fact independentFaultSource "Der konkret geprüfte Verstoß ist nach dem Gesetz auch ohne Verschulden möglich"
      breach.normCanBeViolatedWithoutFault]

def ProtectiveLawBreach.compensation (breach : ProtectiveLawBreach) (harm : Harm) (fault : Fault) (asOf : Tick) : Guard :=
  let faultInBreach := Guard.all [
    .deny (fact independentFaultSource "Ein Verstoß ist nach dem Inhalt dieses Gesetzes auch ohne Verschulden möglich"
      breach.normCanBeViolatedWithoutFault),
    fact protectiveLawSource "Der erwiesene Normverstoß umfasst bereits das für diese Haftung erforderliche Verschulden"
      breach.positiveFindingOfBreachAlreadyProvesRequiredFault]
  let target := FaultTarget.protectiveNorm breach.provision
  let separately := fault.applies harm target .intentOrNegligence independentFaultSource
  .all [harm.established asOf protectiveLawSource,breach.violationApplies harm asOf,
    if faultInBreach.established && fault.assesses harm target &&
        fault.actedIntentionally == .no && fault.wasNegligent == .no then
      fact independentFaultSource "Widersprechende Feststellungen zum Verschulden für denselben Schutzgesetzverstoß" .disputed
    else .any [faultInBreach,separately]]

end GermanLegalLean.BGB.TortFoundations
