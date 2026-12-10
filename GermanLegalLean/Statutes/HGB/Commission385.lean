import GermanLegalLean.Statutes.HGB.Commission384

namespace GermanLegalLean.HGB.Commission385

open BGB.AvoidanceGrounds (Observation)

abbrev damagesSource := "hgb.385.1.1.loss-from-unauthorised-deviation"
abbrev rejectionSource := "hgb.385.1.1.rejection-of-unauthorised-transaction"
abbrev departureSource := "hgb.385.2.1.authorised-departure-under-section-665"

structure Deviation where
  execution : Commission384.Execution
  applicableInstruction : Evidence
  departed : Evidence
  reasonableToAssumePrincipalWouldApprove : Evidence
  divergenceNotified : Observation
  principalDecisionAwaited : Evidence
  dangerInWaiting : Evidence
  priceDeviationOnly : Evidence
  attributableFault : Evidence
  lossFromDeviation : Evidence
  deriving Repr

def Deviation.scope (d : Deviation) (source : String) : Guard := .all [
  d.execution.scope source,
  .fact "Eine wirksame Weisung erfasst dieses Geschäft" d.applicableInstruction [source],
  .fact "Der Kommissionär ist von der Weisung abgewichen" d.departed [source]]

def Deviation.authorisedUnder665 (d : Deviation) : Guard := .all [
  d.scope departureSource,
  .fact "Der Kommissionär durfte nach den Umständen die Billigung annehmen"
    d.reasonableToAssumePrincipalWouldApprove [departureSource],
  .any [
    .all [d.divergenceNotified.seen d.execution.commission.assessment.asOf
        "Die beabsichtigte Abweichung wurde dem Kommittenten angezeigt" [departureSource],
      Commission384.noEarlier d.divergenceNotified d.execution.concluded departureSource,
      .fact "Die Entschließung des Kommittenten wurde abgewartet" d.principalDecisionAwaited [departureSource]],
    .fact "Mit dem Aufschub wäre Gefahr verbunden" d.dangerInWaiting [departureSource]]]

def Deviation.unauthorised (d : Deviation) : Guard :=
  .all [d.scope rejectionSource,.deny d.authorisedUnder665]

def Deviation.liable (d : Deviation) : Guard := .all [
  d.unauthorised,
  .fact "Die Weisungsverletzung ist zu vertreten" d.attributableFault [damagesSource],
  .fact "Die Abweichung hat einen ersatzfähigen Schaden verursacht" d.lossFromDeviation [damagesSource]]

def Deviation.mayRejectForNonpriceDeviation (d : Deviation) : Guard := .all [
  d.unauthorised,
  .deny (.fact "Die Weigerung beruht ausschließlich auf der Abweichung von einem Preislimit"
    d.priceDeviationOnly [rejectionSource])]

end GermanLegalLean.HGB.Commission385
