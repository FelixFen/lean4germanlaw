import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission390

abbrev custodySource := "hgb.390.1.1.loss-or-damage-in-custody"
abbrev insuranceSource := "hgb.390.2.1.liability-for-failure-to-insure-on-instruction"

inductive Harm where
  | loss | damage | other | unresolved
  deriving Repr

structure CustodyDamage where
  commission : Commission383.Contract
  goods : String
  incident : BGB.AvoidanceGrounds.Observation
  harm : Harm
  inAgentCustodyAtIncident : Evidence
  unavoidableWithOrdinaryCare : Evidence
  deriving Repr

def CustodyDamage.liability (d : CustodyDamage) : Guard := .all [
  d.commission.qualifies,
  d.commission.matchingTransaction d.commission.id d.goods,
  d.incident.seen d.commission.assessment.asOf "Der Schadensfall ist bis zum Prüfzeitpunkt eingetreten" [custodySource],
  match d.harm with
  | .loss | .damage => .top
  | .other => .bottom
  | .unresolved => .fact "Verlust oder Beschädigung des Gutes sind ungeklärt" .unknown [custodySource],
  .fact "Das konkrete Gut befand sich beim Eintritt des Verlusts oder der Beschädigung in Verwahrung des Kommissionärs"
    d.inAgentCustodyAtIncident [custodySource],
  .deny (.fact "Die Ursache war auch mit der Sorgfalt eines ordentlichen Kaufmanns nicht abzuwenden"
    d.unavoidableWithOrdinaryCare [custodySource])]

structure InsuranceOmission where
  commission : Commission383.Contract
  goods : String
  insuranceInstructedByPrincipal : Evidence
  omittedRequiredInsurance : Evidence
  deriving Repr

def InsuranceOmission.liabilityGround (i : InsuranceOmission) : Guard := .all [
  i.commission.qualifies,
  i.commission.matchingTransaction i.commission.id i.goods,
  .fact "Der Kommittent hat die Versicherung dieses Gutes wirksam angewiesen"
    i.insuranceInstructedByPrincipal [insuranceSource],
  .fact "Der Kommissionär hat die erforderliche Versicherung unterlassen"
    i.omittedRequiredInsurance [insuranceSource]]

end GermanLegalLean.HGB.Commission390
