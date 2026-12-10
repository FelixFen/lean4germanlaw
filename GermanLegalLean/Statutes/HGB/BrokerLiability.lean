import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerLiability

open BGB.AvoidanceGrounds (Observation)

abbrev liabilitySource := "hgb.98.1.liability-to-each-party-for-culpably-caused-damage"

structure Breach where
  id : String
  broker : String
  brokerageId : String
  occurred : Observation
  violatesBrokerDutyToClaimant : Evidence
  deliberateBreach : Evidence
  failedRequiredCare : Evidence
  personallyResponsible : Evidence
  deriving Repr

structure Injury where
  injuredParty : String
  causeId : String
  occurred : Observation
  compensableLoss : Evidence
  causedByBreach : Evidence
  deriving Repr

structure Review where
  status : BrokerStatus.Review
  brokerageId : String
  firstParty : String
  secondParty : String
  claimant : String
  breach : Breach
  injury : Injury
  deriving Repr

def Review.protectedParty (r : Review) : Guard := .all [
  r.status.hasBrokerStatus,
  .check "Die anspruchstellende Person ist eine der zwei Parteien des bezeichneten Vermittlungsvorgangs"
    (!r.brokerageId.isEmpty && !r.firstParty.isEmpty && !r.secondParty.isEmpty && r.firstParty != r.secondParty &&
      (r.claimant == r.firstParty || r.claimant == r.secondParty) && r.claimant != r.status.assessment.subject)]

def Review.culpableBreach (r : Review) : Guard := .all [
  r.protectedParty,
  .check "Das Verhalten stammt vom geprüften Makler und betrifft den bezeichneten Vermittlungsvorgang"
    (!r.breach.id.isEmpty && r.breach.broker == r.status.assessment.subject && r.breach.brokerageId == r.brokerageId),
  r.breach.occurred.seen r.status.assessment.asOf "Die Pflichtverletzung liegt bis zum Stichtag vor" [liabilitySource],
  .fact "Das Verhalten verletzt eine Maklerpflicht gegenüber dem konkreten Anspruchsteller"
    r.breach.violatesBrokerDutyToClaimant [liabilitySource],
  .fact "Der Makler ist für das konkret geprüfte Verhalten verantwortlich"
    r.breach.personallyResponsible [liabilitySource],
  .any [.fact "Der Makler verletzt seine Pflicht vorsätzlich" r.breach.deliberateBreach [liabilitySource],
    .fact "Der Makler lässt die im Verkehr erforderliche Sorgfalt außer Acht"
      r.breach.failedRequiredCare [liabilitySource]]]

def Review.liable (r : Review) : Guard := .all [
  r.culpableBreach,
  .check "Der Schaden fällt beim Anspruchsteller an und ist derselben Pflichtverletzung zugeordnet"
    (r.injury.injuredParty == r.claimant && r.injury.causeId == r.breach.id),
  r.injury.occurred.seen r.status.assessment.asOf "Der Schaden ist bis zum Stichtag eingetreten" [liabilitySource],
  (match r.injury.occurred.when? with
   | some t => r.breach.occurred.seen t "Die Pflichtverletzung geschah spätestens beim Schadenseintritt" [liabilitySource]
   | none => .fact "Zeitlicher Zusammenhang von Pflichtverletzung und Schaden ist offen" .unknown [liabilitySource]),
  .fact "Ein ersatzfähiger Schaden des Anspruchstellers liegt vor" r.injury.compensableLoss [liabilitySource],
  .fact "Die schuldhafte Pflichtverletzung hat diesen Schaden zurechenbar verursacht"
    r.injury.causedByBreach [liabilitySource]]

end GermanLegalLean.HGB.BrokerLiability
