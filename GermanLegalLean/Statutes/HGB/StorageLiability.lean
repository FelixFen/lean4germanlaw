import GermanLegalLean.Statutes.HGB.StorageInsurance

namespace GermanLegalLean.HGB.StorageLiability

open BGB.AvoidanceGrounds (Observation)
open StorageInsurance (Storage reachedInOrder)

abbrev custodySource := "hgb.475.1.1.custody-loss-or-damage"
abbrev thirdPartySource := "hgb.475.1.2.liability-during-authorized-outsourcing"

inductive Harm where
  | loss | damage | other | unresolved
  deriving Repr

structure Incident where
  goods : String
  kind : Harm
  occurred : Observation
  causedClaimedLoss : Evidence
  unavoidableWithMerchantCare : Evidence
  deriving Repr

structure Review where
  storage : Storage
  accepted : Observation
  delivered : Observation
  incident : Incident
  externalStorage : Option StorageInsurance.Review
  externalCustodyAtIncident : Evidence
  deriving Repr

def Review.withinCustody (r : Review) : Guard :=
  let checkDelivery := match r.delivered with
    | .absent => .top
    | event => reachedInOrder r.incident.occurred event custodySource
  .all [r.storage.scope custodySource,
    r.accepted.seen r.storage.assessment.asOf "Gut wurde zur Lagerung übernommen" [custodySource],
    r.incident.occurred.seen r.storage.assessment.asOf "Verlust- oder Beschädigungsereignis ist eingetreten" [custodySource],
    .check "Das Ereignis betrifft das übernommene Lagergut" (r.incident.goods == r.storage.goods),
    reachedInOrder r.accepted r.incident.occurred custodySource,
    checkDelivery]

def Review.liable (r : Review) : Guard := .all [
  r.withinCustody,
  match r.incident.kind with
  | .loss | .damage => .top
  | .other => .bottom
  | .unresolved => .fact "Verlust oder Beschädigung des Lagerguts ist ungeklärt" .unknown [custodySource],
  .fact "Der geltend gemachte Schaden ist durch das Ereignis entstanden"
    r.incident.causedClaimedLoss [custodySource],
  .deny (.fact "Der Schaden war auch mit der Sorgfalt eines ordentlichen Kaufmanns nicht abzuwenden"
    r.incident.unavoidableWithMerchantCare [custodySource])]

def Review.liableDuringAuthorizedThirdPartyStorage (r : Review) : Guard :=
  let source := thirdPartySource
  .all [r.liable,
    match r.externalStorage with
    | none => .bottom
    | some external => .all [
      .check "Die Drittlagerung erfasst denselben Einlagerer, Lagerhalter und dasselbe Gut"
        (external.storage.assessment.subject == r.storage.assessment.subject &&
          external.storage.depositor == r.storage.depositor && external.storage.goods == r.storage.goods),
      external.mayPlaceWithThirdParty,
      reachedInOrder (.occurred external.intendedPlacement) r.incident.occurred source,
      .fact "Das Gut war zum Ereigniszeitpunkt tatsächlich bei dem Dritten eingelagert"
        r.externalCustodyAtIncident [source]]]

end GermanLegalLean.HGB.StorageLiability
