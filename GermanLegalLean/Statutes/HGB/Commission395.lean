import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission395

open BGB.AvoidanceGrounds (Observation)

abbrev customarySource := "hgb.395.1.customary-bill-endorsement"
abbrev unqualifiedSource := "hgb.395.1.bill-endorsement-without-reservation"

structure Review where
  contract : Commission383.Contract
  billId : String
  isBillOfExchange : Evidence
  endorsed : Observation
  customaryManner : Evidence
  reservation : Evidence
  deriving Repr

def Review.applies (r : Review) (source : String) : Guard := .all [
  r.contract.qualifies,
  r.contract.matchingTransaction r.contract.id r.billId,
  .check "Der Auftrag betrifft den Ankauf" (r.contract.direction == .purchase),
  .fact "Der Gegenstand ist ein Wechsel" r.isBillOfExchange [source],
  r.endorsed.seen r.contract.assessment.asOf "Der Kommissionär hat den Wechsel indossiert" [source],
  match r.contract.undertaking.when?, r.endorsed.when? with
  | some accepted, some endorsement =>
    .check "Das Indossament erfolgt frühestens bei der Übernahme des Auftrags" (accepted.noLaterThan endorsement)
  | _, _ => .fact "Die Reihenfolge von Auftragsübernahme und Indossament ist ungeklärt" .unknown [source]]

def Review.endorsesInCustomaryManner (r : Review) : Guard := .all [
  r.applies customarySource,
  .fact "Das Indossament erfolgt in üblicher Weise" r.customaryManner [customarySource]]

def Review.endorsesWithoutReservation (r : Review) : Guard := .all [
  r.applies unqualifiedSource,
  .deny (.fact "Das Indossament enthält einen Vorbehalt" r.reservation [unqualifiedSource])]

end GermanLegalLean.HGB.Commission395
