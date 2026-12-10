import GermanLegalLean.Statutes.HGB.StorageContract

namespace GermanLegalLean.HGB.StoragePooling

open BGB.AvoidanceGrounds (Observation)

abbrev mixSource := "hgb.469.1.1.authorized-pooling-requires-express-consent"
abbrev ownershipSource := "hgb.469.2.1.coownership-from-deposit"
abbrev deliverySource := "hgb.469.3.1.deliver-due-share-without-other-consents"

structure Lot where
  id : String
  owner : String
  depositor : String
  goodsKind : String
  grade : String
  units : Nat
  fungible : Evidence
  expressConsent : Evidence
  deposit : Observation
  deriving Repr

structure Pool where
  contract : StorageContract.Review
  lots : List Lot
  rosterComplete : Evidence
  deriving Repr

def Lot.matches (lot reference : Lot) : Guard := .all [
  .check "Das weitere Los hat dieselbe Art und Güte wie das Referenzlos"
    (!lot.goodsKind.isEmpty && !lot.grade.isEmpty &&
      lot.goodsKind == reference.goodsKind && lot.grade == reference.grade),
  .check "Los, Einlagerer und Menge sind bestimmt" (!lot.id.isEmpty && !lot.depositor.isEmpty && lot.units > 0),
  .fact ("Das Los ist vertretbar: " ++ lot.id) lot.fungible [mixSource],
  .fact ("Der Einlagerer hat der Vermischung ausdrücklich zugestimmt: " ++ lot.depositor)
    lot.expressConsent [mixSource]]

def Pool.mayMix (p : Pool) : Guard := .all [
  p.contract.contractScope mixSource,
  .fact "Alle zur Vermischung vorgesehenen Lose wurden erfasst" p.rosterComplete [mixSource],
  let ids := p.lots.map Lot.id
  .check "Mindestens zwei unterscheidbare Lose sind bezeichnet" (ids.length ≥ 2 && ids.eraseDups.length == ids.length),
  match p.lots.head? with
  | none => .bottom
  | some reference => .all (p.lots.map (·.matches reference))]

def Pool.depositedLots (p : Pool) : List Lot :=
  p.lots.filter fun lot =>
    (lot.deposit.seen p.contract.assessment.asOf ("Einlagerung des Loses " ++ lot.id) [ownershipSource]).established

def Pool.recordedDeposits (p : Pool) : Guard :=
  let registered := p.depositedLots
  let countUncertain := p.lots.any fun lot =>
    match lot.deposit with
    | .unknown | .disputed => true
    | _ => false
  .all [
    if countUncertain then .fact "Der eingelagerte Bestand ist noch nicht abschließend festgestellt"
      .unknown [ownershipSource]
    else .check "Mindestens zwei bereits eingelagerte Lose bilden den Sammelbestand" (registered.length ≥ 2),
    .all (registered.map fun lot =>
      .check "Der Eigentümer bei der Einlagerung ist festgestellt" (!lot.owner.isEmpty))]

def Pool.recordedParty (p : Pool) (person : String) (role : Lot → String) (source : String) : Guard :=
  if person.isEmpty then .bottom
  else if p.depositedLots.any (fun lot => role lot == person) then .top
  else
    .any (p.lots.filter (fun lot => role lot == person) |>.map fun lot =>
      match lot.deposit with
      | .unknown => .fact ("Einlagerung des Loses ungeklärt: " ++ lot.id) .unknown [source]
      | .disputed => .fact ("Einlagerung des Loses streitig: " ++ lot.id) .disputed [source]
      | .occurred _ | .absent => .bottom)

def Pool.coowner (p : Pool) (owner : String) : Guard := .all [
  p.mayMix,
  p.recordedDeposits,
  p.recordedParty owner Lot.owner ownershipSource]

def Pool.ownerShare (p : Pool) (owner : String) : Option (Nat × Nat) :=
  if (p.coowner owner).established then
    some ((p.depositedLots.filter (·.owner == owner)).foldl (fun units lot => units + lot.units) 0,
      p.depositedLots.foldl (fun units lot => units + lot.units) 0)
  else none

structure Delivery where
  pool : Pool
  recipient : String
  requestedUnits : Nat
  entitledUnits : Option Nat
  deriving Repr

def Delivery.mayDeliverWithoutAdditionalConsent (d : Delivery) : Guard := .all [
  d.pool.mayMix,
  d.pool.recordedDeposits,
  d.pool.recordedParty d.recipient Lot.depositor deliverySource,
  .check "Die auszuhändigende Menge ist positiv" (d.requestedUnits > 0),
  match d.entitledUnits with
  | some due => .check "Die Auslieferung überschreitet den dem Einlagerer gebührenden Anteil nicht"
      (d.requestedUnits ≤ due)
  | none => .fact "Der gebührende Anteil des Einlagerers ist ungeklärt" .unknown [deliverySource]]

end GermanLegalLean.HGB.StoragePooling
