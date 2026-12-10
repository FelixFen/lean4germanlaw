import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffect

namespace GermanLegalLean.HGB.WarehouseReceiptDelivery

open BGB.AvoidanceGrounds (Observation)

abbrev demandSource := "hgb.475e.1.1.legitimated-holder-demands-delivery"
abbrev returnSource := "hgb.475e.2.1.return-receipt-with-certification"
abbrev noExaminationSource := "hgb.475e.2.2.no-duty-to-authenticate-endorsements"
abbrev refusalSource := "hgb.475e.2.3.delivery-barred-on-knowledge-of-nonentitlement"
abbrev partialSource := "hgb.475e.3.1.partial-delivery-marked-on-receipt"
abbrev signatureSource := "hgb.475e.3.2.keeper-signs-partial-delivery-entry"
abbrev liabilitySource := "hgb.475e.4.1.causal-damage-to-entitled-person"

structure Request where
  holder : WarehouseReceiptEffect.Holder
  outstandingUnits : Nat
  requestedUnits : Nat
  recipientEntitled : Evidence
  keeperKnowsRecipientNotEntitled : Evidence
  keeperGrosslyNegligentlyUnaware : Evidence
  deriving Repr

def Request.inRange (r : Request) : Guard :=
  .check "Die angefragte Menge ist positiv und überschreitet die geschuldete Menge nicht"
    (0 < r.requestedUnits && r.requestedUnits ≤ r.outstandingUnits)

def Request.mayDemand (r : Request) : Guard := .all [r.holder.legitimated, r.inRange]

def Request.full (r : Request) : Guard := .all [
  r.inRange,
  .check "Die gesamte geschuldete Restmenge soll ausgeliefert werden" (r.requestedUnits == r.outstandingUnits)]

def Request.partial (r : Request) : Guard := .all [
  r.inRange,
  .check "Die angefragte Menge ist kleiner als die noch geschuldete Restmenge"
    (r.requestedUnits < r.outstandingUnits)]

def Request.noAuthenticityCheckObligation (r : Request) : Guard := .all [
  r.holder.receipt.scope,
  match r.holder.form with
  | .order _ (_ :: _) => .top
  | .unresolved => .fact "Ob Indossamente am Lagerschein vorliegen, ist ungeklärt" .unknown [noExaminationSource]
  | _ => .bottom]

def Request.deliveryBarred (r : Request) : Guard := .all [
  r.mayDemand,
  .deny (.fact "Der formell legitimierte Empfänger ist materiell aus dem Lagerschein berechtigt"
    r.recipientEntitled [refusalSource]),
  .any [
    .fact "Der Lagerhalter kennt die fehlende Berechtigung" r.keeperKnowsRecipientNotEntitled [refusalSource],
    .fact "Der Lagerhalter verkennt die fehlende Berechtigung infolge grober Fahrlässigkeit"
      r.keeperGrosslyNegligentlyUnaware [refusalSource]]]

structure Surrender where
  receiptId : String
  returned : Evidence
  certifiesDelivery : Evidence
  deriving Repr

def Surrender.returnsCorrectReceipt (s : Surrender) (r : Request) : Guard := .all [
  .check "Die Rückgabe betrifft den konkret ausgestellten Lagerschein"
    (s.receiptId == r.holder.receipt.issue.receiptId),
  .fact "Der Lagerschein wird an den Lagerhalter zurückgegeben" s.returned [returnSource]]

def Surrender.permitsFullDelivery (s : Surrender) (r : Request) : Guard := .all [
  r.mayDemand, r.full,
  s.returnsCorrectReceipt r,
  .fact "Auf dem Lagerschein ist die Auslieferung bescheinigt" s.certifiesDelivery [returnSource],
  .deny r.deliveryBarred]

structure Deduction where
  receiptId : String
  deductedUnits : Nat
  entered : Evidence
  signedByKeeper : Evidence
  deriving Repr

def Deduction.recorded (d : Deduction) (r : Request) : Guard := .all [
  .check "Der Abschreibungsvermerk betrifft diesen Lagerschein und die ausgelieferte Teilmenge"
    (d.receiptId == r.holder.receipt.issue.receiptId && d.deductedUnits == r.requestedUnits),
  .fact "Die Teilauslieferung ist im Lagerschein abgeschrieben" d.entered [partialSource]]

def Deduction.keeperSigned (d : Deduction) (r : Request) : Guard := .all [
  r.holder.receipt.scope, r.partial, d.recorded r,
  .fact "Der Lagerhalter hat den Abschreibungsvermerk unterschrieben" d.signedByKeeper [signatureSource]]

def Deduction.permitsPartialDelivery (d : Deduction) (r : Request) : Guard := .all [
  r.mayDemand, d.keeperSigned r, .deny r.deliveryBarred]

structure Loss where
  request : Request
  surrender : Surrender
  deduction : Deduction
  delivered : Observation
  injuredParty : String
  injuredPartyEntitled : Evidence
  causedDamageCents : Option Nat
  lossFromOmittedSurrenderOrEntry : Evidence
  deriving Repr

def Loss.confirmedDamage (l : Loss) : Guard :=
  match l.causedDamageCents with
  | some amount => .check "Der kausal zugeordnete Schaden ist positiv" (0 < amount)
  | none => .fact "Ob durch die Auslieferung ein Schaden entstand, ist ungeklärt" .unknown [liabilitySource]

def Loss.keeperLiable (l : Loss) : Guard :=
  let r := l.request
  let issue := r.holder.receipt.issue
  .all [
    r.holder.receipt.scope,
    l.delivered.seen issue.assessment.asOf "Der Lagerhalter hat das Gut bis zum Prüfzeitpunkt herausgegeben"
      [liabilitySource],
    .check "Die geschädigte Person ist bezeichnet" (!l.injuredParty.isEmpty),
    .fact "Die geschädigte Person ist aus dem Lagerschein berechtigt" l.injuredPartyEntitled [liabilitySource],
    .any [
      .all [r.full, .deny (l.surrender.returnsCorrectReceipt r)],
      .all [r.partial, .deny (l.deduction.recorded r)]],
    l.confirmedDamage,
    .fact "Der Schaden beruht auf der unterlassenen Rückgabe oder Abschreibung"
      l.lossFromOmittedSurrenderOrEntry [liabilitySource]]

end GermanLegalLean.HGB.WarehouseReceiptDelivery
