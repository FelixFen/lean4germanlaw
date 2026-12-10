import GermanLegalLean.Statutes.BGB.BearerDebtInstruments

namespace GermanLegalLean.BGB.BearerDebtPerformance

open BearerDebtInstruments
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

structure Redemption where
  key : Key
  payer : String
  payee : Holding
  performed : Occurrence
  subject : PromisedObject
  amount : Datum Nat := .unknown
  outstandingBeforeThisPayment : Datum Nat := .unknown
  performedAsPaymentOfSamePromise : Evidence := .unknown
  applicableOtherBarriersRuledOut : Evidence := .unknown
  afterCirculationIfAtSameTime : Evidence := .unknown
  deriving Repr

def Redemption.actual (p : Redemption) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard :=
  if p.key != b.key || p.payer != b.key.issuer then
    gap dischargeSource "Tatsächliche Leistung des Ausstellers auf genau die bezeichnete Schuldverschreibung"
  else .all [
    c.binds b asOf,
    p.performed.observed asOf "Nachgewiesene Leistung des konkreten Ausstellers" [dischargeSource],
    followedBy c.act p.performed p.afterCirculationIfAtSameTime dischargeSource,
    p.payee.actual b p.performed.atTime dischargeSource,
    .check "Die bewirkte Leistung entspricht dem konkret versprochenen Gegenstand" (p.subject == b.subject),
    fact dischargeSource "Die Handlung wurde tatsächlich und nach der erfassten rechtlichen Zuordnung auf dieses Versprechen erbracht"
      p.performedAsPaymentOfSamePromise,
    fact dischargeSource "Gesonderte Hindernisse wie eine Zahlungssperre für genau diese Leistung sind nach Prüfung ausgeschlossen"
      p.applicableOtherBarriersRuledOut,
    match p.amount.value? with
    | some 0 => fact dischargeSource "Ausgewiesener Nullumfang und behauptete tatsächlich bewirkte Leistung widersprechen sich"
        (if p.performedAsPaymentOfSamePromise == .yes then .disputed else .no)
    | _ => .top]

def Redemption.dischargedAmount (p : Redemption) (b : Instrument) (c : Circulation) (asOf : Tick) :
    Guard × Option Nat :=
  let g := Guard.all [p.actual b c asOf,
    p.amount.checked "Bezifferter Umfang der tatsächlich bewirkten Leistung" [dischargeSource]
      (fun n => .check "Ein positiver Betrag ist erfüllt" (0 < n)),
    p.outstandingBeforeThisPayment.checked "Bezeichneter offener Betrag vor Leistung" [dischargeSource]
      (fun n => .check "Ein gedeckter Betrag aus dem Leistungsversprechen war noch offen" (0 < n))]
  let ext := do
    let paid ← p.amount.value?
    let outstanding ← p.outstandingBeforeThisPayment.value?
    return min paid outstanding
  (g, if g.established then ext else none)

def Redemption.despiteLackOfDisposal (p : Redemption) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard := .all [
  p.actual b c asOf,
  .deny (fact dischargeSource "Der im Zahlungszeitpunkt bezeichnete Inhaber durfte über dieselbe Schuldverschreibung verfügen"
    p.payee.authorizedToDispose)]

inductive Objection where
  | issueValidity (issuance : String) (legallyGoesToValidity : Evidence)
  | instrumentTerms (key : Key) (legallyFollowsFromSameText : Evidence)
  | immediateAgainstHolder (key : Key) (issuer holder relationship : String) (currentlyAvailable : Evidence)
  | onlyAbsentVoluntaryRelease (provenThatThisIsTheSoleGround : Evidence)
  | outsideTheseBases (classification : Evidence)
  | unknown | disputed
  deriving Repr

def Objection.available (o : Objection) (b : Instrument) (c : Circulation) (holder : Holding) (asOf : Tick) : Guard :=
  let branch := match o with
    | .issueValidity alleged relevant =>
      if alleged != b.signedAt.name then gap defenceSource "Wirksamkeitseinwendung betrifft die behauptete Ausstellung dieses Originals"
      else fact defenceSource "Der Einwendungsgrund betrifft die rechtliche Gültigkeit der konkret behaupteten Ausstellung" relevant
    | .instrumentTerms key proven =>
      if key != b.key then gap defenceSource "Einwendung aus dem Inhalt genau dieser Urkunde"
      else fact defenceSource "Die ausgewiesene Einwendung ergibt sich aus dem Inhalt dieser Schuldverschreibung" proven
    | .immediateAgainstHolder key issuer party relation proven =>
      if key != b.key || issuer != b.key.issuer || party != holder.holder || relation.isEmpty then
        gap defenceSource "Einwendung des konkreten Ausstellers unmittelbar gegen diesen Inhaber"
      else fact defenceSource "Diese konkrete Einwendung steht dem Aussteller unmittelbar gegen den Inhaber zu" proven
    | .onlyAbsentVoluntaryRelease established => .all [
      fact defenceSource "Der Einwand bezieht sich allein auf fehlenden Willen bei Inverkehrgabe" established,
      if (c.binds b asOf).established then .bottom
      else gap defenceSource "Für einen Einwand gegen die Wirksamkeit ist bei offener Begebungsakte ein eigener rechtlicher Grund festzustellen"]
    | .outsideTheseBases classification =>
      fact defenceSource "Der Einwand fällt nach der konkreten Prüfung in einen gesetzlich zugelassenen Bereich"
        (absentEvidence classification)
    | .unknown => gap defenceSource "Gesetzlich zulässiger Grund der konkret geltend gemachten Einwendung"
    | .disputed => fact defenceSource "Rechtliche Zuordnung der Einwendung ist streitig" .disputed
  .all [
    .check "Behauptete Ausstellung für den bezeichneten Aussteller der Schuldverschreibung ist zeitlich zugeordnet"
      (b.key.identified && !b.signedAt.name.isEmpty && b.signedAt.atTime ≤ asOf),
    holder.actual b asOf defenceSource,branch]

inductive HandoverKind where
  | actual | tender
  deriving BEq, Repr

structure Redelivery where
  key : Key
  deliveredFrom : Holding
  receiver : String
  act : Occurrence
  kind : HandoverKind
  actualHandoverOrProperConcurrentOffer : Evidence := .unknown
  legallyRelatesToRedemption : Evidence := .unknown
  remainsAssignedToThisDemandAtAssessment : Evidence := .unknown
  afterCirculationIfAtSameTime : Evidence := .unknown
  deriving Repr

def Redelivery.base (r : Redelivery) (b : Instrument) (c : Circulation) (asOf : Tick) (source : String) : Guard :=
  if r.key != b.key || r.receiver != b.key.issuer then
    gap source "Überlassung der genau bezeichneten Schuldverschreibung durch ihren Inhaber an ihren Aussteller"
  else .all [
    c.binds b asOf,
    r.act.observed asOf "Tatsächliche Rückgabe oder rechtlich erhebliches Zug-um-Zug-Angebot" [source],
    followedBy c.act r.act r.afterCirculationIfAtSameTime source,
    r.deliveredFrom.actual b r.act.atTime source,
    fact source "Vorgang betrifft den Einlösungsbezug der konkret bezeichneten Schuldverschreibung"
      r.legallyRelatesToRedemption,
    fact source "Original wurde in diesem Vorgang tatsächlich übergeben oder zur Einlösung gleichzeitig angeboten"
      r.actualHandoverOrProperConcurrentOffer]

def Redelivery.claimAgainstSurrender (r : Redelivery) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard := .all [
  r.base b c asOf againstSurrenderSource,b.due asOf againstSurrenderSource,
  fact againstSurrenderSource "Der Inhaber war bei der Rückgabe oder beim Angebot zur Verfügung über die Urkunde berechtigt"
    r.deliveredFrom.authorizedToDispose,
  fact againstSurrenderSource "Die tatsächliche Aushändigung oder ihr Zug-um-Zug-Angebot gilt zum Prüfzeitpunkt für diese Leistung"
    r.remainsAssignedToThisDemandAtAssessment]

def Redelivery.issuerAcquiresOwnership (r : Redelivery) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard := .all [
  r.base b c asOf issuerOwnershipSource,
  .check "Dieses Ereignis war die tatsächliche Aushändigung, nicht nur ein Angebot" (r.kind == .actual)]

def Redelivery.acquiresDespiteLackOfDisposal (r : Redelivery) (b : Instrument) (c : Circulation)
    (asOf : Tick) : Guard := .all [
  r.issuerAcquiresOwnership b c asOf,
  .deny (fact issuerOwnershipSource "Der tatsächlich übergebende Inhaber war zur Verfügung über die Urkunde berechtigt"
    r.deliveredFrom.authorizedToDispose)]

end GermanLegalLean.BGB.BearerDebtPerformance
