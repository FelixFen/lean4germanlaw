import GermanLegalLean.Statutes.BGB.HomeBrokerAgreements

namespace GermanLegalLean.BGB.HomeBrokerCostSharing

open HomeBrokerAgreements
open BrokerFees (fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev ownShareSource := "bgb.656d.1.1.undertaking-requires-retained-original-obligation-at-least-as-high"
abbrev dueSource := "bgb.656d.1.2.payment-and-proof-are-required-for-maturity"
abbrev copiedSource := "bgb.656d.2.1.corresponding-remission-effect-and-mandatory-protection"

inductive Recipient where
  | originalCustomer | broker
  deriving Repr

def Recipient.person (recipient : Recipient) (side : Side) (p : Purchase) : String :=
  match recipient with
  | .originalCustomer => side.person p.key
  | .broker => p.key.broker

structure CostSharing where
  transaction : PurchaseKey
  original : Contract
  obligation : String
  signature : Occurrence
  transition : Transition
  recipient : Recipient
  onlyOriginalSideContracted : Evidence := .unknown
  actualUndertakingByOtherSide : Evidence := .unknown
  otherSideAmountCents : Datum Nat := .unknown
  originalOwnAmountCents : Datum Nat := .unknown
  retainedAmountLegallyEstablished : Evidence := .unknown
  deriving Repr

def CostSharing.linked (c : CostSharing) (p : Purchase) (asOf : Tick) (source : String) : Guard := .all [
  p.consumerScope asOf source,c.original.bound p asOf source,c.original.textForm p asOf,
  c.transition.current c.obligation asOf source,
  .check "Übernahmeabrede und alleiniger Maklerauftrag sind demselben Kauf zugeordnet"
    (c.transaction == p.key && !c.obligation.isEmpty && c.obligation != c.original.id),
  c.signature.observed asOf "Vereinbarung mit der anderen Partei" [source],
  fact source "Nur die bezeichnete Partei hat für diesen Kauf einen Maklervertrag abgeschlossen" c.onlyOriginalSideContracted,
  fact source "Die andere Partei verpflichtet sich in genau dieser Abrede zur Zahlung oder Erstattung"
    c.actualUndertakingByOtherSide]

def CostSharing.wouldBeEffective (c : CostSharing) (p : Purchase) (asOf : Tick) : Guard :=
  let (feeAgreed,gross) := match c.original.terms with
    | .paid _ basis _ => c.original.terms.paidOn basis ownShareSource
    | .free .yes =>
      if c.retainedAmountLegallyEstablished == .yes && c.originalOwnAmountCents.value?.any (0 < ·) then
        (fact ownShareSource "Festgestellte Unentgeltlichkeit und behauptete positive Eigenpflicht widersprechen einander" .disputed,none)
      else (.bottom,none)
    | .disputed => (fact ownShareSource "Ursprüngliche Maklervergütung ist streitig" .disputed,none)
    | _ => (gap ownShareSource "Positives Lohnversprechen auf Grundlage des alleinigen Maklerauftrags",none)
  .all [c.linked p asOf ownShareSource,feeAgreed,
    fact ownShareSource "Der dem ursprünglichen Auftraggeber verbleibende geschuldete Eigenteil ist für genau diese Abrede rechtlich bestimmt"
      c.retainedAmountLegallyEstablished,
    c.originalOwnAmountCents.checked "Verbleibender Eigenteil des Auftraggebers in Cent" [ownShareSource] (fun own =>
      c.otherSideAmountCents.checked "Der anderen Partei auferlegter Betrag in Cent" [ownShareSource] (fun transfer =>
        match gross with
        | some total =>
          .check "Der Auftraggeber bleibt mindestens in Höhe des der anderen Seite auferlegten Betrags verpflichtet"
            (0 < transfer && transfer ≤ own && own ≤ total)
        | none => gap ownShareSource "Belegter ursprünglicher Gesamtbetrag für dieselbe Vergütung"))]

structure Fulfilment where
  transaction : PurchaseKey
  originalMandate : String
  paidBy : String
  collectedBy : String
  payment : Occurrence
  paidCents : Datum Nat := .unknown
  outstandingAtPaymentCents : Datum Nat := .unknown
  establishedBalanceAfterAnyRelevantRemission : Evidence := .unknown
  entitledRecipientOfTheSpecificPayment : Evidence := .unknown
  paymentActuallyDischargesTheOriginalFee : Evidence := .unknown
  paymentAfterPurchaseIfAtSameTime : Evidence := .unknown
  deriving Repr

def Fulfilment.satisfiesOriginal (f : Fulfilment) (c : CostSharing) (p : Purchase) (asOf : Tick) : Guard :=
  if f.transaction != p.key || f.originalMandate != c.original.id || f.paidBy != c.original.side.person p.key then
    gap dueSource "Erfüllung der ursprünglichen Maklerlohnforderung durch die konkrete Partei"
  else .all [
    .check "Empfänger der Zahlung ist bezeichnet" !f.collectedBy.isEmpty,
    f.payment.observed asOf "Tatsächlicher Zahlungsvorgang auf die bezeichnete Forderung" [dueSource],
    (if f.payment.atTime < p.conclusion.atTime then
      gap dueSource "Gesonderte Rechtsgrundlage einer vor dem Erfolgskauf geleisteten Vorauszahlung"
     else ordered p.conclusion f.payment f.paymentAfterPurchaseIfAtSameTime dueSource),
    .check "Belegte Erfüllung liegt zeitlich nach Begründung des konkreten Maklerverhältnisses"
      (c.original.engagement.atTime ≤ f.payment.atTime),
    fact dueSource "Dieser Empfänger konnte genau diese Leistung mit rechtlicher Wirkung entgegennehmen"
      f.entitledRecipientOfTheSpecificPayment,
    fact dueSource "Die tatsächlich maßgebliche Lohnschuld nach einschlägigen Erlassen ist festgestellt"
      f.establishedBalanceAfterAnyRelevantRemission,
    fact dueSource "Der zugeordnete Zahlungsvorgang erfüllt die konkrete ursprüngliche Verpflichtung"
      f.paymentActuallyDischargesTheOriginalFee,
    f.outstandingAtPaymentCents.checked "Vor Zahlung geschuldeter Maklerlohn in Cent" [dueSource] (fun amount =>
      f.paidCents.checked "Der erfüllende Zahlung zugeordneter Betrag in Cent" [dueSource] (fun paid =>
        .check "Der Zahlungsvorgang deckt am Prüfpunkt den geschuldeten positiven Lohn" (0 < amount && amount ≤ paid)))]

structure EvidenceOfPayment where
  transaction : PurchaseKey
  originalMandate : String
  paymentName : String
  presentedBy : String
  receivedBy : String
  presentation : Occurrence
  provesTheExactFulfilment : Evidence := .unknown
  presentedAfterPaymentIfAtSameTime : Evidence := .unknown
  deriving Repr

def EvidenceOfPayment.proves (e : EvidenceOfPayment) (f : Fulfilment) (c : CostSharing) (p : Purchase)
    (asOf : Tick) : Guard :=
  if e.transaction != p.key || e.originalMandate != c.original.id || e.paymentName != f.payment.name ||
     e.receivedBy != c.original.side.other.person p.key then
    gap dueSource "Nachweis genau dieser Zahlung für die andere Partei im selben Kauf"
  else .all [
    .check "Den Nachweis erbringt der Makler oder seine ursprünglich beauftragende Partei"
      (e.presentedBy == p.key.broker || e.presentedBy == c.original.side.person p.key),
    e.presentation.observed asOf "Erbrachter Zahlungsnachweis" [dueSource],
    ordered f.payment e.presentation e.presentedAfterPaymentIfAtSameTime dueSource,
    fact dueSource "Der tatsächlich erbrachte Nachweis belegt die Erfüllung genau dieser Verpflichtung"
      e.provesTheExactFulfilment]

inductive PaymentFile where
  | payment (observed : Fulfilment) (proof : Option EvidenceOfPayment)
  | unpaid (confirmedAbsenceThroughReview : Evidence)
  | unknown | disputed
  deriving Repr

def CostSharing.maturity (c : CostSharing) (p : Purchase) (asOf : Tick) (history : PaymentFile) : Guard × Option Tick :=
  let (settled,earliest) := match history with
    | .payment f (some evidence) =>
      (.all [f.satisfiesOriginal c p asOf,evidence.proves f c p asOf],
        some (max p.conclusion.atTime (max c.signature.atTime evidence.presentation.atTime)))
    | .payment f none => (.all [f.satisfiesOriginal c p asOf,gap dueSource "Von der ursprünglichen Partei oder dem Makler erbrachter Nachweis"],none)
    | .unpaid confirmation =>
      (fact dueSource "Die geschuldete ursprüngliche Zahlung liegt bei vollständig erhobener Akte vor"
        (absentEvidence confirmation),none)
    | .unknown => (gap dueSource "Erfüllung der ursprünglichen Schuld und zutreffender Zahlungsnachweis",none)
    | .disputed => (fact dueSource "Ursprüngliche Zahlung oder Nachweis ist streitig" .disputed,none)
  let g := Guard.all [c.wouldBeEffective p asOf,settled]
  (g,if g.established then earliest else none)

def CostSharing.linkedRemission (c : CostSharing) (p : Purchase) (asOf : Tick) (r : Remission)
    (original other : FeeReference) : Guard × Option Nat :=
  let (checked,amount) := r.assess p original other (c.original.side.person p.key) c.original.id
    (c.recipient.person c.original.side p) (c.original.side.other.person p.key) c.obligation copiedSource asOf
  let g := Guard.all [c.wouldBeEffective p asOf,checked,
    (if r.granted.name == c.original.engagement.name || r.granted.name == c.signature.name || r.granted.name == p.conclusion.name then
      fact copiedSource "Erlass und eine andere bezeichnete rechtliche Handlung teilen dieselbe Ereigniskennung" .disputed
     else .top),
    .check "Für eine Verringerung des bestehenden Anspruchs sind beide Vereinbarungen bis zum Erlass belegt"
      (c.original.engagement.atTime ≤ r.granted.atTime && c.signature.atTime ≤ r.granted.atTime)]
  (g,if g.established then amount else none)

def CostSharing.maturityAfterRemission (c : CostSharing) (p : Purchase) (asOf : Tick) (r : Remission)
    (original other : FeeReference) (f : Fulfilment) (proof : EvidenceOfPayment)
    (remissionBeforePaymentIfAtSameTime : Evidence := .unknown) : Guard × Option Tick :=
  let (credited,otherRemaining) := c.linkedRemission p asOf r original other
  let (due,dueAt) := c.maturity p asOf (.payment f (some proof))
  let legalBalance := do
    let before ← original.currentUnpaidCents.value?
    let forgiven ← r.forgivenCents.value?
    return before - forgiven
  let g := Guard.all [credited,due,ordered r.granted f.payment remissionBeforePaymentIfAtSameTime copiedSource,
    match legalBalance,otherRemaining,f.outstandingAtPaymentCents.value? with
    | some revised, some remaining, some assessed =>
      if revised != assessed then
        fact copiedSource "Erfüllungsakte und belegter Erlass führen zu verschiedenen Beträgen für dieselbe Ursprungsschuld" .disputed
      else .check "Die andere Partei hat nach dem Erlass noch einen positiven Zahlbetrag" (0 < remaining)
    | _,_,_ => gap copiedSource "Auswirkung des Erlasses auf Zahlung und fortbestehende Schuld beider Parteien"]
  (g,if g.established then dueAt else none)

def CostSharing.protectsRemission (c : CostSharing) (p : Purchase) (asOf : Tick) (clause : NoRemissionClause) : Guard :=
  .all [c.linked p asOf copiedSource,clause.prohibited p c.obligation asOf copiedSource]

end GermanLegalLean.BGB.HomeBrokerCostSharing
