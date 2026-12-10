import GermanLegalLean.Statutes.BGB.PaymentAuthorizedRefund

namespace GermanLegalLean.BGB.PaymentAuthorizedRefundHandling

open PaymentAuthorizedRefund
open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentTransferAmounts (ComponentReference)
open PaymentOrderAccess (Calendar lastMoment before)
open AvoidanceGrounds (Moment)
open Deadlines (Date Holidays)
open Obligations (Datum)

inductive AssertionBasis where
  | conditional | sepa | both | unknown | disputed
  deriving Repr

structure Request where
  subject : ComponentReference
  id : String
  requester : String
  provider : String
  reached : DatedEvent
  legallyAssertedRefundOfThisConcreteCharge : Evidence := .unknown
  afterChargeAtSharedMark : Evidence := .unknown
  consideredBasis : AssertionBasis := .unknown
  deriving Repr

def Request.bound (r : Request) (a : Charge) (c : PaymentTransferContext.Context) (source : String) : Guard := .all [
  a.bound c source,r.subject.matches c source,
  .check "Erstattungsverlangen betrifft genau diesen belasteten Zahlungsbetrag und erreicht den eigenen Zahlungsdienstleister des Zahlers"
    (!r.id.isEmpty && r.requester == c.order.payment.payer && r.provider == c.order.context.scope.serviceProvider),
  r.reached.observed c.order.context.contract.asOf "Erstattungsverlangen ging dem eigenen Zahlungsdienstleister tatsächlich zu" source,
  chronology source [c.order.order.issued,a.performed.event,a.charged.event,r.reached.event],
  ordered a.charged.event r.reached.event r.afterChargeAtSharedMark
    "Bereits eingetretene konkrete Belastung ist Gegenstand des tatsächlich zugegangenen Erstattungsverlangens" source,
  fact source "Der Zahler macht seinen Anspruch für genau diese Zahlung in rechtlich zugeordneter Weise geltend"
    r.legallyAssertedRefundOfThisConcreteCharge]

inductive EndAdjustment where
  | workdayRule (place : String) (holidays : Holidays)
  | legallyNoPostponement (noAdjustmentAppliesHere : Evidence)
  | unknown | disputed
  deriving Repr

structure AssertionPeriod where
  subject : ComponentReference
  rules : ScopeReview
  adjustment : EndAdjustment
  deriving Repr

def AssertionPeriod.withRaw (f : AssertionPeriod) (a : Charge) (c : PaymentTransferContext.Context)
    (next : Date → Date → Guard) : Guard := .all [
  f.subject.matches c assertionSource,f.rules.applies .assertion c a assertionSource,
  a.charged.localTime.checked "Datum der tatsächlichen Belastung des betreffenden Zahlungsbetrags" [assertionSource] fun chargeDay =>
    match Deadlines.periodEnd chargeDay.day .event (.weeks 8) with
    | .ok ends => next chargeDay.day ends.lastDay
    | .error _ => gap assertionSource "Kalendarische Achtwochenfrist zu genau dieser Belastung"]

private def AssertionPeriod.withFinal (f : AssertionPeriod) (start rawEnd : Date) (next : Date → Guard) : Guard :=
  match f.adjustment with
  | .workdayRule place holidays =>
    match (Deadlines.evaluate .statute (.period start .event (.weeks 8) (.declaration (some place))) holidays).lastDay? with
    | none => gap assertionSource "Letzter Tag der Geltendmachung mit dem für § 193 erforderlichen lokalen Kalendertatbestand"
    | some date => next date
  | .legallyNoPostponement confirmed => .all [
    fact assertionSource "Der gewöhnliche letzte Kalendertag ist für diesen Fall rechtlich ohne Verschiebung maßgeblich" confirmed,
    next rawEnd]
  | .unknown => gap assertionSource "Mögliche Verschiebung der gesetzlichen Erklärungsfrist nach § 193"
  | .disputed => fact assertionSource "Maßgebliche Verschiebung des Endes für das Erstattungsverlangen ist streitig" .disputed

def AssertionPeriod.timely (f : AssertionPeriod) (a : Charge) (c : PaymentTransferContext.Context) (r : Request) : Guard := .all [
  r.bound a c assertionSource,
  f.withRaw a c fun starting ordinaryEnding =>
    r.reached.localTime.checked "Tag der fristwahrenden Geltendmachung beim Zahlerdienstleister" [assertionSource] fun reached =>
      if reached.noLaterThan (lastMoment ordinaryEnding) then
        fact assertionSource "Geltendmachung liegt spätestens am Ablauf des normalen letzten Kalendertags der Achtwochenfrist" .yes
      else f.withFinal starting ordinaryEnding fun ending =>
        .check "Zugang des Erstattungsverlangens liegt vor dem gegebenenfalls verschobenen gesetzlichen Fristablauf"
          (reached.noLaterThan (lastMoment ending))]

def AssertionPeriod.expiredWithoutAssertion (f : AssertionPeriod) (a : Charge) (c : PaymentTransferContext.Context)
    (claim : Datum (Option Request)) (recordsCompleteForThisRefund : Evidence) : Guard := .all [
  a.bound c assertionSource,
  f.withRaw a c fun starting ordinaryEnding => f.withFinal starting ordinaryEnding fun ending => .all [
    .check "Die gesamte konkrete Achtwochenfrist ist bei der Prüfung bereits abgelaufen"
      (before (lastMoment ending) c.order.context.evaluated),
    fact assertionSource "Betreffende Akte verzeichnet alle fristrelevanten Geltendmachungen zu genau dieser Belastung"
      recordsCompleteForThisRefund,
    claim.checked "Ob ein konkretes Erstattungsverlangen für diese Zahlung gestellt wurde" [assertionSource] fun
      | none => .top
      | some r => .all [r.bound a c assertionSource,.deny (f.timely a c r)]]]

def refundOwed (g : Rights) (a : Charge) (c : PaymentTransferContext.Context) (f : AssertionPeriod) (r : Request)
    (next : Nat → Guard) : Guard := .all [
  g.eitherBasis a c,f.timely a c r,
  a.chargedAmountMinorUnits.checked "Vollständiger tatsächlich belasteter Zahlungsbetrag" [conditionalSource] fun size =>
    .all [.check "Positiver Zahlungsbetrag des konkreten Vorgangs ist belegt" (0 < size),next size]]

structure ResponsePeriod where
  subject : ComponentReference
  rules : ScopeReview
  calendar : Calendar
  deriving Repr

def ResponsePeriod.withDeadline (p : ResponsePeriod) (a : Charge) (c : PaymentTransferContext.Context)
    (r : Request) (next : Moment → Guard) : Guard := .all [
  r.bound a c responseSource,p.subject.matches c responseSource,
  p.rules.applies .response c a responseSource,p.calendar.bound c.order r.provider responseSource,
  r.reached.localTime.checked "Rechtlich maßgeblicher Zugang des Erstattungsverlangens beim verpflichteten Zahlungsdienstleister"
    [responseSource] fun reached =>
      p.calendar.withBusinessDay .forward reached.day 10 responseSource (next ∘ lastMoment)]

structure ProviderDemand where
  subject : ComponentReference
  request : String
  provider : String
  addressedTo : String
  reached : DatedEvent
  asksForConditionalElementsOfThisRefund : Evidence := .unknown
  demandAfterRequestAtSharedMark : Evidence := .unknown
  deriving Repr

def ProviderDemand.proofOwedForBasisOne (d : ProviderDemand) (a : Charge) (c : PaymentTransferContext.Context)
    (g : Rights) (r : Request) : Guard := .all [
  r.bound a c payerProofSource,d.subject.matches c payerProofSource,
  g.conditionalRules.applies .conditional c a payerProofSource,
  (match r.consideredBasis with
   | .conditional | .both => fact payerProofSource "Der Zahler hat die Erstattung aus dem bedingten Anspruchsgrund mit geltend gemacht" .yes
   | .sepa => fact payerProofSource "Für dieses allein bedingungslose SEPA-Verlangen wurde auch der bedingte Anspruch geltend gemacht" .no
   | .unknown => gap payerProofSource "Ob der Zahler die Erstattung mit dem bedingten materiellen Anspruchsgrund geltend macht"
   | .disputed => fact payerProofSource "Behaupteter Anspruchsgrund der konkreten Erstattung ist streitig" .disputed),
  .check "Beweisverlangen stammt vom konkret zuständigen Zahlungsdienstleister und erreicht den anspruchstellenden Zahler"
    (d.request == r.id && d.provider == r.provider && d.addressedTo == r.requester),
  d.reached.observed c.order.context.contract.asOf "Rechtlich zugeordnetes konkretes Verlangen nach Nachweisen ist tatsächlich zugegangen" payerProofSource,
  chronology payerProofSource [a.charged.event,r.reached.event,d.reached.event],
  ordered r.reached.event d.reached.event d.demandAfterRequestAtSharedMark
    "Nachweisverlangen betrifft das bereits geltend gemachte konkrete Erstattungsersuchen" payerProofSource,
  fact payerProofSource "Dienstleister verlangt gerade die Nachweise über fehlende Betragsangabe und unvorhersehbare Überschreitung"
    d.asksForConditionalElementsOfThisRefund]

structure PayerProof where
  subject : ComponentReference
  request : String
  demand : String
  providedBy : String
  reached : DatedEvent
  proofOfMissingExactAmount : Evidence := .unknown
  proofOfExcessAmount : Evidence := .unknown
  filedAfterDemandAtSharedMark : Evidence := .unknown
  deriving Repr

def PayerProof.provided (proof : PayerProof) (d : ProviderDemand) (a : Charge) (c : PaymentTransferContext.Context)
    (g : Rights) (r : Request) : Guard := .all [
  d.proofOwedForBasisOne a c g r,proof.subject.matches c payerProofSource,
  .check "Nachweise stammen vom richtigen Zahler und gehören zu genau der ihm zugegangenen Nachweisforderung"
    (proof.request == r.id && proof.providedBy == r.requester && proof.demand == d.reached.event.name),
  proof.reached.observed c.order.context.contract.asOf "Konkrete Nachweise sind dem verantwortlichen Anbieter tatsächlich zugegangen" payerProofSource,
  chronology payerProofSource [r.reached.event,d.reached.event,proof.reached.event],
  ordered d.reached.event proof.reached.event proof.filedAfterDemandAtSharedMark
    "Zeitliche Zuordnung der Nachweisvorlage zu dem konkreten Nachweisverlangen ist belegt" payerProofSource,
  fact payerProofSource "Unterlagen beweisen individuell die fehlende genaue Betragsangabe" proof.proofOfMissingExactAmount,
  fact payerProofSource "Unterlagen beweisen individuell die einschlägige Überschreitung des erwartbaren Betrags" proof.proofOfExcessAmount]

structure PaymentBack where
  subject : ComponentReference
  request : String
  provider : String
  beneficiary : String
  performed : DatedEvent
  paidMinorUnits : Datum Nat
  effectivelySettlesThisParticularRefund : Evidence := .unknown
  sameLegalMonetaryBasis : Evidence := .unknown
  afterReceiptAtSharedMark : Evidence := .unknown
  deriving Repr

def PaymentBack.bound (p : PaymentBack) (a : Charge) (c : PaymentTransferContext.Context) (q : Request) : Guard := .all [
  p.subject.matches c responseSource,
  .check "Rückerstattung stammt vom verantwortlichen Anbieter und erfüllt das konkrete Erstattungsersuchen des Zahlers"
    (p.request == q.id && p.provider == q.provider && p.beneficiary == q.requester),
  p.performed.observed c.order.context.contract.asOf "Zuständiger Anbieter erstattete in diesem Fall tatsächlich den bezeichneten Betrag" responseSource,
  chronology responseSource [a.performed.event,a.charged.event,q.reached.event,p.performed.event],
  ordered q.reached.event p.performed.event p.afterReceiptAtSharedMark
    "Konkrete Erstattung folgt auf den rechtlich zugeordneten Eingang des Erstattungsverlangens" responseSource,
  fact responseSource "Diese Zahlung wird dem exakt zugeordneten Erstattungsanspruch des Zahlers rechtlich gutgebracht"
    p.effectivelySettlesThisParticularRefund]

def PaymentBack.timelyFulfilled (p : PaymentBack) (a : Charge) (c : PaymentTransferContext.Context)
    (q : Request) (period : ResponsePeriod) : Guard :=
  period.withDeadline a c q fun ending => .all [
    p.bound a c q,
    p.performed.localTime.checked "Zeitpunkt der tatsächlich beim Zahler angekommenen Rückzahlung" [responseSource] fun performed =>
      .check "Vollständige Erstattung ist spätestens bis zum Ende des zehnten Geschäftstags erfolgt" (performed.noLaterThan ending),
    let comparable := fact responseSource "Zahlungsbetrag und Erstattung sind auf derselben maßgeblichen Währungsbasis bestimmt" p.sameLegalMonetaryBasis
    if !comparable.established then comparable else .all [
      comparable,a.chargedAmountMinorUnits.checked "Vollständiger belasteter Zahlungsbetrag desselben Vorgangs" [responseSource] fun amount =>
        p.paidMinorUnits.checked "Tatsächlich an den Zahler erstatteter Betrag" [responseSource] fun paid =>
          .check "Der vollständige positive ursprüngliche Zahlungsbetrag wurde tatsächlich erstattet" (amount > 0 && paid == amount)]]

structure AccountCredit where
  subject : ComponentReference
  request : String
  account : String
  booked : DatedEvent
  valueDate : Datum Date
  actualRestorationOfTheRefundedPaymentOnThisAccount : Evidence := .unknown
  beforeCreditAtSharedMark : Evidence := .unknown
  deriving Repr

def AccountCredit.correctlyValueDated (v : AccountCredit) (a : Charge) (c : PaymentTransferContext.Context)
    (q : Request) (g : Rights) (f : AssertionPeriod) (calendar : Calendar) : Guard := .all [
  g.conditional a c,f.timely a c q,v.subject.matches c valueDateSource,
  calendar.bound c.order q.provider valueDateSource,
  a.affectedAccount.checked "Betroffenes tatsächlich belastetes Zahlungskonto des Zahlers" [valueDateSource] fun
    | none => .bottom
    | some account => .all [
      account.belongs c.order.context.scope valueDateSource,
      .check "Gutschrift betrifft das exakt betroffene Zahlungskonto und konkrete Begehren" (v.account == account.id && v.request == q.id),
      v.booked.observed c.order.context.contract.asOf "Vorgesehene Gutschrift auf dem zuvor belasteten Zahlungskonto erfolgte tatsächlich"
        valueDateSource,
      chronology valueDateSource [a.charged.event,q.reached.event,v.booked.event],
      ordered q.reached.event v.booked.event v.beforeCreditAtSharedMark
        "Gutschrift betrifft die zuvor geltend gemachte Erstattung des konkret belasteten Zahlungsbetrages" valueDateSource,
      fact valueDateSource "Der Gutschriftsvorgang und sein Wertstellungsdatum betreffen genau die Erstattung der bezeichneten Zahlung"
        v.actualRestorationOfTheRefundedPaymentOnThisAccount,
      a.charged.localTime.checked "Maßgeblicher Geschäftstag der tatsächlichen früheren Belastung" [valueDateSource] fun charged =>
        if calendar.status charged.day == .no then
          gap valueDateSource "Wertstellung bei Zahlungskontobelastung außerhalb eines festgestellten Geschäftstags braucht einen rechtlichen Bezugsbefund"
        else .all [calendar.businessDay charged.day,
          v.valueDate.checked "Tatsächlich für Zinsen maßgebliche Wertstellung der Gutschrift" [valueDateSource] fun value =>
            .check "Wertstellung liegt spätestens beim Geschäftstag der Belastung" (compare value charged.day != .gt)]]]

structure RefusalLetter where
  subject : ComponentReference
  request : String
  provider : String
  recipient : String
  reached : DatedEvent
  relevantGroundsActuallyCommunicated : Evidence := .unknown
  actualComplaintInformationUnderZag : Evidence := .unknown
  actualArbitrationInformationUnderUklag : Evidence := .unknown
  actualRefusalOfPreciselyThisRequest : Evidence := .unknown
  afterRequestAtSharedMark : Evidence := .unknown
  deriving Repr

def RefusalLetter.bound (r : RefusalLetter) (a : Charge) (c : PaymentTransferContext.Context) (q : Request) : Guard := .all [
  q.bound a c responseSource,r.subject.matches c responseSource,
  .check "Ablehnung betrifft das genaue Erstattungsverlangen desselben Zahlers gegen seinen Verpflichteten"
    (r.request == q.id && r.provider == q.provider && r.recipient == q.requester),
  r.reached.observed c.order.context.contract.asOf "Konkrete Erstattungsablehnung ging dem Zahler tatsächlich zu" responseSource,
  chronology responseSource [a.charged.event,q.reached.event,r.reached.event],
  ordered q.reached.event r.reached.event r.afterRequestAtSharedMark
    "Geprüfte konkrete Ablehnung erfolgt nach Zugang des Erstattungsverlangens" responseSource,
  fact responseSource "Diese Erklärung lehnt gerade die konkret geltend gemachte Erstattung ab"
    r.actualRefusalOfPreciselyThisRequest]

def RefusalLetter.guidanceOwed (r : RefusalLetter) (a : Charge) (c : PaymentTransferContext.Context)
    (q : Request) (p : ResponsePeriod) : Guard := .all [
  r.bound a c q,p.rules.applies .response c a complaintSource]

def RefusalLetter.guidanceProvided (r : RefusalLetter) (a : Charge) (c : PaymentTransferContext.Context)
    (q : Request) (p : ResponsePeriod) : Guard := .all [
  r.guidanceOwed a c q p,
  fact complaintSource "Konkrete Ablehnung enthält die rechtlich erforderlichen Hinweise auf Beschwerdemöglichkeiten nach §§ 60 bis 62 ZAG"
    r.actualComplaintInformationUnderZag,
  fact complaintSource "Die Möglichkeit einer Schlichtungsstelle nach § 14 UKlaG wurde rechtlich zutreffend und tatsächlich mitgeteilt"
    r.actualArbitrationInformationUnderUklag]

def RefusalLetter.reasonsInTime (r : RefusalLetter) (a : Charge) (c : PaymentTransferContext.Context)
    (q : Request) (p : ResponsePeriod) : Guard :=
  p.withDeadline a c q fun deadline => .all [
    r.bound a c q,
    fact responseSource "Mitteilung enthält die tatsächlich einschlägigen Gründe dieser Erstattungsablehnung" r.relevantGroundsActuallyCommunicated,
    r.reached.localTime.checked "Zeitpunkt der dem Zahler tatsächlich zugegangenen Ablehnungsgründe" [responseSource] fun atTime =>
      .check "Ablehnungsgründe werden spätestens am Ablauf des zehnten Geschäftstags nach Zugang mitgeteilt"
        (atTime.noLaterThan deadline)]

def sepaRefusalForbidden (g : Rights) (a : Charge) (c : PaymentTransferContext.Context)
    (f : AssertionPeriod) (r : Request) (p : ResponsePeriod) : Guard := .all [
  g.unconditionalSepa a c,f.timely a c r,p.rules.applies .response c a sepaNoRefusalSource]

end GermanLegalLean.BGB.PaymentAuthorizedRefundHandling
