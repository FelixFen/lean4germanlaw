import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleProcedure

namespace GermanLegalLean.BGB.OrdinaryPledgeSaleCompletion

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open PledgeIncidentsAndCare (PledgeKey)
open OrdinaryPledgeSaleProcedure (ProposedSale PublicAuctionPlan)

abbrev immediateTermSource := "bgb.1238.1.1.sale-must-provide-for-immediate-purchase-price-payment"
abbrev forfeitureTermSource := "bgb.1238.1.1.sale-must-provide-for-loss-of-rights-on-nonpayment"
abbrev missingTermsReceiptSource := "bgb.1238.2.1.purchase-price-deemed-received-if-terms-omitted"
abbrev buyerRightsSource := "bgb.1238.2.1.existing-claims-against-successful-bidder-unaffected"
abbrev noInvocationSource := "bgb.1238.2.2.same-effects-without-payment-and-timely-exercise-of-forfeiture"
abbrev creditorBidsSource := "bgb.1239.1.1.pledgee-may-bid"
abbrev ownerBidsSource := "bgb.1239.1.1.owner-may-bid"
abbrev creditorAwardSource := "bgb.1239.1.2.purchase-price-deemed-received-when-pledgee-wins"
abbrev ownerBidRejectionSource := "bgb.1239.2.1.owner-bid-may-be-rejected-without-available-amount"
abbrev debtorBidRejectionSource := "bgb.1239.2.2.same-for-debtor-bid-where-someone-elses-thing-is-pledged"
abbrev metalFloorSource := "bgb.1240.1.1.gold-or-silver-must-not-be-awarded-below-metal-value"
abbrev noSufficientBidSource := "bgb.1240.2.1.free-hand-sale-if-no-sufficient-bid"
abbrev sellerQualifiedSource := "bgb.1240.2.1.free-hand-seller-authorized-for-public-auction"
abbrev freeHandFloorSource := "bgb.1240.2.1.free-hand-price-at-least-gold-or-silver-value"
abbrev saleNoticeSource := "bgb.1241.1.pledgee-must-notify-owner-promptly-of-sale"
abbrev resultNoticeSource := "bgb.1241.1.owner-must-be-notified-of-sale-result"
abbrev excuseNoticeSource := "bgb.1241.1.impracticable-owner-notice-may-be-omitted"

private def premise (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def openPoint (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def ordered (x y : Observation) (rel : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (rel a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => openPoint label refs

private def strictlyBefore (x y : Observation) (tieOrder : Evidence) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b =>
    if same a b then premise (label ++ " bei gleichem Zeitstempel") tieOrder refs else .check label (before a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => openPoint label refs

private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then eventAt else none⟩

private def saleInScope (c : ProposedSale) (refs : List String) : Guard :=
  .all [c.authority.security.guard refs,
    .check "Der gewöhnliche Pfandverkauf ist konkret bezeichnet" !c.plan.isEmpty,
    ordered c.authority.security.atTime c.saleAt same "Rechtliche Pfandgläubigerstellung und Verwertung sind zeitlich zugeordnet" refs,
    premise "Die Regeln des gewöhnlichen Pfandverkaufs sind für diesen Vorgang einschlägig" c.statutoryOrdinaryProcedureApplies refs]

structure AuctionSession where
  plan : PublicAuctionPlan
  id : String
  opened : Observation
  closed : Observation := .unknown
  heldInFactForThisPledgeSale : Evidence := .unknown
  deriving Repr

def AuctionSession.observedClosure (a : AuctionSession) (c : ProposedSale) : Observation :=
  match a.closed with
  | .occurred close => if close.noLaterThan c.asOf then a.closed else .unknown
  | other => other

private def AuctionSession.scope (a : AuctionSession) (c : ProposedSale) (refs : List String) : Guard :=
  .all [saleInScope c refs,
    .check "Tatsächliche Versteigerung ist derselben Pfandsache und Verwertungsakte zugeordnet"
      (a.plan.pledge == c.key && a.plan.sale == c.plan && !a.id.isEmpty),
    a.opened.seen c.asOf "Festgestellter tatsächlicher Beginn der Versteigerung" refs,
    premise "Bezeichneter Termin ist die tatsächlich durchgeführte Versteigerung dieses Pfandes"
      a.heldInFactForThisPledgeSale refs]

private def AuctionSession.eventWithin (a : AuctionSession) (c : ProposedSale) (e : Observation) (label : String)
    (refs : List String) : Guard :=
  .all [a.scope c refs, e.seen c.asOf label refs,
    ordered a.opened e Moment.noLaterThan "Der Vorgang liegt beim oder nach dem tatsächlichen Beginn der Versteigerung" refs,
    match a.observedClosure c with
    | .occurred close => ordered e (.occurred close) Moment.noLaterThan "Der Vorgang liegt spätestens beim belegten Ende des Versteigerungstermins" refs
    | _ => .top]

private def AuctionSession.hasClosed (a : AuctionSession) (c : ProposedSale) (refs : List String) : Guard :=
  let observed := a.observedClosure c
  .all [a.scope c refs, observed.seen c.asOf "Schluss des bezeichneten Versteigerungstermins ist tatsächlich erreicht" refs,
    ordered a.opened observed Moment.noLaterThan "Tatsächlicher Schluss liegt beim oder nach Beginn dieses Termins" refs]

inductive ActualSaleMethod where
  | auction (session : AuctionSession)
  | freeHand | unknown | disputed
  deriving Repr

structure CompletedSale where
  context : ProposedSale
  purchase : String
  purchaser : String
  price : Money
  method : ActualSaleMethod
  completedAt : Observation
  actualPurchaseEstablishedForThisPledgeSale : Evidence := .unknown
  successfulBidderWasPledgeeAtAward : Evidence := .unknown
  deriving Repr

private def CompletedSale.auction (s : CompletedSale) : Option AuctionSession :=
  match s.method with | .auction a => some a | _ => none

def CompletedSale.creditor (s : CompletedSale) : String := s.context.authority.security.holder

private def CompletedSale.scope (s : CompletedSale) (refs : List String) : Guard :=
  .all [saleInScope s.context refs,
    .check "Kaufvorgang, Erwerber, Kaufpreis und dessen Einheit sind konkret festgestellt"
      (!s.purchase.isEmpty && !s.purchaser.isEmpty && s.price.positive),
    ordered s.completedAt s.context.saleAt same "Der tatsächliche Abschluss gehört zu der rechtlich geprüften Verwertung" refs,
    s.completedAt.seen s.context.asOf "Tatsächlich festgestellter Verkauf des Pfandes" refs,
    premise "Der konkrete Kaufvorgang ist als Verkauf dieser Pfandsache in der geprüften Verwertungsakte festgestellt"
      s.actualPurchaseEstablishedForThisPledgeSale refs,
    match s.method with
    | .auction a => a.eventWithin s.context s.completedAt "Tatsächlicher Zuschlag zu genau dieser Pfandsache und dem bezeichneten Ersteher" refs
    | .freeHand => .top
    | .unknown => openPoint "Verkauf durch Zuschlag oder freihändig" refs
    | .disputed => premise "Der rechtlich einschlägige Verkaufsweg ist streitig" .disputed refs]

structure SaleTerms where
  pledge : PledgeKey
  sale : String
  immediatePaymentRequired : Evidence := .unknown
  rightsForfeitedIfNotImmediatelyPaid : Evidence := .unknown
  deriving Repr

private def SaleTerms.paymentCondition (t : SaleTerms) (c : ProposedSale) : Guard :=
  let refs := [immediateTermSource]
  if t.pledge != c.key || t.sale != c.plan then openPoint "Sofortzahlungsklausel in den Bedingungen genau dieses Verkaufs" refs
  else premise "Verkaufsbedingungen verpflichten den Käufer zur sofortigen Entrichtung des Kaufpreises" t.immediatePaymentRequired refs

private def SaleTerms.forfeitureCondition (t : SaleTerms) (c : ProposedSale) : Guard :=
  let refs := [forfeitureTermSource]
  if t.pledge != c.key || t.sale != c.plan then openPoint "Rechtsverlustklausel in den Bedingungen genau dieses Verkaufs" refs
  else premise "Der Käufer soll bei ausbleibender sofortiger Zahlung nach den Bedingungen seiner Rechte verlustig gehen"
    t.rightsForfeitedIfNotImmediatelyPaid refs

private def SaleTerms.reservation (t : SaleTerms) (c : ProposedSale) : Guard :=
  .all [t.paymentCondition c, t.forfeitureCondition c]

def termRules (c : ProposedSale) (t : SaleTerms) : List (Branch String) :=
  let refs := [immediateTermSource, forfeitureTermSource]
  let scope := saleInScope c refs
  let atTime := tick c.saleAt
  [branch "1238-sale-must-include-both-payment-and-forfeiture-terms" refs c.plan
    "Für diesen Pfandverkauf sind Sofortzahlung des Kaufpreises und Rechtsverlust bei ausbleibender sofortiger Zahlung als Verkaufsbedingungen vorgesehen."
    scope atTime,
   branch "1238-concrete-terms-require-immediate-payment" [immediateTermSource] c.plan
    "Die konkret geprüfte Verkaufsbestimmung verpflichtet den Käufer zur sofortigen Zahlung des Kaufpreises."
    (.all [scope, t.paymentCondition c]) atTime,
   branch "1238-concrete-terms-set-forfeiture-on-nonpayment" [forfeitureTermSource] c.plan
    "Die konkret geprüfte Verkaufsbestimmung sieht den Rechtsverlust bei ausbleibender sofortiger Zahlung vor."
    (.all [scope, t.forfeitureCondition c]) atTime]

structure ActualReceipt where
  pledge : PledgeKey
  purchase : String
  purchaser : String
  recipient : String
  amount : Money
  received : Observation
  legallyCreditedToPledgeeForThisPrice : Evidence := .unknown
  deriving Repr

structure PaymentReview where
  pledge : PledgeKey
  purchase : String
  paidImmediatelyInFull : Evidence := .unknown
  actualReceipt : Option ActualReceipt := none
  deriving Repr

private def PaymentReview.immediate (p : PaymentReview) (s : CompletedSale) : Guard :=
  let refs := [immediateTermSource, noInvocationSource]
  if p.pledge != s.context.key || p.purchase != s.purchase then
    openPoint "Sofortzahlung für genau diesen Verkauf und Kaufpreis" refs
  else premise "Die rechtlich geschuldete sofortige Zahlung dieses Kaufpreises ist vollständig erfolgt" p.paidImmediatelyInFull refs

private def ActualReceipt.guard (r : ActualReceipt) (s : CompletedSale) (refs : List String) : Guard :=
  if r.pledge != s.context.key || r.purchase != s.purchase || r.purchaser != s.purchaser then
    openPoint "Tatsächlicher Zahlungsempfang aus dem konkret bezeichneten Kaufvertrag" refs
  else .all [.check "Der konkret erhaltene Gesamtbetrag stimmt mit dem festgestellten Kaufpreis überein"
        (!r.recipient.isEmpty && r.amount == s.price),
      r.received.seen s.context.asOf "Nachweis des tatsächlichen Empfangs dieses Kaufpreises" refs,
      premise "Der tatsächlich erhaltene Betrag ist als Kaufpreis für diese Verwertung dem Pfandgläubiger zugeordnet"
        r.legallyCreditedToPledgeeForThisPrice refs]

structure ForfeitureInvocation where
  pledge : PledgeKey
  auction : String
  purchase : String
  purchaser : String
  id : String
  effectiveAt : Observation
  legallyInvokesThisReservation : Evidence := .unknown
  provesTriggeringNonpaymentAtInvocation : Evidence := .unknown
  followsAwardAtSameMark : Evidence := .unknown
  precedesClosingAtSameMark : Evidence := .unknown
  deriving Repr

structure InvocationLedger where
  entries : List ForfeitureInvocation := []
  completeWindowForThisPurchase : Evidence := .unknown
  deriving Repr

structure AuctionRunningAtInvocation where
  pledge : PledgeKey
  auction : String
  purchase : String
  purchaser : String
  invocation : String
  observedAt : Observation
  auctionWasStillRunningWhenReservationWasExercised : Evidence := .unknown
  deriving Repr

private def ForfeitureInvocation.matches (v : ForfeitureInvocation) (s : CompletedSale) (a : AuctionSession) : Bool :=
  v.pledge == s.context.key && v.auction == a.id && v.purchase == s.purchase && v.purchaser == s.purchaser

private def ForfeitureInvocation.beforeClosing (v : ForfeitureInvocation) (s : CompletedSale) (a : AuctionSession)
    (running : List AuctionRunningAtInvocation) : Guard :=
  let refs := [noInvocationSource]
  let belongs (r : AuctionRunningAtInvocation) := r.pledge == s.context.key && r.auction == a.id &&
    r.purchase == s.purchase && r.purchaser == s.purchaser && r.invocation == v.id
  let documented := match running.filter belongs with
    | [] => openPoint "Ob der konkrete Versteigerungstermin bei Ausübung des Vorbehalts noch lief" refs
    | [r] =>
      let sameMark := ordered r.observedAt v.effectiveAt same "Der laufende Termin wird bei Ausübung des konkreten Vorbehalts beobachtet" refs
      if sameMark.established false then openPoint "Zustand des Termins genau bei Ausübung dieses Vorbehalts" refs
      else .all [sameMark, r.observedAt.seen s.context.asOf "Gesondert beobachteter Zustand desselben Versteigerungstermins" refs,
        premise "Derselbe Versteigerungstermin lief bei der konkreten Ausübung des Vorbehalts nach eigenständiger Prüfung noch"
          r.auctionWasStillRunningWhenReservationWasExercised refs]
    | _ => premise "Mehrfachakten zum Zustand desselben Termins bei dieser Erklärung sind abzugleichen" .disputed refs
  match a.observedClosure s.context with
  | .occurred close =>
    let ended := strictlyBefore v.effectiveAt (.occurred close) v.precedesClosingAtSameMark
      "Vorbehalt wird vor dem Schluss desselben Versteigerungstermins ausgeübt" refs
    if (ended.established false && documented.established) || (ended.established && documented.established false) then
      premise "Belegter Schluss und Ausübungsbeleg widersprechen sich zur Reihenfolge desselben Termins" .disputed refs
    else if ended.established || ended.established false then ended
    else if documented.established || documented.established false then documented
    else .any [ended, documented]
  | .disputed => .any [premise "Schluss des Versteigerungstermins ist streitig" .disputed refs, documented]
  | _ => documented

private def ForfeitureInvocation.guard (v : ForfeitureInvocation) (s : CompletedSale) (a : AuctionSession)
    (running : List AuctionRunningAtInvocation) : Guard :=
  let refs := [noInvocationSource]
  .all [.check "Gebrauch des konkreten Vorbehalts ist benannt" !v.id.isEmpty,
    v.effectiveAt.seen s.context.asOf "Rechtlich maßgebliche Ausübung des Vorbehalts" refs,
    strictlyBefore s.completedAt v.effectiveAt v.followsAwardAtSameMark "Vorbehalt wird nach dem konkreten Zuschlag ausgeübt" refs,
    v.beforeClosing s a running,
    premise "Der konkrete Rechtsverlustvorbehalt für diesen Ersteher wird rechtswirksam ausgeübt"
      v.legallyInvokesThisReservation refs,
    premise "Ausbleibende sofortige Zahlung erfüllt zum Ausübungszeitpunkt den erforderlichen Auslöser"
      v.provesTriggeringNonpaymentAtInvocation refs]

private def InvocationLedger.timely (l : InvocationLedger) (s : CompletedSale) (a : AuctionSession)
    (running : List AuctionRunningAtInvocation) : Guard :=
  let refs := [noInvocationSource]
  let records := l.entries.filter (·.matches s a)
  let stated (v : ForfeitureInvocation) :=
    if (records.filter (·.id == v.id)).length > 1 then
      premise "Mehrfachbelege derselben Ausübung des Vorbehalts sind abzugleichen" .disputed refs
    else v.guard s a running
  .any ((records.map stated) ++
    [.all [.deny (premise "Für diesen Erwerber und Kaufvorgang sind alle zum Vorbehalt bis Terminende gehörenden Erklärungen erfasst"
        l.completeWindowForThisPurchase refs),
      openPoint "Ein weiterer rechtlich wirksamer Gebrauch des konkreten Vorbehalts ist noch zu prüfen" refs]])

private def CompletedSale.deemedOnMissingTerms (s : CompletedSale) (t : SaleTerms) : Guard :=
  .all [s.scope [missingTermsReceiptSource], .deny (t.reservation s.context)]

private def CompletedSale.deemedOnOmittedInvocation (s : CompletedSale) (t : SaleTerms) (p : PaymentReview)
    (l : InvocationLedger) (running : List AuctionRunningAtInvocation) : Guard :=
  let refs := [noInvocationSource]
  let auctionConditions := match s.auction with
    | some a => .all [a.hasClosed s.context refs, .deny (l.timely s a running)]
    | none => match s.method with
      | .freeHand => .bottom
      | .disputed => premise "Durchführung eines Versteigerungstermins ist streitig" .disputed refs
      | _ => openPoint "Maßgeblicher Versteigerungstermin einschließlich seines Schlusses" refs
  .all [s.scope refs, t.reservation s.context, .deny (p.immediate s), auctionConditions]

private def CompletedSale.deemedOnPledgeesAward (s : CompletedSale) : Guard :=
  let refs := [creditorAwardSource]
  let award := match s.method with
    | .auction _ => .all [.check "Ersteher ist derselbe Pfandgläubiger, dessen Kaufpreisempfang bewertet wird" (s.purchaser == s.creditor),
      premise "Ersteher war bei diesem Zuschlag der einschlägige Pfandgläubiger" s.successfulBidderWasPledgeeAtAward refs]
    | .freeHand => .bottom
    | .unknown => openPoint "Zuschlag an den Pfandgläubiger für diese Pfandsache" refs
    | .disputed => premise "Zuschlag oder Verkaufsmethode in diesem Vorgang ist streitig" .disputed refs
  .all [s.scope refs, award]

private def auctionBuyer (s : CompletedSale) (refs : List String) : Guard :=
  match s.method with
  | .auction _ => .top
  | .freeHand => .bottom
  | .unknown => openPoint "Stellung des Käufers als Ersteher in diesem Versteigerungstermin" refs
  | .disputed => premise "Stellung des Käufers als Ersteher ist streitig" .disputed refs

def purchasePriceRules (s : CompletedSale) (t : SaleTerms) (p : PaymentReview) (l : InvocationLedger)
    (running : List AuctionRunningAtInvocation := []) : List (Branch String) :=
  let absentTerms := s.deemedOnMissingTerms t
  let unusedReservation := s.deemedOnOmittedInvocation t p l running
  let creditorAward := s.deemedOnPledgeesAward
  let receiptRefs := [immediateTermSource, missingTermsReceiptSource, noInvocationSource, creditorAwardSource]
  let actual := match p.actualReceipt with
    | none => openPoint "Tatsächlicher Empfang des vollständigen Kaufpreises" receiptRefs
    | some r => .all [s.scope receiptRefs, r.guard s receiptRefs]
  let inherited := [buyerRightsSource, noInvocationSource]
  let remains := Guard.all [auctionBuyer s inherited, .any [absentTerms, unusedReservation]]
  let exercised := match s.auction with
    | some a => .all [s.scope [noInvocationSource], t.reservation s.context, .deny (p.immediate s), l.timely s a running]
    | none => auctionBuyer s [noInvocationSource]
  let priceText := s!"{s.price.units} {s.price.currencyUnit}"
  [branch "1238-actual-price-receipt-independently-established" [immediateTermSource] s.purchase
    s!"Der tatsächliche Empfang des Kaufpreises in Höhe von {priceText} ist eigenständig belegt."
    actual (p.actualReceipt.bind (fun r => tick r.received)),
   branch "1238-receipt-deemed-for-sale-without-mandatory-terms" [missingTermsReceiptSource] s.purchase
    s!"Wegen der fehlenden vorgeschriebenen Verkaufsbestimmung gilt der Kaufpreis von {priceText} als vom Pfandgläubiger empfangen."
    absentTerms (tick s.completedAt),
   branch "1238-receipt-deemed-after-nonpayment-and-omitted-timely-invocation" [noInvocationSource] s.purchase
    s!"Bei unterbliebener Sofortzahlung und unterbliebener rechtzeitiger Ausübung des Vorbehalts gilt der Kaufpreis von {priceText} als empfangen."
    unusedReservation (s.auction.bind (fun a => tick a.closed)),
   branch "1238-nonpayment-reservation-exercised-before-auction-close" [noInvocationSource] s.purchase
    "Der Pfandgläubiger hat den nach der unterbliebenen Sofortzahlung einschlägigen Rechtsverlustvorbehalt noch vor Schluss des Versteigerungstermins wirksam ausgeübt."
    exercised,
   branch "1238-existing-claims-against-the-successful-bidder-remain-unaffected" inherited s.purchase
    "Bereits bestehende Rechte des Pfandgläubigers gegen den Ersteher bleiben von der Empfangsfiktion nach § 1238 Abs. 2 unberührt."
    remains (if absentTerms.established then tick s.completedAt else s.auction.bind (fun a => tick a.closed)),
   branch "1239-price-deemed-received-on-award-to-pledgee" [creditorAwardSource] s.purchase
    s!"Durch Zuschlag an den Pfandgläubiger gilt der Kaufpreis von {priceText} als von ihm empfangen."
    creditorAward (tick s.completedAt),
   branch "1238-1239-same-purchase-price-recognized-without-summing-grounds" receiptRefs s.purchase
    s!"Für dieses Kaufgeschäft wird derselbe Kaufpreis von {priceText} als empfangen berücksichtigt. Mehrere Gründe betreffen ein und denselben Kaufpreis."
    (.any [actual, absentTerms, unusedReservation, creditorAward])]

structure Bid where
  pledge : PledgeKey
  sale : String
  auction : String
  id : String
  bidder : String
  offeredAt : Observation
  offeredAmount : Money
  actuallyMadeThisBid : Evidence := .unknown
  deriving Repr

private def Bid.belongs (b : Bid) (c : ProposedSale) (a : AuctionSession) : Bool :=
  b.pledge == c.key && b.sale == c.plan && b.auction == a.id

private def Bid.guard (b : Bid) (c : ProposedSale) (a : AuctionSession) (refs : List String) : Guard :=
  .all [.check "Gebot, Bieter und Betrag gehören zur konkreten Pfandsache und Versteigerung"
      (b.belongs c a && !b.id.isEmpty && !b.bidder.isEmpty && b.offeredAmount.positive),
    a.eventWithin c b.offeredAt "Tatsächlich zugeordnetes Gebot im Versteigerungstermin" refs,
    premise "Die bezeichnete Person hat genau dieses Gebot für diese Pfandsache abgegeben" b.actuallyMadeThisBid refs]

structure BidderRoles where
  bidder : String
  bid : String
  isPledgeeAtBid : Evidence := .unknown
  isOwnerAtBid : Evidence := .unknown
  isPersonalDebtorAtBid : Evidence := .unknown
  pledgedThingSecuresAnotherPersonsDebtAtBid : Evidence := .unknown
  deriving Repr

structure BidFundsEvidence where
  pledge : PledgeKey
  auction : String
  bid : String
  bidder : String
  amount : Money
  madeAvailableAt : Observation
  actuallyAtDisposalWithThatBid : Evidence := .unknown
  deriving Repr

inductive BidFunds where
  | offered (evidence : BidFundsEvidence) (noOtherTimelyFunds : Evidence := .unknown)
  | actuallyMissing (confirmedAfterReviewOfThatBid : Evidence)
  | unknown | disputed
  deriving Repr

private def BidFunds.available (f : BidFunds) (b : Bid) : Guard :=
  let refs := [ownerBidRejectionSource, debtorBidRejectionSource]
  match f with
  | .offered r complete =>
    if r.pledge != b.pledge || r.auction != b.auction || r.bid != b.id || r.bidder != b.bidder then
      openPoint "Betrag und Verfügbarkeit bei genau diesem Gebot und Bieter sind zu belegen" refs
    else
      let assessed := Guard.all [
        ordered r.madeAvailableAt b.offeredAt Moment.noLaterThan "Der Betrag steht spätestens bei der maßgeblichen Gebotsabgabe bereit" refs,
        if r.amount.currencyUnit == b.offeredAmount.currencyUnit then
          .check "Der bereitgestellte Betrag deckt das ganze Gebot" (b.offeredAmount.units ≤ r.amount.units)
        else openPoint "Die bereitgestellte Summe ist in der rechtlich vergleichbaren Einheit des Gebots festzustellen" refs,
        premise "Der Betrag steht bei der Gebotsabgabe tatsächlich zur Verfügung" r.actuallyAtDisposalWithThatBid refs]
      let another := Guard.all [.deny (premise "Ein weiterer bei Gebotsabgabe bereitgestellter Betrag ist für dieses Gebot ausgeschlossen"
          complete refs), openPoint "Einzuordnende weitere Mittelbereitstellung zu diesem Gebot" refs]
      .any [assessed, another]
  | .actuallyMissing checked =>
    let excluded := premise "Die erforderliche Mittelbereitstellung mit diesem Gebot ist ausdrücklich ausgeschlossen" checked refs
    .all [.deny excluded, openPoint "Tatsächlich rechtzeitig bereitgestellter Betrag dieses Gebots" refs]
  | .unknown => openPoint "Rechtlich maßgebliche Bereitstellung der Gebotssumme bei Abgabe" refs
  | .disputed => premise "Bereitstellung der Gebotssumme bei Abgabe ist streitig" .disputed refs

def bidRules (c : ProposedSale) (a : AuctionSession) (b : Bid) (r : BidderRoles) (f : BidFunds) : List (Branch String) :=
  let refs := [creditorBidsSource, ownerBidsSource, ownerBidRejectionSource, debtorBidRejectionSource]
  let scope := Guard.all [b.guard c a refs,
    .check "Die aufgeführten Rollen gehören rechtlich zu diesem Bieter und zu genau seinem Gebot" (r.bidder == b.bidder && r.bid == b.id)]
  let pledgee := premise "Person ist bei Abgabe dieses Gebots der Pfandgläubiger" r.isPledgeeAtBid [creditorBidsSource]
  let owner := premise "Person ist im rechtlich maßgeblichen Moment dieses Gebots Eigentümer der Pfandsache" r.isOwnerAtBid [ownerBidsSource]
  let personally := premise "Person ist zum Gebotszeitpunkt persönlicher Schuldner der auf dem Pfand gesicherten Forderung"
    r.isPersonalDebtorAtBid [debtorBidRejectionSource]
  let securesOthersDebt := premise "Die Pfandsache haftet für eine persönliche Schuld eines anderen als des Eigentümers"
    r.pledgedThingSecuresAnotherPersonsDebtAtBid [debtorBidRejectionSource]
  let absentFunds := Guard.deny (f.available b)
  let t := tick b.offeredAt
  [branch "1239-pledgee-may-join-bidding" [creditorBidsSource] b.id
    "Der konkret bezeichnete Pfandgläubiger kann bei dieser Versteigerung mitbieten."
    (.all [scope, pledgee]) t,
   branch "1239-owner-may-join-bidding" [ownerBidsSource] b.id
    "Der konkret bezeichnete Eigentümer kann bei dieser Versteigerung mitbieten."
    (.all [scope, owner]) t,
   branch "1239-owner-bid-may-be-rejected-for-lack-of-funds-with-bid" [ownerBidRejectionSource] b.id
    "Das bezeichnete Gebot des Eigentümers darf wegen fehlender Bereitstellung der Gebotssumme bei der Abgabe zurückgewiesen werden."
    (.all [scope, owner, absentFunds]) t,
   branch "1239-debtor-bid-may-be-rejected-under-third-party-pledge" [debtorBidRejectionSource] b.id
    "Beim Pfand für eine fremde Schuld darf dieses Gebot des persönlichen Schuldners wegen fehlender Bereitstellung der Gebotssumme bei der Abgabe zurückgewiesen werden."
    (.all [scope, personally, securesOthersDebt, absentFunds]) t]

inductive MetalKind where
  | gold | silver | outside | unknown | disputed
  deriving Repr

structure MetalValuation where
  pledge : PledgeKey
  valuation : String
  kind : MetalKind
  value : Money
  legallyApplicableAt : Observation
  valueForThisThingAndLegalReference : Evidence := .unknown
  deriving Repr

private def MetalValuation.applies (v : MetalValuation) (c : ProposedSale) (when : Observation) (refs : List String) : Guard :=
  .all [.check "Metallwert ist für genau diese Pfandsache bezeichnet und positiv beziffert"
      (v.pledge == c.key && !v.valuation.isEmpty && v.value.positive),
    ordered v.legallyApplicableAt when same "Metallwertfeststellung bezieht sich auf den für diesen Vorgang maßgeblichen Zeitpunkt" refs,
    premise "Der bezifferte Gold- oder Silberwert der konkreten Pfandsache ist zum rechtlich maßgeblichen Zeitpunkt festgestellt"
      v.valueForThisThingAndLegalReference refs,
    match v.kind with
    | .gold | .silver => .top
    | .outside => .bottom
    | .unknown => openPoint "Rechtliche Einordnung der Pfandsache als Gold- oder Silbersache" refs
    | .disputed => premise "Einordnung der Pfandsache als Gold- oder Silbersache ist streitig" .disputed refs]

private def MetalValuation.threshold (v : MetalValuation) (price : Money) (refs : List String) : Guard :=
  if price.currencyUnit != v.value.currencyUnit then openPoint "Vergleichbarer Kauf-, Zuschlags- oder Gebotsbetrag in der Einheit des festgestellten Metallwerts" refs
  else .check "Der Vergleichsbetrag erreicht den festgestellten Gold- oder Silberwert" (v.value.units ≤ price.units)

def awardFloorRules (s : CompletedSale) (v : MetalValuation) : List (Branch String) :=
  let refs := [metalFloorSource]
  let subject := s.purchase
  let scope := Guard.all [s.scope refs, auctionBuyer s refs, v.applies s.context s.completedAt refs]
  let threshold := v.threshold s.price refs
  [branch "1240-award-price-must-reach-the-metal-value" refs subject
    "Bei der konkret festgestellten Gold- oder Silbersache gilt für den Zuschlag die Untergrenze des Gold- oder Silberwerts."
    scope (tick s.completedAt),
   branch "1240-award-meets-the-metal-value-floor" refs subject
    "Der bezifferte Zuschlag erreicht oder übersteigt den maßgeblichen Gold- oder Silberwert."
    (.all [scope, threshold]) (tick s.completedAt),
   branch "1240-award-below-the-metal-value-is-prohibited" refs subject
    "Der konkret festgestellte Zuschlag unterschreitet den rechtlich relevanten Gold- oder Silberwert und ist nach dieser Vorschrift unzulässig."
    (.all [scope, .deny threshold]) (tick s.completedAt)]

structure RecordedBid where
  bid : Bid
  countsAsAnEffectiveBidForThisAuction : Evidence := .unknown
  deriving Repr

structure AuctionBidReview where
  entries : List RecordedBid := []
  completeAsToAllPotentiallySufficientBids : Evidence := .unknown
  deriving Repr

private def AuctionBidReview.sufficientBid (r : AuctionBidReview) (c : ProposedSale) (a : AuctionSession)
    (v : MetalValuation) : Guard :=
  let refs := [noSufficientBidSource]
  let recorded := r.entries.filter (·.bid.belongs c a)
  let sufficient (record : RecordedBid) :=
    if (recorded.filter (·.bid.id == record.bid.id)).length > 1 then
      premise "Mehrere Einträge desselben Gebots sind vor seiner Bewertung abzugleichen" .disputed refs
    else .all [record.bid.guard c a refs,
      premise "Dieses tatsächlich abgegebene Gebot zählt rechtlich bei der Beurteilung seiner Genüge in dieser Versteigerung"
        record.countsAsAnEffectiveBidForThisAuction refs,
      v.threshold record.bid.offeredAmount refs]
  .any ((recorded.map sufficient) ++
    [.all [.deny (premise "Sämtliche für ein genügendes Gebot relevanten Einträge sind für den konkreten Termin erfasst"
        r.completeAsToAllPotentiallySufficientBids refs),
      openPoint "Ob im Termin wenigstens ein weiteres genügendes Gebot vorlag" refs]])

structure MetalFreeHandSale where
  followsAuction : String
  sale : ProposedSale
  person : String
  price : Money
  personAuthorizedToHoldPublicAuctions : Evidence := .unknown
  followsClosedAuctionAtSharedMark : Evidence := .unknown
  deriving Repr

def freeHandAfterAuctionRules (c : ProposedSale) (a : AuctionSession) (bids : AuctionBidReview)
    (auctionValue finalValue : MetalValuation) (sale : MetalFreeHandSale) : List (Branch String) :=
  let noBid := [noSufficientBidSource]
  let close := a.observedClosure c
  let lacksAdequate := Guard.all [a.hasClosed c noBid, auctionValue.applies c close noBid,
    .deny (bids.sufficientBid c a auctionValue)]
  let related := Guard.all [saleInScope sale.sale [noSufficientBidSource], sale.sale.authority.guard,
    .check "Freihändiger Verkauf schließt an diese Versteigerung derselben Pfandsache für dieselbe gesicherte Forderung an"
      (sale.followsAuction == a.id && sale.sale.key == c.key && sale.sale.authority.claim == c.authority.claim &&
        sale.sale.plan != c.plan && !sale.person.isEmpty),
    strictlyBefore close sale.sale.saleAt sale.followsClosedAuctionAtSharedMark
      "Freihändiger Verkauf folgt auf das Ende des bezeichneten Versteigerungstermins" noBid]
  let agent := premise "Die konkret mit dem freihändigen Verkauf beauftragte Person ist zur öffentlichen Versteigerung befugt"
    sale.personAuthorizedToHoldPublicAuctions [sellerQualifiedSource]
  let floor := Guard.all [finalValue.applies sale.sale sale.sale.saleAt [freeHandFloorSource],
    .check "Der vorgesehene Verkaufsbetrag ist positiv festgestellt" sale.price.positive,
    finalValue.threshold sale.price [freeHandFloorSource]]
  [branch "1240-no-sufficient-bid-in-the-closed-auction" noBid a.id
    "Im bezeichneten abgeschlossenen Versteigerungstermin ist nach den geprüften Belegen kein genügendes Gebot abgegeben worden."
    lacksAdequate (tick close),
   branch "1240-free-hand-sale-by-public-auction-authority-after-insufficient-bids" [noSufficientBidSource, sellerQualifiedSource, freeHandFloorSource] sale.sale.plan
    "Nach dem Termin ohne genügendes Gebot ist der Verkauf aus freier Hand durch die zur öffentlichen Versteigerung befugte Person zum mindestens den Metallwert erreichenden Preis als Verkaufsweise zulässig."
    (.all [lacksAdequate, related, agent, floor]) (tick sale.sale.saleAt)]

structure OwnerPostSaleNotice where
  pledge : PledgeKey
  purchase : String
  recipient : String
  sender : String
  ownerForPurposeOfNotice : Evidence := .unknown
  individuallyImpracticable : Evidence := .unknown
  received : Observation := .unknown
  senderLegallyActsForPledgee : Evidence := .unknown
  informsOfThisActualSale : Evidence := .unknown
  informsOfTheResultOfThisSale : Evidence := .unknown
  timelyUnderConcreteCircumstances : Evidence := .unknown
  deriving Repr

def postSaleNoticeRules (s : CompletedSale) (n : OwnerPostSaleNotice) : List (Branch String) :=
  let refs := [saleNoticeSource, resultNoticeSource, excuseNoticeSource]
  let sameSaleAndRecipient := Guard.all [s.scope refs,
    .check "Konkrete Nachricht und Empfänger sind derselben Sache und dem tatsächlich erfolgten Verkauf zugeordnet"
      (n.pledge == s.context.key && n.purchase == s.purchase && !n.recipient.isEmpty)]
  let owner := premise "Empfänger ist die für die Benachrichtigung maßgebliche Eigentümerperson"
    n.ownerForPurposeOfNotice [saleNoticeSource]
  let exception := premise "Die Benachrichtigung dieses Eigentümers von Verkauf und Ergebnis ist untunlich"
    n.individuallyImpracticable [excuseNoticeSource]
  let duty := Guard.all [sameSaleAndRecipient, owner, .deny exception]
  let provided := Guard.all [sameSaleAndRecipient,
    n.received.seen s.context.asOf "Zugeordneter tatsächlicher Empfang der Nachricht über den Verkauf" refs,
    ordered s.completedAt n.received Moment.noLaterThan "Nachricht folgt dem festgestellten Verkauf oder geht bei dessen Abschluss zu" refs]
  let suitable := Guard.all [provided, owner, .check "Absender der Mitteilung ist bezeichnet" !n.sender.isEmpty,
    premise "Mitteilung ist dem Pfandgläubiger rechtlich als eigene oder wirksam vertretene Mitteilung zugeordnet"
      n.senderLegallyActsForPledgee refs,
    premise "Nachricht benennt den konkreten Verkauf" n.informsOfThisActualSale [saleNoticeSource],
    premise "Nachricht informiert über das tatsächlich festgestellte Ergebnis dieses Verkaufs"
      n.informsOfTheResultOfThisSale [resultNoticeSource],
    premise "Zugeordnete Nachricht ist unter den konkreten Umständen unverzüglich" n.timelyUnderConcreteCircumstances [saleNoticeSource]]
  [branch "1241-duty-to-notify-the-owner-of-sale-and-result-promptly" [saleNoticeSource, resultNoticeSource] s.purchase
    "Der Pfandgläubiger muss den Eigentümer unverzüglich über den tatsächlich erfolgten Verkauf und sein Ergebnis benachrichtigen."
    duty (tick s.completedAt),
   branch "1241-actual-receipt-of-a-message-after-sale-established" [saleNoticeSource] s.purchase
    "Der tatsächliche Empfang einer zum Verkauf gehörenden Nachricht ist festgestellt."
    provided (tick n.received),
   branch "1241-owner-promptly-received-sale-and-result-information" [saleNoticeSource, resultNoticeSource] s.purchase
    "Dem Eigentümer sind der konkrete Verkauf und sein Ergebnis unverzüglich mitgeteilt worden."
    suitable (tick n.received),
   branch "1241-impracticable-owner-notice-may-be-omitted" [excuseNoticeSource] s.purchase
    "Die konkret untunliche Eigentümerbenachrichtigung über diesen Verkauf darf unterbleiben."
    (.all [sameSaleAndRecipient, owner, exception]) (tick s.completedAt)]

private def day (d : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2031 7 d, second⟩
private def onDay (d : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Observation := .occurred (day d second)
private def assessed := day 17
private def creditor := "Fara"
private def owner := "Milan"
private def debtor := "Jule"
private def buyer := "Toni"
private def object : MovablesTitle.Object := ⟨⟨"Bewegliche Pfandsache S38", .movable⟩, none⟩
private def claim := "Gesicherte Geldforderung F12"
private def price : Money := ⟨8500, "Cent"⟩
private def pledged : MovablePledges.PledgeCase := {
  context := ⟨"Pfand S38", object, owner, creditor, assessed, .yes,
    [⟨object.key, day 2, .before, .ownership owner, .yes⟩,
     ⟨object.key, day 2, .before, .directPossession owner, .yes⟩,
     ⟨object.key, day 2, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨claim, debtor, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨object.key, owner, creditor, onDay 1, .yes⟩, claim, .yes, .yes⟩
  route := .delivery ⟨⟨object.key, owner, creditor, onDay 2, .yes⟩, .pledgor, .yes, .yes⟩ }

private def proposals (plan : String) (when : Observation) : ProposedSale :=
  let authority : OrdinaryPledgeSaleAuthority.SaleAuthority := ⟨⟨pledged, .byOwner, when, creditor, .yes⟩,
    { pledge := pledged.context.id, claim, exactClaimStillSecuredInThisReview := .yes }, .originallyForMoney .yes,
    ⟨claim, claim, .part, ⟨9000, "Cent"⟩, onDay 3, .yes⟩⟩
  ⟨authority, plan, when, owner, .yes, .yes, ⟨9000, "Cent"⟩, .yes⟩
private def awardedAt := onDay 13 35000
private def proposed := proposals "Verwertung S38-V" awardedAt
private def auction : AuctionSession := ⟨⟨proposed.key, proposed.plan, "Versteigererin Janine", onDay 13 33000,
    .onsite "Auktionssaal R2" .yes .yes, .yes⟩, "Termin T13-7", onDay 13 33000, onDay 13 37000, .yes⟩
private def sold : CompletedSale := ⟨proposed, "Zuschlag S38-K", buyer, price, .auction auction, awardedAt, .yes, .no⟩
private def soldToPledgee : CompletedSale := { sold with purchaser := creditor, successfulBidderWasPledgeeAtAward := .yes }
private def regularTerms : SaleTerms := ⟨proposed.key, proposed.plan, .yes, .yes⟩
private def paymentUnknown : PaymentReview := ⟨proposed.key, sold.purchase, .unknown, none⟩
private def unpaid : PaymentReview := { paymentUnknown with paidImmediatelyInFull := .no }
private def actuallyPaid : PaymentReview := { paymentUnknown with
  paidImmediatelyInFull := .yes
  actualReceipt := some ⟨proposed.key, sold.purchase, buyer, creditor, price, onDay 13 35100, .yes⟩ }
private def noInvocation : InvocationLedger := ⟨[], .yes⟩
private def useOfReservation : ForfeitureInvocation :=
  ⟨proposed.key, auction.id, sold.purchase, buyer, "Erklärung A2", onDay 13 36000, .yes, .yes, .unknown, .unknown⟩
private def atAuctionClose : ForfeitureInvocation := { useOfReservation with effectiveAt := auction.closed }
private def liveAssessment : CompletedSale :=
  let context := sold.context
  let auth := context.authority
  let security := auth.security
  let pawn := security.pledge
  { sold with context := { context with authority := { auth with security := { security with pledge := {
    pawn with context := { pawn.context with asOf := day 13 36500 } } } } } }
private def observedRunning : AuctionRunningAtInvocation := ⟨proposed.key, auction.id, sold.purchase, buyer,
  useOfReservation.id, useOfReservation.effectiveAt, .yes⟩
private def notice : OwnerPostSaleNotice := ⟨proposed.key, sold.purchase, owner, creditor, .yes, .no,
  onDay 13 39000, .yes, .yes, .yes, .yes⟩

private def ownerBid : Bid := ⟨proposed.key, proposed.plan, auction.id, "Gebot B34", owner, onDay 13 34000, price, .yes⟩
private def ownerRoles : BidderRoles := ⟨owner, ownerBid.id, .no, .yes, .no, .yes⟩
private def personalBid : Bid := { ownerBid with id := "Gebot B35", bidder := debtor }
private def debtorRoles : BidderRoles := ⟨debtor, personalBid.id, .no, .no, .yes, .yes⟩
private def creditorBid : Bid := { ownerBid with id := "Gebot B36", bidder := creditor }
private def creditorRoles : BidderRoles := ⟨creditor, creditorBid.id, .yes, .no, .no, .yes⟩
private def availableFunds : BidFundsEvidence := ⟨proposed.key, auction.id, ownerBid.id, owner, price, onDay 13 33900, .yes⟩

private def goldAtAward : MetalValuation := ⟨proposed.key, "Goldwert für Zuschlag G38", .gold, price, awardedAt, .yes⟩
private def silverAtAward : MetalValuation := { goldAtAward with kind := .silver, valuation := "Silberwert für Zuschlag S38" }
private def auctionValue : MetalValuation := { goldAtAward with
  valuation := "Goldwert beim abgeschlossenen Termin G39", legallyApplicableAt := auction.closed }
private def freeHand : MetalFreeHandSale := ⟨auction.id, proposals "Verwertung S38-F" (onDay 14),
  "Öffentlich befugte Versteigererin Janine", ⟨8700, "Cent"⟩, .yes, .unknown⟩
private def laterValue : MetalValuation := { auctionValue with
  valuation := "Goldwert beim freihändigen Verkauf G40"
  value := ⟨8700, "Cent"⟩
  legallyApplicableAt := freeHand.sale.saleAt }
private def lowBid : Bid := { ownerBid with offeredAmount := ⟨8400, "Cent"⟩ }
private def missedThreshold : AuctionBidReview := ⟨[⟨lowBid, .yes⟩], .yes⟩

private def getBranch (xs : List (Branch String)) (id : String) : Option (Branch String) := xs.find? (·.id == id)
private def supports (xs : List (Branch String)) (id : String) : Bool := ((getBranch xs id).map (·.supported)).getD false
private def refutes (xs : List (Branch String)) (id : String) : Bool := ((getBranch xs id).map (·.guard.established false)).getD false
private def openBy (xs : List (Branch String)) (id : String) : Bool :=
  ((getBranch xs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def disputedBy (xs : List (Branch String)) (id : String) : Bool :=
  ((getBranch xs id).map (fun b => b.guard.gaps.any (·.evidence == .disputed))).getD false
private def event (xs : List (Branch String)) (id : String) : Option Tick := (getBranch xs id).bind (·.eventAt)

private def requiredTermsBranch := "1238-sale-must-include-both-payment-and-forfeiture-terms"
private def rightsTermBranch := "1238-concrete-terms-set-forfeiture-on-nonpayment"
private def missingTermBranch := "1238-receipt-deemed-for-sale-without-mandatory-terms"
private def omittedBranch := "1238-receipt-deemed-after-nonpayment-and-omitted-timely-invocation"
private def exerciseBranch := "1238-nonpayment-reservation-exercised-before-auction-close"
private def receiptBranch := "1238-actual-price-receipt-independently-established"
private def existingRightsBranch := "1238-existing-claims-against-the-successful-bidder-remain-unaffected"
private def creditorAwardBranch := "1239-price-deemed-received-on-award-to-pledgee"
private def aggregateBranch := "1238-1239-same-purchase-price-recognized-without-summing-grounds"
private def pledgeeBidBranch := "1239-pledgee-may-join-bidding"
private def ownerBidBranch := "1239-owner-may-join-bidding"
private def ownerRejectionBranch := "1239-owner-bid-may-be-rejected-for-lack-of-funds-with-bid"
private def debtorRejectionBranch := "1239-debtor-bid-may-be-rejected-under-third-party-pledge"
private def correctAwardBranch := "1240-award-meets-the-metal-value-floor"
private def awardTooLowBranch := "1240-award-below-the-metal-value-is-prohibited"
private def inadequateBidsBranch := "1240-no-sufficient-bid-in-the-closed-auction"
private def freeHandBranch := "1240-free-hand-sale-by-public-auction-authority-after-insufficient-bids"
private def notifyBranch := "1241-duty-to-notify-the-owner-of-sale-and-result-promptly"
private def physicallyReceivedBranch := "1241-actual-receipt-of-a-message-after-sale-established"
private def properNoticeBranch := "1241-owner-promptly-received-sale-and-result-information"
private def exemptNoticeBranch := "1241-impracticable-owner-notice-may-be-omitted"

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

theorem saleConditionsAndDeemedReceiptAreIndependentOfPaymentAndBidderRights :
    supports (termRules proposed regularTerms) requiredTermsBranch = true ∧
    refutes (termRules proposed { regularTerms with rightsForfeitedIfNotImmediatelyPaid := .no }) rightsTermBranch = true ∧
    supports (purchasePriceRules sold { regularTerms with rightsForfeitedIfNotImmediatelyPaid := .no } paymentUnknown {}) missingTermBranch = true ∧
    supports (purchasePriceRules sold { regularTerms with immediatePaymentRequired := .no } paymentUnknown {}) existingRightsBranch = true ∧
    openBy (purchasePriceRules sold { regularTerms with immediatePaymentRequired := .no } paymentUnknown {}) receiptBranch = true ∧
    openBy (purchasePriceRules sold { regularTerms with sale := "Anderer Verkauf", immediatePaymentRequired := .no } paymentUnknown {}) missingTermBranch = true ∧
    supports (purchasePriceRules sold regularTerms actuallyPaid noInvocation) receiptBranch = true ∧
    refutes (purchasePriceRules sold regularTerms actuallyPaid noInvocation) omittedBranch = true := by decide

theorem nonpaymentWithoutTimelyInvocationTriggersReceiptAtClose :
    supports (purchasePriceRules sold regularTerms unpaid noInvocation) omittedBranch = true ∧
    supports (purchasePriceRules sold regularTerms unpaid noInvocation) existingRightsBranch = true ∧
    (event (purchasePriceRules sold regularTerms unpaid noInvocation) omittedBranch == tick auction.closed) = true ∧
    supports (purchasePriceRules sold regularTerms unpaid ⟨[{ useOfReservation with effectiveAt := onDay 13 38000 }], .yes⟩) omittedBranch = true ∧
    refutes (purchasePriceRules sold regularTerms unpaid ⟨[useOfReservation], .yes⟩) omittedBranch = true ∧
    supports (purchasePriceRules sold regularTerms unpaid ⟨[useOfReservation], .yes⟩) exerciseBranch = true ∧
    openBy (purchasePriceRules sold regularTerms unpaid {}) omittedBranch = true ∧
    openBy (purchasePriceRules sold regularTerms unpaid ⟨[atAuctionClose], .yes⟩) omittedBranch = true ∧
    refutes (purchasePriceRules sold regularTerms unpaid ⟨[{ atAuctionClose with precedesClosingAtSameMark := .yes }], .yes⟩) omittedBranch = true := by decide

theorem aFutureClosureCannotSupplyAnEarlierFindingOfTimelyInvocation :
    openBy (purchasePriceRules liveAssessment regularTerms unpaid ⟨[useOfReservation], .yes⟩) exerciseBranch = true ∧
    openBy (purchasePriceRules { liveAssessment with method := .auction { auction with closed := .unknown } }
      regularTerms unpaid ⟨[useOfReservation], .yes⟩) exerciseBranch = true ∧
    supports (purchasePriceRules liveAssessment regularTerms unpaid ⟨[useOfReservation], .yes⟩ [observedRunning]) exerciseBranch = true ∧
    openBy (purchasePriceRules liveAssessment regularTerms unpaid noInvocation [observedRunning]) omittedBranch = true ∧
    openBy (purchasePriceRules liveAssessment regularTerms unpaid ⟨[useOfReservation], .yes⟩
      [{ observedRunning with observedAt := onDay 13 36100 }]) exerciseBranch = true := by decide

theorem awardToPledgeeAndOtherReceiptGroundsReferToOnePurchasePrice :
    supports (purchasePriceRules soldToPledgee regularTerms paymentUnknown {}) creditorAwardBranch = true ∧
    refutes (purchasePriceRules sold regularTerms paymentUnknown {}) creditorAwardBranch = true ∧
    supports (purchasePriceRules soldToPledgee { regularTerms with immediatePaymentRequired := .no } paymentUnknown {}) missingTermBranch = true ∧
    (((purchasePriceRules soldToPledgee { regularTerms with immediatePaymentRequired := .no } paymentUnknown {}).filter
      (fun b => b.id == aggregateBranch && b.subject == soldToPledgee.purchase && b.supported)).length == 1) = true := by decide

theorem ownershipAndThirdPartyDebtControlBidRejection :
    supports (bidRules proposed auction creditorBid creditorRoles .unknown) pledgeeBidBranch = true ∧
    supports (bidRules proposed auction ownerBid ownerRoles (.actuallyMissing .yes)) ownerBidBranch = true ∧
    supports (bidRules proposed auction ownerBid ownerRoles (.actuallyMissing .yes)) ownerRejectionBranch = true ∧
    refutes (bidRules proposed auction ownerBid ownerRoles (.offered availableFunds .yes)) ownerRejectionBranch = true ∧
    supports (bidRules proposed auction ownerBid ownerRoles (.offered { availableFunds with madeAvailableAt := onDay 13 34100 } .yes)) ownerRejectionBranch = true ∧
    openBy (bidRules proposed auction ownerBid ownerRoles .unknown) ownerRejectionBranch = true ∧
    supports (bidRules proposed auction personalBid debtorRoles (.actuallyMissing .yes)) debtorRejectionBranch = true ∧
    refutes (bidRules proposed auction personalBid { debtorRoles with pledgedThingSecuresAnotherPersonsDebtAtBid := .no }
      (.actuallyMissing .yes)) debtorRejectionBranch = true := by decide

theorem goldAndSilverAwardFloorUsesTheRelevantValuation :
    supports (awardFloorRules sold goldAtAward) correctAwardBranch = true ∧
    supports (awardFloorRules { sold with price := ⟨8400, "Cent"⟩ } silverAtAward) awardTooLowBranch = true ∧
    refutes (awardFloorRules { sold with price := ⟨8400, "Cent"⟩ } { silverAtAward with kind := .outside }) awardTooLowBranch = true ∧
    openBy (awardFloorRules sold { goldAtAward with value := ⟨1, "CHF"⟩ }) correctAwardBranch = true := by decide

theorem freeHandMetalSaleRequiresFailedAuctionQualifiedSellerAndCurrentPriceFloor :
    supports (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue freeHand) inadequateBidsBranch = true ∧
    supports (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue freeHand) freeHandBranch = true ∧
    refutes (freeHandAfterAuctionRules proposed auction ⟨[⟨ownerBid, .yes⟩], .unknown⟩ auctionValue laterValue freeHand) freeHandBranch = true ∧
    openBy (freeHandAfterAuctionRules proposed auction ⟨[⟨lowBid, .yes⟩], .no⟩ auctionValue laterValue freeHand) freeHandBranch = true ∧
    disputedBy (freeHandAfterAuctionRules proposed auction ⟨[⟨ownerBid, .yes⟩, ⟨ownerBid, .no⟩], .yes⟩
      auctionValue laterValue freeHand) freeHandBranch = true ∧
    refutes (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue
      { freeHand with personAuthorizedToHoldPublicAuctions := .no }) freeHandBranch = true ∧
    refutes (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue
      { freeHand with price := price }) freeHandBranch = true := by decide

theorem noticeOfSaleAndResultRequiresItsOwnContentAndOwnerEvidence :
    supports (postSaleNoticeRules sold notice) notifyBranch = true ∧
    supports (postSaleNoticeRules sold notice) properNoticeBranch = true ∧
    supports (postSaleNoticeRules sold { notice with informsOfTheResultOfThisSale := .no }) physicallyReceivedBranch = true ∧
    refutes (postSaleNoticeRules sold { notice with informsOfTheResultOfThisSale := .no }) properNoticeBranch = true ∧
    openBy (postSaleNoticeRules sold { notice with ownerForPurposeOfNotice := .unknown }) notifyBranch = true ∧
    openBy (postSaleNoticeRules sold { notice with timelyUnderConcreteCircumstances := .unknown }) properNoticeBranch = true ∧
    supports (postSaleNoticeRules sold { notice with individuallyImpracticable := .yes, received := .absent }) exemptNoticeBranch = true ∧
    refutes (postSaleNoticeRules sold { notice with individuallyImpracticable := .yes, received := .absent }) notifyBranch = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (atTime : Moment := assessed) : PackageCase :=
  ⟨"OC-" ++ id, description, findings, atTime.tick?, [], []⟩

private def paymentCases : List PackageCase := [
  scenario "1238-BOTH-SALE-TERMS" "Die Vertragsbedingungen enthalten die Sofortzahlung und die Bestimmung des Rechtsverlusts bei ausbleibender Sofortzahlung."
    (termRules proposed regularTerms),
  scenario "1238-RIGHTS-CLAUSE-OMITTED" "Sofortzahlung wird verlangt. Die Verkaufsbestimmung über Rechtsverlust fehlt ausdrücklich. Die Akte belegt keinen tatsächlichen Zahlungsempfang."
    (termRules proposed { regularTerms with rightsForfeitedIfNotImmediatelyPaid := .no } ++
      purchasePriceRules sold { regularTerms with rightsForfeitedIfNotImmediatelyPaid := .no } paymentUnknown {}),
  scenario "1238-PAYMENT-TERM-OMITTED" "Ein Rechtsverlust ist vorgesehen, die Pflicht zur sofortigen Kaufpreisentrichtung fehlt. Der Kaufpreis wird trotz offenen tatsächlichen Zahlungsempfangs als empfangen behandelt."
    (termRules proposed { regularTerms with immediatePaymentRequired := .no } ++
      purchasePriceRules sold { regularTerms with immediatePaymentRequired := .no } paymentUnknown {}),
  scenario "1238-TERMS-FOR-OTHER-SALE" "Die Einzelheiten der vorgelegten Bedingungen betreffen eine andere Verwertungsakte."
    (purchasePriceRules sold { regularTerms with sale := "Anderer Verkauf", immediatePaymentRequired := .no } paymentUnknown {}),
  scenario "1238-PRICE-ACTUALLY-PAID" "Der volle Kaufpreis wurde dem Pfandgläubiger unmittelbar nach Zuschlag tatsächlich gezahlt."
    (purchasePriceRules sold regularTerms actuallyPaid noInvocation),
  scenario "1238-NO-PAYMENT-AND-NO-TIMELY-INVOCATION" "Sofortige Kaufpreiszahlung unterbleibt. Der Vorbehalt wird laut vollständiger Akte bis zum Schluss des Termins nicht ausgeübt."
    (purchasePriceRules sold regularTerms unpaid noInvocation),
  scenario "1238-INVOCATION-IN-TIME" "Nach Zuschlag und unterbliebener Sofortzahlung macht der Gläubiger vor Schluss des Termins vom Rechtsverlustvorbehalt Gebrauch."
    (purchasePriceRules sold regularTerms unpaid ⟨[useOfReservation], .yes⟩),
  scenario "1238-INVOCATION-AFTER-CLOSE" "Es ist nur eine nach Schluss des Termins erhobene Erklärung über den Vorbehalt belegt."
    (purchasePriceRules sold regularTerms unpaid ⟨[{ useOfReservation with effectiveAt := onDay 13 38000 }], .yes⟩),
  scenario "1238-SAME-TIMESTAMP-WITHOUT-PROVEN-ORDER" "Erklärung über den Vorbehalt und Schluss des Termins sind mit derselben Zeitmarke erfasst. Ihre rechtlich maßgebliche Reihenfolge bleibt offen."
    (purchasePriceRules sold regularTerms unpaid ⟨[atAuctionClose], .yes⟩),
  scenario "1238-SAME-TIMESTAMP-WITH-PROVEN-ORDER" "Trotz gleicher Zeitmarke ist die Ausübung vor dem tatsächlichen Schluss des Termins gesondert festgestellt."
    (purchasePriceRules sold regularTerms unpaid ⟨[{ atAuctionClose with precedesClosingAtSameMark := .yes }], .yes⟩),
  scenario "1238-INCOMPLETE-INVOCATION-LEDGER" "Die Nichtzahlung ist festgestellt. Es ist offen, ob alle Erklärungen zum Vorbehalt bis Terminende erfasst sind."
    (purchasePriceRules sold regularTerms unpaid {}),
  scenario "1238-FUTURE-CLOSING-IS-NOT-A-TIME-PROOF" "Im Bewertungszeitpunkt ist die Erklärung beobachtet. Der in der Akte später vermerkte Schluss liegt erst in der Zukunft des historischen Bewertungszeitpunkts."
    (purchasePriceRules liveAssessment regularTerms unpaid ⟨[useOfReservation], .yes⟩) (day 13 36500),
  scenario "1238-RUNNING-AUCTION-INDEPENDENTLY-WITNESSED" "Der Termin war beim beobachteten Gebrauch des Vorbehalts noch im Gang. Eine auf denselben Vorgang bezogene zeitgleiche Beobachtung ist belegt."
    (purchasePriceRules liveAssessment regularTerms unpaid ⟨[useOfReservation], .yes⟩ [observedRunning]) (day 13 36500),
  scenario "1239-PLEDGEE-GETS-AWARD" "Der Pfandgläubiger erhält den Zuschlag. Die Akte enthält noch keinen eigenständigen Nachweis eines tatsächlichen Zahlungsempfangs."
    (purchasePriceRules soldToPledgee regularTerms paymentUnknown {}),
  scenario "1239-TWO-GROUNDS-FOR-SAME-PRICE" "Der Pfandgläubiger erhält den Zuschlag und die Sofortzahlungsbestimmung fehlt. Die beiden Empfangsfiktionen beziehen sich auf denselben Kaufpreis."
    (purchasePriceRules soldToPledgee { regularTerms with immediatePaymentRequired := .no } paymentUnknown {})]

private def bidAndMetalCases : List PackageCase := [
  scenario "1239-PLEDGEE-BIDS" "Ein Gläubigergebot wird vom bei der Versteigerung einschlägigen Pfandgläubiger abgegeben."
    (bidRules proposed auction creditorBid creditorRoles .unknown),
  scenario "1239-OWNER-BIDS-WITHOUT-FUNDS" "Der Eigentümer bietet mit, ohne mit dem Gebot den Betrag zur Verfügung zu stellen."
    (bidRules proposed auction ownerBid ownerRoles (.actuallyMissing .yes)),
  scenario "1239-OWNER-BIDS-WITH-AVAILABLE-FUNDS" "Die Mittel sind schon vor dem Gebot bereitgestellt und stehen bei dessen Abgabe weiterhin zur Verfügung."
    (bidRules proposed auction ownerBid ownerRoles (.offered availableFunds .yes)),
  scenario "1239-OWNER-BID-FUNDS-ARE-LATE" "Die Gebotssumme wird erst nach der Abgabe bereitgestellt. Andere rechtzeitig bereitgestellte Mittel sind ausdrücklich ausgeschlossen."
    (bidRules proposed auction ownerBid ownerRoles (.offered { availableFunds with madeAvailableAt := onDay 13 34100 } .yes)),
  scenario "1239-FUNDING-UNKNOWN" "Ein Eigentümergebot liegt vor. Ob die Gebotssumme mit dem Gebot bereitgestellt wurde, ist offen."
    (bidRules proposed auction ownerBid ownerRoles .unknown),
  scenario "1239-PERSONAL-DEBTOR-BIDS-ON-THIRD-PARTY-PLEDGE" "Der persönliche Schuldner bietet ohne Mittelbereitstellung. Das Pfand steht im Eigentum einer anderen Person und sichert seine persönliche Schuld."
    (bidRules proposed auction personalBid debtorRoles (.actuallyMissing .yes)),
  scenario "1239-THING-DOES-NOT-SECURE-ANOTHERS-DEBT" "Für die betreffende Sache steht fest, dass sie keine fremde Schuld des Bieters im Sinne des § 1239 Abs. 2 Satz 2 sichert."
    (bidRules proposed auction personalBid { debtorRoles with pledgedThingSecuresAnotherPersonsDebtAtBid := .no } (.actuallyMissing .yes)),
  scenario "1240-GOLD-AWARD-EXACTLY-AT-METAL-VALUE" "Der Zuschlag für die als Goldsache eingeordnete Sache erreicht den rechtlich maßgeblichen Goldwert."
    (awardFloorRules sold goldAtAward),
  scenario "1240-SILVER-AWARD-BELOW-METAL-VALUE" "Der Zuschlag für eine Silbersache liegt unter dem rechtlich maßgeblichen Silberwert."
    (awardFloorRules { sold with price := ⟨8400, "Cent"⟩ } silverAtAward),
  scenario "1240-METAL-CURRENCY-COMPARISON-OPEN" "Zuschlag und Metallwert sind in verschiedenen Währungseinheiten angegeben. Ein rechtlich vergleichbarer Betrag fehlt."
    (awardFloorRules sold { goldAtAward with value := ⟨1, "CHF"⟩ }),
  scenario "1240-FREE-HAND-AFTER-INSUFFICIENT-AUCTION" "Der bezeichnete Termin endet ohne genügendes Gebot. Eine zur öffentlichen Versteigerung befugte Person soll die Sache zum aktuellen, jetzt höheren Goldwert aus freier Hand verkaufen."
    (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue freeHand),
  scenario "1240-SUFFICIENT-BID-IN-INCOMPLETE-RECORD" "Ein rechtlich zählendes Gebot erreicht den Metallwert. Weitere Gebote sind möglicherweise noch zu erfassen."
    (freeHandAfterAuctionRules proposed auction ⟨[⟨ownerBid, .yes⟩], .unknown⟩ auctionValue laterValue freeHand),
  scenario "1240-INCOMPLETE-RECORD-ONLY-LOW-BID" "Das einzige bisher erfasste Gebot unterschreitet den Goldwert. Die Akte ist ausdrücklich unvollständig."
    (freeHandAfterAuctionRules proposed auction ⟨[⟨lowBid, .yes⟩], .no⟩ auctionValue laterValue freeHand),
  scenario "1240-DUPLICATE-EFFECTIVENESS-OF-SAME-BID" "Für dieselbe Gebots-ID widersprechen sich die fallrechtlichen Belege dazu, ob dieses ausreichende Gebot gezählt wird."
    (freeHandAfterAuctionRules proposed auction ⟨[⟨ownerBid, .yes⟩, ⟨ownerBid, .no⟩], .yes⟩ auctionValue laterValue freeHand),
  scenario "1240-FREE-HAND-SELLER-LACKS-PUBLIC-AUCTION-AUTHORITY" "Der Termin endet ohne genügendes Gebot, aber die beauftragte Verkaufsperson ist zur öffentlichen Versteigerung nicht befugt."
    (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue
      { freeHand with personAuthorizedToHoldPublicAuctions := .no }),
  scenario "1240-OLD-FLOOR-IS-LOWER-THAN-FREE-HAND-FLOOR" "Der vorgeschlagene freihändige Preis erreicht den früheren Goldwert beim erfolglosen Termin, unterschreitet aber den Wert beim späteren geplanten Verkauf."
    (freeHandAfterAuctionRules proposed auction missedThreshold auctionValue laterValue { freeHand with price := price })]

private def noticeCases : List PackageCase := [
  scenario "1241-OWNER-PROMPTLY-TOLD-SALE-AND-RESULT" "Die Nachricht des Pfandgläubigers erreicht den Eigentümer unverzüglich nach betrachteter Versteigerung und nennt Verkauf und Ergebnis."
    (postSaleNoticeRules sold notice),
  scenario "1241-RESULT-OMITTED-FROM-RECEIVED-MESSAGE" "Der Empfänger erhält die Nachricht über den Verkauf. Die Nachricht enthält ausdrücklich keine Angabe zu dessen Ergebnis."
    (postSaleNoticeRules sold { notice with informsOfTheResultOfThisSale := .no }),
  scenario "1241-OWNERSHIP-UNRESOLVED" "Der Empfänger und tatsächliche Zugang sind belegt. Ob er der für die Benachrichtigung rechtlich maßgebliche Eigentümer ist, bleibt offen."
    (postSaleNoticeRules sold { notice with ownerForPurposeOfNotice := .unknown }),
  scenario "1241-PROMPTNESS-UNRESOLVED" "Verkauf und Ergebnis sind dem Eigentümer mitgeteilt. Ob der konkrete Zugang unverzüglich war, bleibt offen."
    (postSaleNoticeRules sold { notice with timelyUnderConcreteCircumstances := .unknown }),
  scenario "1241-IMPRACTICABLE-PERSONAL-NOTICE" "Die konkrete Benachrichtigung ist nachweisbar untunlich und unterbleibt tatsächlich."
    (postSaleNoticeRules sold { notice with individuallyImpracticable := .yes, received := .absent })]

def package : Package :=
  ⟨"ordinary-pledge-sale-completion", "Kaufpreis, Mitbieten, Metallwert und Verkaufsbenachrichtigung nach §§ 1238–1241 BGB",
    paymentCases ++ bidAndMetalCases ++ noticeCases⟩

end GermanLegalLean.BGB.OrdinaryPledgeSaleCompletion
