import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerClosingNote

open BGB.AvoidanceGrounds (Moment Observation)

abbrev dutySource := "hgb.94.1.1.signed-closing-note-for-each-party"
abbrev contentSource := "hgb.94.1.1.transaction-and-special-sale-particulars"
abbrev signatureSource := "hgb.94.2.1.send-for-signature-and-exchange-signed-copies"
abbrev refusalSource := "hgb.94.3.1.prompt-notice-of-refusal"

structure SaleTerms where
  kind : String
  quantity : String
  price : String
  deliveryTime : String
  deriving BEq, Repr

structure Deal where
  left : String
  right : String
  subject : String
  terms : String
  sale : Option SaleTerms
  deriving BEq, Repr

def Deal.complete (d : Deal) : Bool :=
  !d.left.isEmpty && !d.right.isEmpty && d.left != d.right && !d.subject.isEmpty && !d.terms.isEmpty &&
    match d.sale with
    | none => true
    | some s => !s.kind.isEmpty && !s.quantity.isEmpty && !s.price.isEmpty && !s.deliveryTime.isEmpty

structure Note where
  contents : Deal
  signedBy : String
  deriving Repr

def Note.recordsDeal (n : Note) (d : Deal) : Guard :=
  .check "Die Schlußnote gibt beide Parteien, Gegenstand und Bedingungen sowie alle einschlägigen Verkaufsangaben richtig an"
    (n.contents.complete && n.contents == d)

structure Dispensation where
  leftWaived : Evidence
  rightWaived : Evidence
  localUsageForGoodsKind : Evidence
  deriving Repr

def Dispensation.applies (d : Dispensation) (source : String) : Guard := .any [
  .all [.fact "Die erste Partei hat die Pflicht erlassen" d.leftWaived [source],
        .fact "Die zweite Partei hat die Pflicht erlassen" d.rightWaived [source]],
  .fact "Für die einschlägige Warengattung entbindet der Ortsgebrauch von dieser Pflicht"
    d.localUsageForGoodsKind [source]]

structure Copy where
  note : Note
  toParty : String
  served : Observation
  withoutCulpableDelay : Evidence
  forSignature : Evidence
  deriving Repr

structure Forwarding where
  note : Note
  toParty : String
  signedByParty : String
  signed : Observation
  sent : Observation
  deriving Repr

inductive RefusalKind where
  | acceptance | signature
  deriving Repr

structure Refusal where
  party : String
  kind : RefusalKind
  concernsNote : Evidence
  occurred : Observation
  notifiedParty : String
  notified : Observation
  notifiedWithoutCulpableDelay : Evidence
  deriving Repr

structure Review where
  status : BrokerStatus.Review
  deal : Deal
  concluded : Observation
  dispensation : Dispensation
  immediatePerformanceAgreed : Evidence
  copies : List Copy
  forwardings : List Forwarding
  refusal : Option Refusal
  deriving Repr

def afterEvent (first second : Observation) (asOf : Moment) (source : String) : Guard := .all [
  first.seen asOf "Das Ausgangsereignis liegt bis zum Stichtag vor" [source],
  second.seen asOf "Das Folgeereignis liegt bis zum Stichtag vor" [source],
  match first.when?, second.when? with
  | some a, some b => .check "Das Folgeereignis liegt frühestens beim Ausgangsereignis" (a.noLaterThan b)
  | _, _ => .fact "Die zeitliche Reihenfolge der Ereignisse ist offen" .unknown [source]]

def Review.noteDue (r : Review) : Guard := .all [
  r.status.hasBrokerStatus,
  .deny r.status.retailGoods,
  .check "Der Auftraggeber ist Partei des vermittelten Vertrags"
    (r.deal.left != r.deal.right && (r.status.client == r.deal.left || r.status.client == r.deal.right)),
  r.concluded.seen r.status.assessment.asOf "Das vermittelte Geschäft ist abgeschlossen" [dutySource],
  .deny (r.dispensation.applies dutySource)]

def Copy.validFor (c : Copy) (r : Review) (party : String) : Guard := .all [
  .check "Der Makler hat die an diese Partei gerichtete Schlußnote unterzeichnet"
    (c.toParty == party && c.note.signedBy == r.status.assessment.subject),
  c.note.recordsDeal r.deal,
  afterEvent r.concluded c.served r.status.assessment.asOf dutySource,
  .fact "Zustellung an diese Partei erfolgte ohne schuldhaftes Zögern" c.withoutCulpableDelay [dutySource]]

def Review.eachCopy (r : Review) (test : Copy → String → Guard) : Guard := .all [
  .any (r.copies.map (fun c => test c r.deal.left)),
  .any (r.copies.map (fun c => test c r.deal.right))]

def Review.recordsAllTerms (r : Review) : Guard := .all [
  r.noteDue,
  r.eachCopy (fun c party => .all [
    .check "Die Ausfertigung ist für die betreffende Partei bestimmt" (c.toParty == party),
    c.note.recordsDeal r.deal])]

def Review.deliveredBoth (r : Review) : Guard :=
  .all [r.noteDue, r.eachCopy (fun c party => c.validFor r party)]

def Review.signatureExchangeDue (r : Review) : Guard := .all [
  r.noteDue,
  .deny (.fact "Die Parteien haben sofortige Erfüllung vereinbart" r.immediatePerformanceAgreed [signatureSource])]

def Review.submittedForSignatures (r : Review) : Guard := .all [
  r.signatureExchangeDue,
  r.eachCopy (fun c party => .all [
    c.validFor r party, .fact "Zustellung zur Unterschrift" c.forSignature [signatureSource]])]

def Forwarding.validFor (f : Forwarding) (r : Review) (recipient signer : String) : Guard := .all [
  f.note.recordsDeal r.deal,
  .check "Die für die eine Partei bestimmte Note trägt die Unterschrift der anderen Partei und des Maklers"
    (f.toParty == recipient && f.signedByParty == signer && f.note.signedBy == r.status.assessment.subject),
  afterEvent r.concluded f.signed r.status.assessment.asOf signatureSource,
  afterEvent f.signed f.sent r.status.assessment.asOf signatureSource]

def Review.exchangedSignedNotes (r : Review) : Guard := .all [
  r.signatureExchangeDue,
  .any (r.forwardings.map (fun f => f.validFor r r.deal.left r.deal.right)),
  .any (r.forwardings.map (fun f => f.validFor r r.deal.right r.deal.left))]

def Review.refusalNoticeDue (r : Review) : Guard :=
  match r.refusal with
  | none => .bottom
  | some f => .all [
    r.status.hasBrokerStatus, .deny r.status.retailGoods,
    .check "Auftraggeber und verweigernde Partei gehören zum konkreten Geschäft"
      (r.deal.left != r.deal.right && (r.status.client == r.deal.left || r.status.client == r.deal.right) &&
        (f.party == r.deal.left || f.party == r.deal.right)),
    .fact "Die Partei verweigert Annahme oder Unterschrift der konkreten Schlußnote" f.concernsNote [refusalSource],
    afterEvent r.concluded f.occurred r.status.assessment.asOf refusalSource]

def Review.notifiedOtherParty (r : Review) : Guard :=
  match r.refusal with
  | none => .bottom
  | some f => .all [
    r.refusalNoticeDue,
    .check "Die Anzeige ist an die andere Vertragspartei gerichtet"
      ((f.party == r.deal.left && f.notifiedParty == r.deal.right) ||
       (f.party == r.deal.right && f.notifiedParty == r.deal.left)),
    afterEvent f.occurred f.notified r.status.assessment.asOf refusalSource,
    .fact "Die Mitteilung erfolgt ohne schuldhaftes Zögern" f.notifiedWithoutCulpableDelay [refusalSource]]

end GermanLegalLean.HGB.BrokerClosingNote
