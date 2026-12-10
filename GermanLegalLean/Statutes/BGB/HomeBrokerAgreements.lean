import GermanLegalLean.Statutes.BGB.BrokerFees
import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.HomeBrokerAgreements

open BrokerFees (fact gap ordered)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)
open ConsumerContractScope (RoleEvidence)

abbrev formSource := "bgb.656a.1.text-form-for-brokerage-for-a-purchase-of-a-flat-or-single-family-house"
abbrev buyerSource := "bgb.656b.1.restriction-of-cost-sharing-rules-to-consumer-purchases"
abbrev equalSource := "bgb.656c.1.1.two-promised-fees-have-to-match"
abbrev freeSource := "bgb.656c.1.2.free-brokerage-on-one-side-excludes-a-fee-on-the-other"
abbrev releaseSource := "bgb.656c.1.3.waiver-also-benefits-the-other-customer"
abbrev protectionSource := "bgb.656c.1.4.waiver-effect-cannot-be-contracted-around"
abbrev invalidSource := "bgb.656c.2.1.deviating-brokerage-contract-is-ineffective"
abbrev forfeitureSource := "bgb.656c.2.2.section-654-remains-applicable"

structure PurchaseKey where
  contract : String
  property : String
  buyer : String
  seller : String
  broker : String
  deriving BEq, Repr

def PurchaseKey.intentIdentified (k : PurchaseKey) : Bool :=
  !k.contract.isEmpty && !k.property.isEmpty && !k.broker.isEmpty &&
    k.broker != k.buyer && k.broker != k.seller &&
    (k.buyer.isEmpty || k.seller.isEmpty || k.buyer != k.seller)

def PurchaseKey.compatibleIntent (a b : PurchaseKey) : Bool :=
  a.contract == b.contract && a.property == b.property && a.broker == b.broker &&
    (a.buyer.isEmpty || b.buyer.isEmpty || a.buyer == b.buyer) &&
    (a.seller.isEmpty || b.seller.isEmpty || a.seller == b.seller)

inductive PropertyKind where
  | flat | singleFamilyHome | other | unknown | disputed
  deriving Repr

def PropertyKind.covered (kind : PropertyKind) (source : String) : Guard :=
  match kind with
  | .flat => fact source "Der Gegenstand ist in der konkret geprüften Hinsicht eine Wohnung" .yes
  | .singleFamilyHome => fact source "Der Gegenstand ist in der konkret geprüften Hinsicht ein Einfamilienhaus" .yes
  | .other => fact source "Der Kauf betrifft weder eine Wohnung noch ein Einfamilienhaus" .no
  | .unknown => gap source "Rechtliche Einordnung des Kaufobjekts als Wohnung oder Einfamilienhaus"
  | .disputed => fact source "Rechtliche Einordnung des Kaufobjekts ist streitig" .disputed

structure Purchase where
  key : PurchaseKey
  propertyKind : PropertyKind
  targetsPurchaseForThisProperty : Evidence := .unknown
  conclusion : Occurrence
  consumer : RoleEvidence := .given .unknown
  deriving Repr

def Purchase.scope (p : Purchase) (source : String) : Guard := .all [
  .check "Kaufabsicht, Gegenstand und Makler sind bezeichnet. Bereits bekannte Beteiligte sind voneinander verschieden."
    p.key.intentIdentified,
  p.propertyKind.covered source,
  fact source "Die konkrete Tätigkeit zielt auf den Kauf dieser Immobilie" p.targetsPurchaseForThisProperty]

def Purchase.consumerScope (p : Purchase) (asOf : Tick) (source : String) : Guard := .all [
  p.scope source,p.conclusion.observed asOf "Abschluss des konkret beurteilten Kaufs" [source,buyerSource],
  .check "Beide tatsächlichen Kaufvertragsparteien sind bestimmt" (!p.key.buyer.isEmpty && !p.key.seller.isEmpty),
  p.consumer.guard p.key.buyer p.key.contract p.conclusion.atTime asOf true]

structure Transition where
  relation : String
  origin : Occurrence
  legallyTheRelevantRelation : Evidence := .unknown
  deriving Repr

def newLawDay : Tick := ((⟨date("2020-12-23"),0⟩ : Moment).tick?).getD 0

def Transition.current (t : Transition) (relation : String) (asOf : Tick) (source : String) : Guard :=
  if t.relation != relation || relation.isEmpty then
    gap source "Entstehung des gerade für diese Vorschrift maßgeblichen Rechtsverhältnisses"
  else .all [t.origin.observed asOf "Entstehung dieses Rechtsverhältnisses" [source],
    fact source "Zuordnung des konkreten Rechtsverhältnisses nach Art. 229 § 53 EGBGB"
      t.legallyTheRelevantRelation,
    .check "Entstehung am oder nach dem 23. Dezember 2020" (newLawDay ≤ t.origin.atTime)]

inductive Side where
  | buyer | seller
  deriving BEq, Repr

def Side.person (side : Side) (ref : PurchaseKey) : String :=
  match side with
  | .buyer => ref.buyer
  | .seller => ref.seller

def Side.other : Side → Side
  | .buyer => .seller
  | .seller => .buyer

structure TextDeclaration where
  transaction : PurchaseKey
  brokerage : String
  sender : String
  recipient : String
  sent : Occurrence
  access : Option Access := none
  form : Form.DeclarationFacts
  makesTheRelevantDeclaration : Evidence := .unknown
  deriving Repr

def TextDeclaration.verified (d : TextDeclaration) (p : Purchase) (agreement fromParty toParty : String)
    (asOf : Tick) : Guard × Option Tick :=
  if !(d.transaction.compatibleIntent p.key) || d.brokerage != agreement ||
     d.sender != fromParty || d.recipient != toParty then
    (gap formSource "Zugeordnete eigene Vertragserklärung und Zugang für genau diese beiden Parteien",none)
  else
    let (proof,time) := Access.recorded d.access d.sent.name d.recipient asOf formSource
    let checked := Guard.all [
      d.sent.observed asOf "Abgabe der konkret bezeichneten Maklervertragserklärung" [formSource],
      fact formSource "Das Dokument enthält gerade die rechtlich erforderliche Vertragserklärung" d.makesTheRelevantDeclaration,
      proof,
      match time with
      | some received => .check "Rechtlich festgestellter Zugang liegt zur oder nach der Abgabe" (d.sent.atTime ≤ received)
      | none => gap formSource "Zeitpunkt des rechtlich festgestellten Zugangs",
      Form.textForm {declarations := .single d.form}]
    (checked,if checked.established then time else none)

inductive FormRecord where
  | declarations (first second : TextDeclaration) (firstByCustomer : Bool) (orderIfAtSameTime : Evidence)
      (relevantFormRecordComplete : Evidence := .unknown)
  | orallyOnly (completeForThisAgreement : Evidence)
  | unknown | disputed
  deriving Repr

inductive FeeTerms where
  | paid (amount : Datum Nat) (comparisonBasis : String) (monetaryPromiseIsPartOfTheAgreement : Evidence)
  | free (gratuitousAgreed : Evidence)
  | unknown | disputed
  deriving Repr

def FeeTerms.paidOn (t : FeeTerms) (basis source : String) : Guard × Option Nat :=
  match t with
  | .paid fee reference agreed =>
    if reference != basis || reference.isEmpty then
      (gap source "Bezugsgröße und ursprünglicher Geldbetrag betreffen dieselbe Kauf- und Vergütungsgrundlage",none)
    else
      let g := Guard.all [fact source "Das entgeltliche Lohnversprechen ist für diese Ausgangsverpflichtung festgestellt" agreed,
        fee.checked "Rechtlich bestimmter Geldbetrag auf derselben Vergleichsgrundlage in Cent" [source]
          (fun value => .check "Entgelt ist positiv" (0 < value))]
      (g,if g.established then fee.value? else none)
  | .free confirmed => (fact source "Wirksames entgeltliches Lohnversprechen in der geprüften Akte" (absentEvidence confirmed),none)
  | .unknown => (gap source "Ursprüngliches Lohnversprechen und dessen Umfang",none)
  | .disputed => (fact source "Ursprüngliche Vergütungsabrede ist streitig" .disputed,none)

def FeeTerms.isFree (t : FeeTerms) (source : String) : Guard :=
  match t with
  | .free confirmed => fact source "Für diese Partei wurde rechtlich nachweisbar Unentgeltlichkeit vereinbart" confirmed
  | .paid _ _ confirmed => fact source "Wirksame Unentgeltlichkeit ist in der geprüften Akte vereinbart" (absentEvidence confirmed)
  | .unknown => gap source "Rechtlich festgestellte Unentgeltlichkeit"
  | .disputed => fact source "Unentgeltlichkeit ist streitig" .disputed

structure Contract where
  transaction : PurchaseKey
  id : String
  side : Side
  engagement : Occurrence
  transition : Transition
  form : FormRecord := .unknown
  terms : FeeTerms := .unknown
  formationOtherwiseSettled : Evidence := .unknown
  deriving Repr

def Contract.bound (c : Contract) (p : Purchase) (asOf : Tick) (source : String) : Guard := .all [
  p.scope source,
  .check "Maklervertrag und jeweilige Partei sind genau demselben Kauf zugeordnet"
    (!c.id.isEmpty && !(c.side.person p.key).isEmpty && c.side.person c.transaction == c.side.person p.key &&
      c.transaction.compatibleIntent p.key),
  c.transition.current c.id asOf source,
  c.engagement.observed asOf "Festgestellte Vertragserklärungen der bezeichneten Partei und des Maklers" [source],
  .check "Das maßgebliche Rechtsverhältnis entstand spätestens zu diesem Vertragsschluss"
    (c.transition.origin.atTime ≤ c.engagement.atTime),
  fact source "Der konkrete Auftrag erfasst den Nachweis oder die Vermittlung dieser Kaufgelegenheit"
    c.formationOtherwiseSettled]

def Contract.formRequired (c : Contract) (p : Purchase) (asOf : Tick) : Guard :=
  c.bound p asOf formSource

def Contract.textForm (c : Contract) (p : Purchase) (asOf : Tick) : Guard :=
  let integrity := match c.form with
    | .orallyOnly closed => fact formSource "Eine formgerechte Erklärung ist trotz vollständig geprüfter rein mündlicher Akte vorhanden"
        (absentEvidence closed)
    | .declarations first second firstByCustomer tie closed =>
      let customer := c.side.person p.key
      let (issuer,receiver) := if firstByCustomer then (customer,p.key.broker) else (p.key.broker,customer)
      let (firstResult,firstReceipt) := first.verified p c.id issuer receiver asOf
      let (secondResult,secondReceipt) := second.verified p c.id receiver issuer asOf
      let chronology := match firstReceipt,secondReceipt with
        | some firstAt,some secondAt =>
          if first.sent.name == second.sent.name then
            fact formSource "Zwei einander zugeordnete Erklärungen haben eine unvereinbare gemeinsame Kennung" .disputed
          else if firstAt == second.sent.atTime then
            .all [fact formSource "Abgabe der zweiten Erklärung folgt an derselben Zeitmarke der ersten" tie,
              .check "Der Zugang der zweiten Erklärung folgt dem ersten Zugang" (firstAt ≤ secondAt)]
          else .check "Abgabe der zweiten Erklärung und Zugang sind der vorherigen ersten Erklärung nachgeordnet"
            (firstAt < second.sent.atTime && firstAt ≤ secondAt)
        | _,_ => gap formSource "Beide Zugangszeitpunkte für die Zuordnung von Angebot und Annahme"
      let conclusion := match secondReceipt with
        | some closing => .check "Der belegte Annahmezugang entspricht diesem Vertragsschluss" (closing == c.engagement.atTime)
        | none => gap formSource "Für den Abschluss maßgeblicher Annahmezugang"
      let checked := Guard.all [firstResult,secondResult,chronology,conclusion]
      if closed != .yes && checked.established false then
        fact formSource "Weitere formgerechte Erklärungen in diesem Rechtsverhältnis geprüft" (absentEvidence closed)
      else checked
    | .unknown => gap formSource "Form der wirksamen Erklärungen über den Maklerauftrag"
    | .disputed => fact formSource "Form der Erklärungen ist streitig" .disputed
  .all [c.formRequired p asOf,integrity]

def Contract.invalidForForm (c : Contract) (p : Purchase) (asOf : Tick) : Guard :=
  .all [c.formRequired p asOf,.deny (c.textForm p asOf)]

structure Pair where
  buyer : Contract
  seller : Contract
  comparisonBasis : String
  promisesAssessedAtTheirOriginalEffect : Evidence := .unknown
  deriving Repr

def Pair.linked (pair : Pair) (p : Purchase) (asOf : Tick) (source : String) : Guard := .all [
  p.consumerScope asOf source,
  .check "Beide Akten gehören zu verschiedenen Seiten desselben Kaufs"
    (pair.buyer.side == .buyer && pair.seller.side == .seller && pair.buyer.id != pair.seller.id),
  pair.buyer.bound p asOf source,pair.seller.bound p asOf source,
  fact source "Die ursprünglichen Verpflichtungen werden auf derselben rechtlich geprüften Vergleichsgrundlage beurteilt"
    pair.promisesAssessedAtTheirOriginalEffect]

def Pair.comparePaid (pair : Pair) (p : Purchase) (asOf : Tick) (same : Bool) (source : String) : Guard :=
  let (buyerReady,buyer) := pair.buyer.terms.paidOn pair.comparisonBasis source
  let (sellerReady,seller) := pair.seller.terms.paidOn pair.comparisonBasis source
  .all [pair.linked p asOf source,buyerReady,sellerReady,
    match buyer,seller with
    | some left,some right => .check "Vergleich der gleichzeitig beurteilten anfänglichen Geldverpflichtungen"
        ((left == right) == same)
    | _,_ => gap source "Vergleichbare belegte Geldverpflichtungen beider Parteien"]

def Pair.equalAmounts (pair : Pair) (p : Purchase) (asOf : Tick) : Guard :=
  pair.comparePaid p asOf true equalSource

def Pair.paidDespiteFreeSide (pair : Pair) (p : Purchase) (asOf : Tick) : Guard := .all [
  pair.linked p asOf freeSource,
  .any [
    .all [pair.buyer.terms.isFree freeSource,(pair.seller.terms.paidOn pair.comparisonBasis freeSource).1],
    .all [pair.seller.terms.isFree freeSource,(pair.buyer.terms.paidOn pair.comparisonBasis freeSource).1]
  ]]

def Contract.sameAgreementEvent (a b : Contract) : Bool :=
  a.id == b.id && a.side == b.side && a.transaction.compatibleIntent b.transaction &&
    a.engagement.name == b.engagement.name && a.engagement.atTime == b.engagement.atTime

def Pair.invalidForAllocation (pair : Pair) (candidate : Contract) (p : Purchase) (asOf : Tick) : Guard := .all [
  candidate.bound p asOf invalidSource,
  .check "Die zu überprüfende Vereinbarung ist eine der beiden tatsächlich verglichenen Vereinbarungen"
    (candidate.sameAgreementEvent pair.buyer || candidate.sameAgreementEvent pair.seller),
  .any [pair.comparePaid p asOf false invalidSource,.all [
    pair.paidDespiteFreeSide p asOf,
    ((if candidate.side == .buyer then pair.buyer.terms else pair.seller.terms).paidOn pair.comparisonBasis invalidSource).1]]]

def Contract.forfeitureUnder654 (c : Contract) (p : Purchase) (asOf : Tick) (m : BrokerFees.Mandate)
    (dual : BrokerFees.DualService) : Guard :=
  if m.key.mandate != c.id || m.key.broker != p.key.broker || m.key.client != c.side.person p.key ||
     m.key.otherParty != some (c.side.other.person p.key) || m.key.intendedTransaction != p.key.contract then
    gap forfeitureSource "Verhalten unter dem konkreten mit dieser Kaufvertragspartei geschlossenen Maklervertrag"
  else .all [c.bound p asOf forfeitureSource,dual.forfeits m asOf]

structure FeeReference where
  transaction : PurchaseKey
  creditor : String
  debtor : String
  obligation : String
  balanceBeforeEvent : String
  valuationTime : Tick
  currentUnpaidCents : Datum Nat := .unknown
  currentBalanceIsLegallyEstablished : Evidence := .unknown
  deriving Repr

def FeeReference.balance (f : FeeReference) (p : Purchase) (creditor debtor obligation source : String)
    (valuation : Occurrence) : Guard × Option Nat :=
  if f.transaction != p.key || f.creditor != creditor || f.debtor != debtor ||
     f.obligation != obligation || f.obligation.isEmpty ||
     f.balanceBeforeEvent != valuation.name || f.valuationTime != valuation.atTime then
     (gap source "Forderung, Verpflichtete und offener Zahlbetrag gehören zum konkret bezeichneten Rechtsverhältnis",none)
  else
    let g := Guard.all [fact source "Offener Betrag für genau diese Forderung und diesen Zeitpunkt festgestellt" f.currentBalanceIsLegallyEstablished,
      f.currentUnpaidCents.checked "Aktuell offen gebliebener Betrag in Cent" [source] (fun _ => .top)]
    (g,if g.established then f.currentUnpaidCents.value? else none)

structure Remission where
  transaction : PurchaseKey
  creditor : String
  dischargedParty : String
  originalObligation : String
  granted : Occurrence
  actuallyEffectiveWaiverOfThisClaim : Evidence := .unknown
  forgivenCents : Datum Nat := .unknown
  deriving Repr

def Remission.assess (r : Remission) (p : Purchase) (original other : FeeReference)
    (originalParty originalId otherCreditor otherParty otherId source : String) (asOf : Tick) : Guard × Option Nat :=
  let (ownChecked,ownAtRelease) := original.balance p p.key.broker originalParty originalId source r.granted
  let (otherChecked,otherAtRelease) := other.balance p otherCreditor otherParty otherId source r.granted
  let valid := Guard.all [
    .check "Der Erlass betrifft genau die ausgewiesene ursprüngliche Maklerlohnforderung"
      (r.transaction == p.key && r.creditor == p.key.broker && r.dischargedParty == originalParty &&
        r.originalObligation == originalId && originalId != otherId && originalParty != otherParty),
    r.granted.observed asOf "Wirksamer Erlass im bezeichneten Zeitpunkt" [source],
    fact source "Der Erlassvertrag oder die gleichwertig ermittelte Erlasswirkung gilt für diesen konkreten Maklerlohn"
      r.actuallyEffectiveWaiverOfThisClaim,
    ownChecked,otherChecked,
    r.forgivenCents.checked "Rechtlich belegte Erlasssumme in Cent" [source] (fun amount =>
      match ownAtRelease with
      | some own => .check "Belegter Erlass übersteigt die ursprüngliche offene Schuld nicht" (0 < amount && amount ≤ own)
      | none => gap source "Forderungslage vor dem Erlass")]
  (valid,if valid.established then do
    let prior ← otherAtRelease
    let amount ← r.forgivenCents.value?
    return prior - amount
  else none)

def Pair.linkedRemission (pair : Pair) (p : Purchase) (asOf : Tick) (benefits : Side)
    (r : Remission) (original other : FeeReference) : Guard × Option Nat :=
  let (origin,recipient) := if benefits == .buyer then (pair.seller,pair.buyer) else (pair.buyer,pair.seller)
  let (checked,amount) := r.assess p original other (origin.side.person p.key) origin.id p.key.broker
    (recipient.side.person p.key) recipient.id releaseSource asOf
  let g := Guard.all [pair.equalAmounts p asOf,pair.buyer.textForm p asOf,pair.seller.textForm p asOf,
    checked,
    (if r.granted.name == origin.engagement.name || r.granted.name == recipient.engagement.name then
      fact releaseSource "Erlass und Vertragsschluss teilen widersprüchlich dieselbe Ereigniskennung" .disputed
     else .top),
    .check "Erlass liegt nach dem Abschluss beider betroffenen Maklerverträge"
      (origin.engagement.atTime ≤ r.granted.atTime && recipient.engagement.atTime ≤ r.granted.atTime)]
  (g,if g.established then amount else none)

structure NoRemissionClause where
  transaction : PurchaseKey
  obligation : String
  formed : Occurrence
  purportsToExcludeTheStatutoryRelief : Evidence := .unknown
  deriving Repr

def NoRemissionClause.prohibited (c : NoRemissionClause) (p : Purchase) (relatedId : String) (asOf : Tick) (source : String) : Guard := .all [
  .check "Die Klausel betrifft das Verhältnis, auf das sich der gesetzliche Erlassschutz erstreckt"
    (c.transaction == p.key && c.obligation == relatedId),
  c.formed.observed asOf "Vertragliche Klausel über die Wirkung eines möglichen Erlasses" [source],
  fact source "Die Klausel würde die gesetzliche Begünstigung des anderen Teils durch einen Erlass ausschließen"
    c.purportsToExcludeTheStatutoryRelief]

def Pair.protectsRemission (pair : Pair) (p : Purchase) (asOf : Tick) (side : Side) (clause : NoRemissionClause) : Guard :=
  let c := if side == .buyer then pair.buyer else pair.seller
  .all [pair.linked p asOf protectionSource,clause.prohibited p c.id asOf protectionSource]

end GermanLegalLean.BGB.HomeBrokerAgreements
