import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.BillOfLading

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 513
abbrev issueSource := "hgb.513.1.1.carrier-issues-an-order-bill-to-the-shipper-on-demand"
abbrev plainOrderSource := "hgb.513.1.1.plain-order-means-the-order-of-the-shipper"
abbrev signerSource := "hgb.513.1.2.captain-and-authorised-signers-may-issue-for-the-carrier"
abbrev shipperSource := "hgb.513.2.1.shipper-hands-over-and-is-named-by-the-charterer"
abbrev deemedShipperSource := "hgb.513.2.2.charterer-is-deemed-shipper"
-- § 514
abbrev dueSource := "hgb.514.1.1.bill-is-issued-once-the-goods-are-taken-over"
abbrev confirmSource := "hgb.514.1.2.bill-confirms-receipt-and-binds-the-carrier"
abbrev boardSource := "hgb.514.2.1.board-bill-states-day-and-ship-of-loading"
abbrev receivedSource := "hgb.514.2.2.received-bill-gets-a-board-notation-on-demand"
abbrev copiesSource := "hgb.514.3.1.bill-is-issued-in-the-number-of-originals-demanded"
-- § 515
abbrev nr1Source := "hgb.515.1.nr1.place-and-day-of-issue"
abbrev nr2Source := "hgb.515.1.nr2.name-and-address-of-the-shipper"
abbrev nr3Source := "hgb.515.1.nr3.name-of-the-ship"
abbrev nr4Source := "hgb.515.1.nr4.name-and-address-of-the-carrier"
abbrev nr5Source := "hgb.515.1.nr5.port-of-loading-and-destination"
abbrev nr6Source := "hgb.515.1.nr6.name-and-address-of-the-consignee"
abbrev nr7Source := "hgb.515.1.nr7.kind-and-outward-condition-of-the-goods"
abbrev nr8Source := "hgb.515.1.nr8.measure-count-weight-and-marks"
abbrev nr9Source := "hgb.515.1.nr9.freight-costs-and-payment-note"
abbrev nr10Source := "hgb.515.1.nr10.number-of-originals"
abbrev describedSource := "hgb.515.2.1.description-as-the-shipper-gave-it-in-text-form"
-- § 516
abbrev signSource := "hgb.516.1.1.carrier-signs-the-bill"
abbrev imprintSource := "hgb.516.1.1.printed-or-stamped-signature-suffices"
abbrev electronicSource := "hgb.516.2.1.electronic-record-equals-the-bill"
-- § 517
abbrev presumeSource := "hgb.517.1.1.bill-presumes-the-goods-were-taken-over-as-described"
abbrev containerSource := "hgb.517.1.2.container-contents-presumed-only-if-checked-and-entered"
abbrev silentSource := "hgb.517.1.3.silent-bill-presumes-good-outward-condition"
abbrev reservationSource := "hgb.517.2.1.reservation-removes-the-presumption"
abbrev res1Source := "hgb.517.2.2.nr1.reservation-states-the-condition-of-the-goods"
abbrev res2Source := "hgb.517.2.2.nr2.reservation-names-the-wrong-entry-and-the-right-one"
abbrev res3Source := "hgb.517.2.2.nr3.reservation-gives-the-reason-for-doubt"
abbrev res4Source := "hgb.517.2.2.nr4.reservation-explains-the-lack-of-opportunity-to-check"
-- § 518
abbrev reederSource := "hgb.518.1.reeder-is-entitled-and-bound-instead-of-the-carrier"
-- § 519
abbrev onlyEntitledSource := "hgb.519.1.claims-only-by-the-person-entitled-under-the-bill"
abbrev presumedEntitledSource := "hgb.519.2.legitimate-holder-is-presumed-entitled"
abbrev bearerSource := "hgb.519.3.nr1.bill-payable-to-bearer"
abbrev orderHolderSource := "hgb.519.3.nr2.order-bill-naming-the-holder-or-with-an-unbroken-chain"
abbrev namedHolderSource := "hgb.519.3.nr3.bill-in-the-name-of-the-holder"
-- § 520
abbrev disposalSource := "hgb.520.1.1.right-of-disposal-belongs-to-the-legitimate-holder"
abbrev allCopiesSource := "hgb.520.1.2.instructions-only-against-all-originals"
abbrev refuseInstructionSource := "hgb.520.1.3.no-instruction-of-a-holder-known-not-to-be-entitled"
abbrev instructionLiabilitySource := "hgb.520.2.1.liability-for-instructions-followed-without-all-originals"
abbrev instructionCapSource := "hgb.520.2.2.liability-capped-at-the-amount-for-loss"
-- § 521
abbrev demandSource := "hgb.521.1.1.holder-may-demand-delivery-after-arrival"
abbrev payFreightSource := "hgb.521.1.2.demanding-holder-must-pay-freight-and-remuneration"
abbrev returnSource := "hgb.521.2.1.delivery-only-against-return-of-the-bill-and-payment"
abbrev refuseHolderSource := "hgb.521.2.2.no-delivery-to-a-holder-known-not-to-be-entitled"
abbrev oneOriginalSource := "hgb.521.3.1.delivery-to-the-holder-of-a-single-original"
abbrev severalHoldersSource := "hgb.521.3.2.several-holders-deposit-and-notice"
abbrev saleSource := "hgb.521.3.3.sale-of-deposited-goods"
abbrev wrongDeliverySource := "hgb.521.4.1.liability-for-delivery-to-the-wrong-person"
abbrev wrongCapSource := "hgb.521.4.2.liability-capped-at-the-amount-for-loss"
-- § 522
abbrev objectionSource := "hgb.522.1.1.objections-limited-to-validity-content-and-direct-claims"
abbrev referenceSource := "hgb.522.1.2.agreement-only-referred-to-is-not-content-of-the-bill"
abbrev consigneeBarSource := "hgb.522.2.1.no-rebuttal-against-the-named-consignee"
abbrev thirdBarSource := "hgb.522.2.2.same-against-a-third-party-transferee"
abbrev executingObjectionSource := "hgb.522.3.1.executing-carrier-may-raise-the-same-objections"
abbrev executingRebutSource := "hgb.522.3.2.executing-carrier-may-rebut-for-a-foreign-bill"
-- § 523
abbrev infoLiabilitySource := "hgb.523.1.1.liability-for-missing-or-wrong-entries-and-reservations"
abbrev goodConditionSource := "hgb.523.1.2.liability-for-silence-on-damaged-goods"
abbrev excuseSource := "hgb.523.1.3.no-liability-without-knowledge-or-duty-to-know"
abbrev strictSource := "hgb.523.2.1.liability-without-fault-for-premature-board-entries"
abbrev reederLiabilitySource := "hgb.523.3.1.reeder-also-liable-for-a-wrong-carrier-name"
abbrev reederExcuseSource := "hgb.523.3.2.reeder-excused-without-knowledge-of-the-issuer"
abbrev capSource := "hgb.523.4.1.liability-capped-at-the-amount-for-loss"
-- § 524
abbrev traditionSource := "hgb.524.1.issue-to-the-named-consignee-equals-delivery-of-the-goods"
abbrev traditionThirdSource := "hgb.524.2.transfer-to-a-third-party-equals-delivery-of-the-goods"
-- § 525
abbrev deviationSource := "hgb.525.1.1.deviating-clause-effective-only-under-section-512"
abbrev clauseBarSource := "hgb.525.1.2.carrier-cannot-rely-on-a-detrimental-clause-against-transferees"
abbrev clauseExceptionSource := "hgb.525.1.3.exception-for-section-512-paragraph-2-nr-1"
-- § 526
abbrev waybillSource := "hgb.526.1.1.carrier-may-issue-a-waybill-if-no-bill-was-issued"
abbrev waybillContentSource := "hgb.526.1.2.waybill-content-follows-section-515"
abbrev waybillProofSource := "hgb.526.2.1.waybill-proves-contract-content-and-takeover"
abbrev waybillPresumeSource := "hgb.526.2.2.section-517-applies-to-the-waybill"
abbrev waybillSignSource := "hgb.526.3.1.carrier-signs-the-waybill"
abbrev waybillElectronicSource := "hgb.526.4.1.electronic-record-equals-the-waybill"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Wahl des Abladers nach § 513 Absatz 1 Satz 1. -/
inductive Choice where
  | shipper | consignee | plain | undecided
  deriving BEq, DecidableEq, Repr

inductive Objection where
  | validity | content | direct | other
  deriving BEq, DecidableEq, Repr

/-- Die zehn Angaben nach § 515 Absatz 1 (beim Seefrachtbrief mit dem Befrachter an Stelle des Abladers). -/
structure Items where
  placeDay : Evidence := .unknown
  shipper : Evidence := .unknown
  ship : Evidence := .unknown
  carrier : Evidence := .unknown
  ports : Evidence := .unknown
  consignee : Evidence := .unknown
  goodsKind : Evidence := .unknown
  goodsMeasure : Evidence := .unknown
  freight : Evidence := .unknown
  copies : Evidence := .unknown
  deriving Repr

/-- Inhalt eines Vorbehalts nach § 517 Absatz 2 Satz 2. -/
structure Reservation where
  condition : Evidence := .unknown
  wrongEntry : Evidence := .unknown
  reason : Evidence := .unknown
  noChance : Evidence := .unknown
  deriving Repr

structure Claim where
  subject : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  seaContract : Evidence := .unknown
  -- § 513
  shipperDemands : Evidence := .unknown
  deviatingAgreement : Evidence := .unknown
  choice : Choice := .undecided
  captainSigns : Evidence := .unknown
  authorisedSigns : Evidence := .unknown
  handedOver : Evidence := .unknown
  namedByCharterer : Evidence := .unknown
  handedByNamed : Evidence := .unknown
  -- § 514
  goodsTaken : Evidence := .unknown
  billIssued : Evidence := .unknown
  onBoard : Evidence := .unknown
  receivedForShipment : Evidence := .unknown
  statesDay : Evidence := .unknown
  statesShip : Evidence := .unknown
  demandsNotation : Evidence := .unknown
  noted : Evidence := .unknown
  copiesDemanded : Nat := 0
  copiesIssued : Nat := 0
  -- § 515
  items : Items := {}
  communicatedText : Evidence := .unknown
  demandsAsCommunicated : Evidence := .unknown
  enteredAsCommunicated : Evidence := .unknown
  -- § 516
  handSigned : Evidence := .unknown
  imprintSigned : Evidence := .unknown
  electronicRecord : Evidence := .unknown
  sameFunctions : Evidence := .unknown
  authentic : Evidence := .unknown
  integral : Evidence := .unknown
  -- § 517
  described : Evidence := .unknown
  closedContainer : Evidence := .unknown
  contentsChecked : Evidence := .unknown
  conditionStated : Evidence := .unknown
  reservationEntered : Evidence := .unknown
  reservation : Reservation := {}
  -- § 518
  carrierNamed : Evidence := .unknown
  namedIsCarrier : Evidence := .unknown
  -- § 519
  bearerForm : Evidence := .unknown
  orderForm : Evidence := .unknown
  namesHolder : Evidence := .unknown
  endorsementChain : Evidence := .unknown
  namedForm : Evidence := .unknown
  holdsBill : Evidence := .unknown
  assertedByEntitled : Evidence := .unknown
  -- § 520
  instructionGiven : Evidence := .unknown
  allCopiesPresented : Evidence := .unknown
  instructionFollowed : Evidence := .unknown
  knewNotEntitled : Evidence := .unknown
  damageToEntitled : Evidence := .unknown
  damageCents : Nat := 0
  lossCents : Nat := 0
  -- § 521
  arrived : Evidence := .unknown
  demandsDelivery : Evidence := .unknown
  returned : Evidence := .unknown
  paid : Evidence := .unknown
  holdersReporting : Nat := 0
  deposited : Evidence := .unknown
  notified : Evidence := .unknown
  perishable : Evidence := .unknown
  stateJustifiesSale : Evidence := .unknown
  disproportionateCost : Evidence := .unknown
  delivered : Evidence := .unknown
  -- § 522
  objectionRaised : Evidence := .unknown
  objection : Objection := .other
  basedOnReference : Evidence := .unknown
  issuedToConsignee : Evidence := .unknown
  transferredToThird : Evidence := .unknown
  knewIncorrect : Evidence := .unknown
  againstExecuting : Evidence := .unknown
  issuedByExecuting : Evidence := .unknown
  -- § 523
  entriesWrong : Evidence := .unknown
  goodsNotInGoodCondition : Evidence := .unknown
  carrierKnewOrShould : Evidence := .unknown
  boardBeforeTakeover : Evidence := .unknown
  notationBeforeLoading : Evidence := .unknown
  carrierNameWrong : Evidence := .unknown
  issuerKnewOrShould : Evidence := .unknown
  -- § 524
  carrierHasGoods : Evidence := .unknown
  -- § 525
  deviatesInBill : Evidence := .unknown
  cond512 : Evidence := .unknown
  toDetriment : Evidence := .unknown
  art512Nr1 : Evidence := .unknown
  -- § 526
  waybillIssued : Evidence := .unknown
  counterProof : Evidence := .unknown
  deriving Repr

def Claim.under (a : Claim) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Der Stückgutfrachtvertrag im Seehandel unterliegt den Vorschriften des Unterabschnitts" a.seaContract [source]]

def Claim.bill (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Ein Konnossement ist ausgestellt" a.billIssued [source]]

def Claim.waybill (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Ein Seefrachtbrief ist ausgestellt" a.waybillIssued [source]]

def Claim.signer (a : Claim) (source : String) : Guard :=
  .any [.fact "Der Kapitän stellt das Konnossement aus" a.captainSigns [source],
        .fact "Ein anderer zur Zeichnung für den Reeder Befugter stellt das Konnossement aus" a.authorisedSigns [source]]

/-! ### § 513: Anspruch auf Ausstellung -/

def Claim.issueDuty (a : Claim) : Guard := .all [
  a.under issueSource,
  .fact "Der Ablader verlangt ein Konnossement" a.shipperDemands [issueSource],
  .deny (.fact "Im Stückgutfrachtvertrag ist etwas Abweichendes vereinbart" a.deviatingAgreement [issueSource]),
  .check "Der Ablader hat eine der drei Ausstellungsarten gewählt" (a.choice != .undecided)]

def Claim.noIssueDuty (a : Claim) : Guard := .all [
  a.under issueSource,
  .any [.deny (.fact "Der Ablader verlangt ein Konnossement" a.shipperDemands [issueSource]),
        .fact "Im Stückgutfrachtvertrag ist etwas Abweichendes vereinbart" a.deviatingAgreement [issueSource]]]

def Claim.plainOrder (a : Claim) : Guard := .all [
  a.under plainOrderSource,
  .check "Das Konnossement ist lediglich an Order gestellt" (a.choice == .plain)]

def Claim.signerMay (a : Claim) : Guard := .all [a.under signerSource, a.signer signerSource]

def Claim.signerMayNot (a : Claim) : Guard := .all [
  a.under signerSource,
  .deny (.fact "Der Kapitän stellt das Konnossement aus" a.captainSigns [signerSource]),
  .deny (.fact "Ein anderer zur Zeichnung für den Reeder Befugter stellt das Konnossement aus" a.authorisedSigns [signerSource])]

def Claim.isShipper (a : Claim) : Guard := .all [
  a.under shipperSource,
  .fact "Das Gut ist dem Verfrachter zur Beförderung übergeben" a.handedOver [shipperSource],
  .fact "Ein Ablader ist vom Befrachter zur Eintragung benannt" a.namedByCharterer [shipperSource],
  .fact "Der benannte Ablader übergibt das Gut" a.handedByNamed [shipperSource]]

def Claim.deemedShipper (a : Claim) : Guard := .all [
  a.under deemedShipperSource,
  .fact "Das Gut ist dem Verfrachter zur Beförderung übergeben" a.handedOver [deemedShipperSource],
  .any [.deny (.fact "Ein Ablader ist vom Befrachter zur Eintragung benannt" a.namedByCharterer [deemedShipperSource]),
        .deny (.fact "Der benannte Ablader übergibt das Gut" a.handedByNamed [deemedShipperSource])]]

/-! ### § 514: Bord- und Übernahmekonnossement -/

def Claim.issueDue (a : Claim) : Guard := .all [
  a.under dueSource,
  .fact "Der Verfrachter hat das Gut übernommen" a.goodsTaken [dueSource],
  .fact "Der Ablader verlangt ein Konnossement" a.shipperDemands [dueSource]]

def Claim.notYetDue (a : Claim) : Guard := .all [
  a.under dueSource,
  .deny (.fact "Der Verfrachter hat das Gut übernommen" a.goodsTaken [dueSource])]

def Claim.confirms (a : Claim) : Guard := .all [
  a.bill confirmSource,
  .fact "Der Verfrachter hat das Gut übernommen" a.goodsTaken [confirmSource]]

def Claim.confirmsWithoutGoods (a : Claim) : Guard := .all [
  a.bill confirmSource,
  .deny (.fact "Der Verfrachter hat das Gut übernommen" a.goodsTaken [confirmSource])]

def Claim.boardBill (a : Claim) : Guard := .all [
  a.bill boardSource,
  .fact "Das Gut ist an Bord genommen" a.onBoard [boardSource],
  .deny (.fact "Das Konnossement wurde vor dem Anbordnehmen ausgestellt" a.receivedForShipment [boardSource]),
  .fact "Das Konnossement gibt an, wann das Gut an Bord genommen wurde" a.statesDay [boardSource],
  .fact "Das Konnossement gibt an, in welches Schiff das Gut an Bord genommen wurde" a.statesShip [boardSource]]

def Claim.boardBillDefective (a : Claim) : Guard := .all [
  a.bill boardSource,
  .fact "Das Gut ist an Bord genommen" a.onBoard [boardSource],
  .deny (.fact "Das Konnossement wurde vor dem Anbordnehmen ausgestellt" a.receivedForShipment [boardSource]),
  .any [.deny (.fact "Das Konnossement gibt an, wann das Gut an Bord genommen wurde" a.statesDay [boardSource]),
        .deny (.fact "Das Konnossement gibt an, in welches Schiff das Gut an Bord genommen wurde" a.statesShip [boardSource])]]

def Claim.notationOwed (a : Claim) : Guard := .all [
  a.bill receivedSource,
  .fact "Das Konnossement wurde vor dem Anbordnehmen ausgestellt" a.receivedForShipment [receivedSource],
  .fact "Das Gut ist inzwischen an Bord genommen" a.onBoard [receivedSource],
  .fact "Der Ablader verlangt den Bordvermerk" a.demandsNotation [receivedSource]]

def Claim.notationMissing (a : Claim) : Guard := .all [
  a.notationOwed,
  .deny (.fact "Der Bordvermerk ist eingetragen" a.noted [receivedSource])]

def Claim.copiesRight (a : Claim) : Guard := .all [
  a.bill copiesSource,
  .check "Der Ablader hat eine Zahl von Originalen gefordert" (a.copiesDemanded > 0),
  .check "Die Zahl der Ausfertigungen entspricht der geforderten" (a.copiesIssued == a.copiesDemanded)]

def Claim.copiesWrong (a : Claim) : Guard := .all [
  a.bill copiesSource,
  .check "Der Ablader hat eine Zahl von Originalen gefordert" (a.copiesDemanded > 0),
  .check "Die Zahl der Ausfertigungen weicht von der geforderten ab" (a.copiesIssued != a.copiesDemanded)]

/-! ### § 515: Inhalt -/

/-- Kennung, Bezeichnung, Beleg und Quelle der zehn Angaben. -/
def Claim.itemList (a : Claim) : List (String × String × Evidence × String) :=
  [("content-nr1", "Ort und Tag der Ausstellung", a.items.placeDay, nr1Source),
   ("content-nr2", "Name und Anschrift des Abladers", a.items.shipper, nr2Source),
   ("content-nr3", "Name des Schiffes", a.items.ship, nr3Source),
   ("content-nr4", "Name und Anschrift des Verfrachters", a.items.carrier, nr4Source),
   ("content-nr5", "Abladungshafen und Bestimmungsort", a.items.ports, nr5Source),
   ("content-nr6", "Name und Anschrift des Empfängers und etwaige Meldeadresse", a.items.consignee, nr6Source),
   ("content-nr7", "Art des Gutes und äußerlich erkennbare Verfassung und Beschaffenheit", a.items.goodsKind, nr7Source),
   ("content-nr8", "Maß, Zahl oder Gewicht und Merkzeichen des Gutes", a.items.goodsMeasure, nr8Source),
   ("content-nr9", "Fracht, bis zur Ablieferung anfallende Kosten und Vermerk über die Frachtzahlung", a.items.freight, nr9Source),
   ("content-nr10", "Zahl der Ausfertigungen", a.items.copies, nr10Source)]

def Claim.item (a : Claim) (label : String) (e : Evidence) (source : String) : Guard := .all [
  a.bill source,
  .fact (label ++ " ist angegeben") e [source]]

def Claim.contentComplete (a : Claim) : Guard :=
  .all (a.itemList.map fun (_, l, e, s) => a.item l e s)

def Claim.contentGap (a : Claim) : Guard := .all [
  a.bill nr1Source,
  .any (a.itemList.map fun (_, l, e, s) => .deny (.fact (l ++ " ist angegeben") e [s]))]

def Claim.descriptionOwed (a : Claim) : Guard := .all [
  a.bill describedSource,
  .fact "Der Ablader verlangt die Aufnahme seiner Angaben" a.demandsAsCommunicated [describedSource],
  .fact "Der Ablader hat die Angaben vor der Übernahme in Textform mitgeteilt" a.communicatedText [describedSource]]

def Claim.descriptionKept (a : Claim) : Guard := .all [
  a.descriptionOwed,
  .fact "Die Angaben sind wie mitgeteilt aufgenommen" a.enteredAsCommunicated [describedSource]]

def Claim.descriptionDeviates (a : Claim) : Guard := .all [
  a.descriptionOwed,
  .deny (.fact "Die Angaben sind wie mitgeteilt aufgenommen" a.enteredAsCommunicated [describedSource])]

/-! ### § 516: Form -/

def Claim.signed (a : Claim) : Guard := .all [
  a.bill signSource,
  .any [.fact "Der Verfrachter hat eigenhändig unterzeichnet" a.handSigned [signSource],
        .fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [signSource]]]

def Claim.imprintSuffices (a : Claim) : Guard := .all [
  a.bill imprintSource,
  .deny (.fact "Der Verfrachter hat eigenhändig unterzeichnet" a.handSigned [imprintSource]),
  .fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [imprintSource]]

def Claim.unsigned (a : Claim) : Guard := .all [
  a.bill signSource,
  .deny (.fact "Der Verfrachter hat eigenhändig unterzeichnet" a.handSigned [signSource]),
  .deny (.fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [signSource])]

def Claim.recordEquals (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Eine elektronische Aufzeichnung liegt vor" a.electronicRecord [source],
  .fact "Sie erfüllt dieselben Funktionen" a.sameFunctions [source],
  .fact "Die Authentizität ist gewahrt" a.authentic [source],
  .fact "Die Integrität ist gewahrt" a.integral [source]]

def Claim.recordFails (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Eine elektronische Aufzeichnung liegt vor" a.electronicRecord [source],
  .any [.deny (.fact "Sie erfüllt dieselben Funktionen" a.sameFunctions [source]),
        .deny (.fact "Die Authentizität ist gewahrt" a.authentic [source]),
        .deny (.fact "Die Integrität ist gewahrt" a.integral [source])]]

/-! ### § 517: Beweiskraft -/

def Claim.resAny (a : Claim) (source : String) : Guard :=
  .any [.fact "Der Vorbehalt gibt die Verfassung oder Beschaffenheit des Gutes bei der Übernahme an" a.reservation.condition [source],
        .fact "Der Vorbehalt nennt die unrichtige Angabe und die richtige" a.reservation.wrongEntry [source],
        .fact "Der Vorbehalt nennt den Grund für die Annahme der Unrichtigkeit" a.reservation.reason [source],
        .fact "Der Vorbehalt erklärt die fehlende Gelegenheit zur Nachprüfung" a.reservation.noChance [source]]

def Claim.resEffective (a : Claim) (source : String) : Guard := .all [
  .fact "Der Verfrachter hat einen Vorbehalt eingetragen" a.reservationEntered [source],
  a.resAny source]

def Claim.presumesFor (a : Claim) (doc : Guard) (source : String) : Guard := .all [
  doc,
  .fact "Das Gut ist nach § 515 Absatz 1 Nummer 7 und 8 beschrieben" a.described [source],
  .any [.deny (.fact "Die Beschreibung bezieht sich auf den Inhalt eines geschlossenen Lademittels" a.closedContainer [source]),
        .fact "Der Inhalt wurde vom Verfrachter überprüft und das Ergebnis eingetragen" a.contentsChecked [source]],
  .deny (a.resEffective source)]

def Claim.presumes (a : Claim) : Guard := a.presumesFor (a.bill presumeSource) presumeSource

def Claim.containerPresumes (a : Claim) : Guard := .all [
  a.bill containerSource,
  .fact "Die Beschreibung bezieht sich auf den Inhalt eines geschlossenen Lademittels" a.closedContainer [containerSource],
  .fact "Der Inhalt wurde vom Verfrachter überprüft und das Ergebnis eingetragen" a.contentsChecked [containerSource]]

def Claim.containerNoPresumption (a : Claim) : Guard := .all [
  a.bill containerSource,
  .fact "Die Beschreibung bezieht sich auf den Inhalt eines geschlossenen Lademittels" a.closedContainer [containerSource],
  .deny (.fact "Der Inhalt wurde vom Verfrachter überprüft und das Ergebnis eingetragen" a.contentsChecked [containerSource])]

def Claim.silentPresumes (a : Claim) : Guard := .all [
  a.bill silentSource,
  .deny (.fact "Das Konnossement enthält eine Angabe über die äußerlich erkennbare Verfassung" a.conditionStated [silentSource]),
  .deny (a.resEffective silentSource)]

def Claim.reservationRemoves (a : Claim) : Guard := .all [
  a.bill reservationSource,
  a.resEffective reservationSource]

def Claim.reservationInvalid (a : Claim) : Guard := .all [
  a.bill reservationSource,
  .fact "Der Verfrachter hat einen Vorbehalt eingetragen" a.reservationEntered [reservationSource],
  .deny (a.resAny reservationSource)]

def Claim.resNr (a : Claim) (e : Evidence) (label source : String) : Guard := .all [
  a.bill source,
  .fact "Der Verfrachter hat einen Vorbehalt eingetragen" a.reservationEntered [source],
  .fact label e [source]]

/-! ### § 518: Reeder -/

def Claim.reederBound (a : Claim) : Guard := .all [
  a.bill reederSource,
  a.signer reederSource,
  .any [.deny (.fact "Der Verfrachter ist im Konnossement angegeben" a.carrierNamed [reederSource]),
        .deny (.fact "Die als Verfrachter angegebene Person ist der Verfrachter" a.namedIsCarrier [reederSource])]]

def Claim.reederNotBound (a : Claim) : Guard := .all [
  a.bill reederSource,
  a.signer reederSource,
  .fact "Der Verfrachter ist im Konnossement angegeben" a.carrierNamed [reederSource],
  .fact "Die als Verfrachter angegebene Person ist der Verfrachter" a.namedIsCarrier [reederSource]]

/-! ### § 519: Legitimation -/

def Claim.legitNr1 (a : Claim) : Guard := .all [
  a.bill bearerSource,
  .fact "Das Konnossement lautet auf den Inhaber" a.bearerForm [bearerSource],
  .fact "Der Besitzer hat das Konnossement" a.holdsBill [bearerSource]]

def Claim.legitNr2 (a : Claim) : Guard := .all [
  a.bill orderHolderSource,
  .fact "Das Konnossement lautet an Order" a.orderForm [orderHolderSource],
  .any [.fact "Das Konnossement benennt den Besitzer als Empfänger" a.namesHolder [orderHolderSource],
        .fact "Der Besitzer ist durch eine ununterbrochene Reihe von Indossamenten ausgewiesen" a.endorsementChain [orderHolderSource]],
  .fact "Der Besitzer hat das Konnossement" a.holdsBill [orderHolderSource]]

def Claim.legitNr3 (a : Claim) : Guard := .all [
  a.bill namedHolderSource,
  .fact "Das Konnossement lautet auf den Namen des Besitzers" a.namedForm [namedHolderSource],
  .fact "Der Besitzer hat das Konnossement" a.holdsBill [namedHolderSource]]

def Claim.legitimate (a : Claim) : Guard := .any [a.legitNr1, a.legitNr2, a.legitNr3]

def Claim.presumedEntitled (a : Claim) : Guard := .all [
  a.bill presumedEntitledSource,
  .any [.fact "Das Konnossement lautet auf den Inhaber" a.bearerForm [presumedEntitledSource],
        .fact "Das Konnossement lautet an Order" a.orderForm [presumedEntitledSource],
        .fact "Das Konnossement lautet auf den Namen des Besitzers" a.namedForm [presumedEntitledSource]],
  a.legitimate]

def Claim.assertionAllowed (a : Claim) : Guard := .all [
  a.bill onlyEntitledSource,
  .fact "Der aus dem Konnossement Berechtigte macht den Anspruch geltend" a.assertedByEntitled [onlyEntitledSource]]

def Claim.assertionBarred (a : Claim) : Guard := .all [
  a.bill onlyEntitledSource,
  .deny (.fact "Der aus dem Konnossement Berechtigte macht den Anspruch geltend" a.assertedByEntitled [onlyEntitledSource])]

/-! ### § 520: Weisungen -/

def Claim.disposal (a : Claim) : Guard := .all [a.bill disposalSource, a.legitimate]

def Claim.noDisposal (a : Claim) : Guard := .all [
  a.bill disposalSource, .deny a.legitimate,
  .fact "Jemand erteilt eine Weisung" a.instructionGiven [disposalSource]]

def Claim.mayExecute (a : Claim) : Guard := .all [
  a.bill allCopiesSource,
  .fact "Sämtliche Ausfertigungen des Konnossements werden vorgelegt" a.allCopiesPresented [allCopiesSource]]

def Claim.mayNotExecute (a : Claim) : Guard := .all [
  a.bill allCopiesSource,
  .fact "Jemand erteilt eine Weisung" a.instructionGiven [allCopiesSource],
  .deny (.fact "Sämtliche Ausfertigungen des Konnossements werden vorgelegt" a.allCopiesPresented [allCopiesSource])]

def Claim.mustNotExecute (a : Claim) : Guard := .all [
  a.bill refuseInstructionSource,
  a.legitimate,
  .fact "Dem Verfrachter war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [refuseInstructionSource]]

def Claim.instructionLiable (a : Claim) : Guard := .all [
  a.bill instructionLiabilitySource,
  .fact "Der Verfrachter hat Weisungen befolgt" a.instructionFollowed [instructionLiabilitySource],
  .deny (.fact "Sämtliche Ausfertigungen des Konnossements wurden vorgelegt" a.allCopiesPresented [instructionLiabilitySource]),
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [instructionLiabilitySource]]

def Claim.instructionCap (a : Claim) : Guard := .all [
  a.instructionLiable,
  .check "Der Schaden übersteigt den Betrag bei Verlust des Gutes" (a.damageCents > a.lossCents)]

/-! ### § 521: Ablieferung gegen Rückgabe -/

def Claim.mayDemand (a : Claim) : Guard := .all [
  a.bill demandSource,
  .fact "Das Gut ist am Löschplatz angekommen" a.arrived [demandSource],
  a.legitimate]

def Claim.mustPay (a : Claim) : Guard := .all [
  a.bill payFreightSource,
  .fact "Das Gut ist am Löschplatz angekommen" a.arrived [payFreightSource],
  .fact "Der Besitzer verlangt die Ablieferung" a.demandsDelivery [payFreightSource],
  a.legitimate]

def Claim.deliveryOwed (a : Claim) : Guard := .all [
  a.bill returnSource,
  .fact "Das Konnossement mit Ablieferungsbescheinigung wird zurückgegeben" a.returned [returnSource],
  .fact "Die ausstehenden Zahlungen sind geleistet" a.paid [returnSource]]

def Claim.deliveryNotOwed (a : Claim) : Guard := .all [
  a.bill returnSource,
  .any [.deny (.fact "Das Konnossement mit Ablieferungsbescheinigung wird zurückgegeben" a.returned [returnSource]),
        .deny (.fact "Die ausstehenden Zahlungen sind geleistet" a.paid [returnSource])]]

def Claim.mustNotDeliver (a : Claim) : Guard := .all [
  a.bill refuseHolderSource,
  a.legitimate,
  .fact "Dem Verfrachter war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [refuseHolderSource]]

def Claim.oneOriginal (a : Claim) : Guard := .all [
  a.bill oneOriginalSource,
  .check "Mehrere Ausfertigungen sind ausgestellt" (a.copiesIssued > 1),
  .check "Genau ein legitimierter Besitzer hat sich gemeldet" (a.holdersReporting == 1),
  a.legitimate]

def Claim.severalHolders (a : Claim) : Guard := .all [
  a.bill severalHoldersSource,
  .check "Mehrere legitimierte Besitzer haben sich gemeldet" (a.holdersReporting > 1),
  .fact "Der Verfrachter hat das Gut hinterlegt" a.deposited [severalHoldersSource],
  .fact "Der Verfrachter hat die Besitzer unter Angabe der Gründe benachrichtigt" a.notified [severalHoldersSource]]

def Claim.severalHoldersBreach (a : Claim) : Guard := .all [
  a.bill severalHoldersSource,
  .check "Mehrere legitimierte Besitzer haben sich gemeldet" (a.holdersReporting > 1),
  .any [.deny (.fact "Der Verfrachter hat das Gut hinterlegt" a.deposited [severalHoldersSource]),
        .deny (.fact "Der Verfrachter hat die Besitzer unter Angabe der Gründe benachrichtigt" a.notified [severalHoldersSource])]]

def Claim.saleAllowed (a : Claim) : Guard := .all [
  a.bill saleSource,
  .check "Mehrere legitimierte Besitzer haben sich gemeldet" (a.holdersReporting > 1),
  .fact "Das Gut ist hinterlegt" a.deposited [saleSource],
  .any [.fact "Es handelt sich um verderbliche Ware" a.perishable [saleSource],
        .fact "Der Zustand des Gutes rechtfertigt den Verkauf" a.stateJustifiesSale [saleSource],
        .fact "Die zu erwartenden Kosten stehen in keinem angemessenen Verhältnis zum Wert" a.disproportionateCost [saleSource]]]

def Claim.saleBarred (a : Claim) : Guard := .all [
  a.bill saleSource,
  .check "Mehrere legitimierte Besitzer haben sich gemeldet" (a.holdersReporting > 1),
  .deny (.fact "Es handelt sich um verderbliche Ware" a.perishable [saleSource]),
  .deny (.fact "Der Zustand des Gutes rechtfertigt den Verkauf" a.stateJustifiesSale [saleSource]),
  .deny (.fact "Die zu erwartenden Kosten stehen in keinem angemessenen Verhältnis zum Wert" a.disproportionateCost [saleSource])]

def Claim.wrongDelivery (a : Claim) : Guard := .all [
  a.bill wrongDeliverySource,
  .any [.deny a.legitimate,
        .all [a.legitimate, .fact "Dem Verfrachter war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [wrongDeliverySource]]],
  .fact "Das Gut wurde abgeliefert" a.delivered [wrongDeliverySource],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [wrongDeliverySource]]

def Claim.rightDelivery (a : Claim) : Guard := .all [
  a.bill wrongDeliverySource,
  a.legitimate,
  .deny (.fact "Dem Verfrachter war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [wrongDeliverySource])]

def Claim.wrongCap (a : Claim) : Guard := .all [
  a.wrongDelivery,
  .check "Der Schaden übersteigt den Betrag bei Verlust des Gutes" (a.damageCents > a.lossCents)]

/-! ### § 522: Einwendungen -/

def Claim.objectionAllowed (a : Claim) : Guard := .all [
  a.bill objectionSource,
  .fact "Der Verfrachter erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [objectionSource],
  .check "Die Einwendung betrifft die Gültigkeit, den Inhalt oder ein unmittelbares Recht gegen den Berechtigten" (a.objection != .other),
  .deny (.fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Konnossement nur verwiesen wird" a.basedOnReference [objectionSource])]

def Claim.objectionBarred (a : Claim) : Guard := .all [
  a.bill objectionSource,
  .fact "Der Verfrachter erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [objectionSource],
  .any [.check "Die Einwendung gehört zu keiner der zugelassenen Arten" (a.objection == .other),
        .fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Konnossement nur verwiesen wird" a.basedOnReference [objectionSource]]]

def Claim.referenceOnly (a : Claim) : Guard := .all [
  a.bill referenceSource,
  .fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Konnossement nur verwiesen wird" a.basedOnReference [referenceSource]]

def Claim.foreignBill (a : Claim) (source : String) : Guard := .all [
  .fact "Der Berechtigte nimmt den ausführenden Verfrachter nach § 509 in Anspruch" a.againstExecuting [source],
  .deny (.fact "Das Konnossement wurde vom ausführenden Verfrachter oder einem für ihn Zeichnungsbefugten ausgestellt" a.issuedByExecuting [source])]

def Claim.consigneeBar (a : Claim) : Guard := .all [
  a.bill consigneeBarSource,
  .fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [consigneeBarSource],
  .deny (.fact "Dem Empfänger war bei der Begebung die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [consigneeBarSource]),
  .deny (a.foreignBill consigneeBarSource)]

def Claim.thirdBar (a : Claim) : Guard := .all [
  a.bill thirdBarSource,
  .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [thirdBarSource],
  .deny (.fact "Dem Dritten war die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [thirdBarSource]),
  .deny (a.foreignBill thirdBarSource)]

def Claim.rebuttalOpen (a : Claim) : Guard := .all [
  a.bill consigneeBarSource,
  .any [.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [consigneeBarSource],
        .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [consigneeBarSource]],
  .fact "Dem Erwerber war die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [consigneeBarSource]]

def Claim.executingObjection (a : Claim) : Guard := .all [
  a.bill executingObjectionSource,
  .fact "Der Berechtigte nimmt den ausführenden Verfrachter nach § 509 in Anspruch" a.againstExecuting [executingObjectionSource],
  .fact "Der Verfrachter erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [executingObjectionSource],
  .check "Die Einwendung betrifft die Gültigkeit, den Inhalt oder ein unmittelbares Recht gegen den Berechtigten" (a.objection != .other),
  .deny (.fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Konnossement nur verwiesen wird" a.basedOnReference [executingObjectionSource])]

def Claim.executingRebut (a : Claim) : Guard := .all [
  a.bill executingRebutSource,
  a.foreignBill executingRebutSource,
  .any [.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [executingRebutSource],
        .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [executingRebutSource]]]

/-! ### § 523: Haftung für unrichtige Angaben -/

def Claim.infoLiable (a : Claim) : Guard := .all [
  a.bill infoLiabilitySource,
  .fact "Aufzunehmende Angaben oder Vorbehalte fehlen oder sind unrichtig" a.entriesWrong [infoLiabilitySource],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [infoLiabilitySource],
  .fact "Dem Verfrachter war die Lücke oder Unrichtigkeit bekannt oder bei der Sorgfalt eines ordentlichen Verfrachters erkennbar" a.carrierKnewOrShould [infoLiabilitySource]]

def Claim.goodConditionLiable (a : Claim) : Guard := .all [
  a.bill goodConditionSource,
  .fact "Das Gut war bei der Übernahme nicht in äußerlich erkennbar guter Verfassung" a.goodsNotInGoodCondition [goodConditionSource],
  .deny (.fact "Das Konnossement enthält eine Angabe nach § 515 Absatz 1 Nummer 7" a.conditionStated [goodConditionSource]),
  .deny (.fact "Das Konnossement enthält einen Vorbehalt nach § 517 Absatz 2" a.reservationEntered [goodConditionSource]),
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [goodConditionSource],
  .fact "Dem Verfrachter war die Lücke oder Unrichtigkeit bekannt oder bei der Sorgfalt eines ordentlichen Verfrachters erkennbar" a.carrierKnewOrShould [goodConditionSource]]

def Claim.excused (a : Claim) : Guard := .all [
  a.bill excuseSource,
  .fact "Aufzunehmende Angaben oder Vorbehalte fehlen oder sind unrichtig" a.entriesWrong [excuseSource],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [excuseSource],
  .deny (.fact "Dem Verfrachter war die Lücke oder Unrichtigkeit bekannt oder bei der Sorgfalt eines ordentlichen Verfrachters erkennbar" a.carrierKnewOrShould [excuseSource])]

def Claim.strictLiable (a : Claim) : Guard := .all [
  a.bill strictSource,
  .any [.fact "Ein Bordkonnossement wurde ausgestellt, bevor der Verfrachter das Gut übernommen hat" a.boardBeforeTakeover [strictSource],
        .fact "Ein Bordvermerk wurde eingetragen, bevor das Gut an Bord genommen war" a.notationBeforeLoading [strictSource]],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [strictSource]]

def Claim.strictNot (a : Claim) : Guard := .all [
  a.bill strictSource,
  .deny (.fact "Ein Bordkonnossement wurde ausgestellt, bevor der Verfrachter das Gut übernommen hat" a.boardBeforeTakeover [strictSource]),
  .deny (.fact "Ein Bordvermerk wurde eingetragen, bevor das Gut an Bord genommen war" a.notationBeforeLoading [strictSource])]

def Claim.reederLiable (a : Claim) : Guard := .all [
  a.bill reederLiabilitySource,
  a.signer reederLiabilitySource,
  .fact "Der Name des Verfrachters ist unrichtig angegeben" a.carrierNameWrong [reederLiabilitySource],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [reederLiabilitySource],
  .fact "Dem Aussteller war die Unrichtigkeit bekannt oder bei der Sorgfalt eines ordentlichen Verfrachters erkennbar" a.issuerKnewOrShould [reederLiabilitySource]]

def Claim.reederExcused (a : Claim) : Guard := .all [
  a.bill reederExcuseSource,
  a.signer reederExcuseSource,
  .fact "Der Name des Verfrachters ist unrichtig angegeben" a.carrierNameWrong [reederExcuseSource],
  .deny (.fact "Dem Aussteller war die Unrichtigkeit bekannt oder bei der Sorgfalt eines ordentlichen Verfrachters erkennbar" a.issuerKnewOrShould [reederExcuseSource])]

def Claim.infoCap (a : Claim) : Guard := .all [
  a.bill capSource,
  .any [a.infoLiable, a.goodConditionLiable, a.strictLiable, a.reederLiable],
  .check "Der Schaden übersteigt den Betrag bei Verlust des Gutes" (a.damageCents > a.lossCents)]

/-- Haftung nach den §§ 520 Absatz 2, 521 Absatz 4 und 523: der Schaden, höchstens der Betrag bei Verlust des Gutes. -/
def Claim.compensationCents (a : Claim) : Nat :=
  if a.instructionLiable.established || a.wrongDelivery.established || a.infoLiable.established ||
     a.goodConditionLiable.established || a.strictLiable.established || a.reederLiable.established
  then min a.damageCents a.lossCents else 0

/-! ### § 524: Traditionswirkung -/

def Claim.tradition (a : Claim) : Guard := .all [
  a.bill traditionSource,
  .fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [traditionSource],
  .fact "Der Verfrachter hat das Gut im Besitz" a.carrierHasGoods [traditionSource]]

def Claim.traditionThird (a : Claim) : Guard := .all [
  a.bill traditionThirdSource,
  .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [traditionThirdSource],
  .fact "Der Verfrachter hat das Gut im Besitz" a.carrierHasGoods [traditionThirdSource]]

def Claim.noTradition (a : Claim) : Guard := .all [
  a.bill traditionSource,
  .any [.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [traditionSource],
        .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [traditionSource]],
  .deny (.fact "Der Verfrachter hat das Gut im Besitz" a.carrierHasGoods [traditionSource])]

/-! ### § 525: Abweichende Bestimmung im Konnossement -/

def Claim.deviationEffective (a : Claim) : Guard := .all [
  a.bill deviationSource,
  .fact "Eine Bestimmung im Konnossement weicht von den Haftungsvorschriften ab" a.deviatesInBill [deviationSource],
  .fact "Die Voraussetzungen des § 512 sind erfüllt" a.cond512 [deviationSource]]

def Claim.deviationVoid (a : Claim) : Guard := .all [
  a.bill deviationSource,
  .fact "Eine Bestimmung im Konnossement weicht von den Haftungsvorschriften ab" a.deviatesInBill [deviationSource],
  .deny (.fact "Die Voraussetzungen des § 512 sind erfüllt" a.cond512 [deviationSource])]

def Claim.clauseBarred (a : Claim) : Guard := .all [
  a.bill clauseBarSource,
  .fact "Eine Bestimmung im Konnossement weicht von den Haftungsvorschriften ab" a.deviatesInBill [clauseBarSource],
  .fact "Die Abweichung geht zu Lasten des aus dem Konnossement Berechtigten" a.toDetriment [clauseBarSource],
  .any [.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [clauseBarSource],
        .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [clauseBarSource]],
  .deny (.fact "Es handelt sich um eine Bestimmung nach § 512 Absatz 2 Nummer 1" a.art512Nr1 [clauseBarSource])]

def Claim.clauseAvailable (a : Claim) : Guard := .all [
  a.bill clauseBarSource,
  .fact "Eine Bestimmung im Konnossement weicht von den Haftungsvorschriften ab" a.deviatesInBill [clauseBarSource],
  .fact "Die Abweichung geht zu Lasten des aus dem Konnossement Berechtigten" a.toDetriment [clauseBarSource],
  .deny (.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [clauseBarSource]),
  .deny (.fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [clauseBarSource])]

def Claim.clauseException (a : Claim) : Guard := .all [
  a.bill clauseExceptionSource,
  .fact "Eine Bestimmung im Konnossement weicht von den Haftungsvorschriften ab" a.deviatesInBill [clauseExceptionSource],
  .fact "Die Abweichung geht zu Lasten des aus dem Konnossement Berechtigten" a.toDetriment [clauseExceptionSource],
  .any [.fact "Das Konnossement wurde an den benannten Empfänger begeben" a.issuedToConsignee [clauseExceptionSource],
        .fact "Das Konnossement wurde an einen Dritten übertragen" a.transferredToThird [clauseExceptionSource]],
  .fact "Es handelt sich um eine Bestimmung nach § 512 Absatz 2 Nummer 1" a.art512Nr1 [clauseExceptionSource]]

/-! ### § 526: Seefrachtbrief -/

def Claim.waybillMay (a : Claim) : Guard := .all [
  a.under waybillSource,
  .deny (.fact "Der Verfrachter hat ein Konnossement ausgestellt" a.billIssued [waybillSource])]

def Claim.waybillBarred (a : Claim) : Guard := .all [
  a.under waybillSource,
  .fact "Der Verfrachter hat ein Konnossement ausgestellt" a.billIssued [waybillSource]]

def Claim.waybillContent (a : Claim) : Guard := .all (
  a.waybill waybillContentSource ::
  a.itemList.map fun (_, l, e, _) => .fact (l ++ " ist angegeben (Befrachter an Stelle des Abladers)") e [waybillContentSource])

def Claim.waybillGap (a : Claim) : Guard := .all [
  a.waybill waybillContentSource,
  .any (a.itemList.map fun (_, l, e, _) => .deny (.fact (l ++ " ist angegeben (Befrachter an Stelle des Abladers)") e [waybillContentSource]))]

def Claim.waybillProof (a : Claim) : Guard := .all [
  a.waybill waybillProofSource,
  .deny (.fact "Das Gegenteil ist bewiesen" a.counterProof [waybillProofSource])]

def Claim.waybillDisproved (a : Claim) : Guard := .all [
  a.waybill waybillProofSource,
  .fact "Das Gegenteil ist bewiesen" a.counterProof [waybillProofSource]]

def Claim.waybillPresumes (a : Claim) : Guard := a.presumesFor (a.waybill waybillPresumeSource) waybillPresumeSource

def Claim.waybillSigned (a : Claim) : Guard := .all [
  a.waybill waybillSignSource,
  .any [.fact "Der Verfrachter hat eigenhändig unterzeichnet" a.handSigned [waybillSignSource],
        .fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [waybillSignSource]]]

def Claim.waybillUnsigned (a : Claim) : Guard := .all [
  a.waybill waybillSignSource,
  .deny (.fact "Der Verfrachter hat eigenhändig unterzeichnet" a.handSigned [waybillSignSource]),
  .deny (.fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [waybillSignSource])]

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "issue-duty" [issueSource] "Der Verfrachter muss dem Ablader auf Verlangen ein Orderkonnossement ausstellen" a.issueDuty,
   b "no-issue-duty" [issueSource] "Ohne Verlangen oder bei abweichender Vereinbarung besteht kein Anspruch auf ein Konnossement" a.noIssueDuty,
   b "plain-order" [plainOrderSource] "Unter der Order ist die Order des Abladers zu verstehen" a.plainOrder,
   b "signer-may" [signerSource] "Kapitän oder Zeichnungsbefugter darf das Konnossement für den Verfrachter ausstellen" a.signerMay,
   b "signer-may-not" [signerSource] "Ohne Kapitän oder Zeichnungsbefugten fehlt die Ausstellungsbefugnis" a.signerMayNot,
   b "shipper" [shipperSource] "Ablader ist, wer das Gut übergibt und als Ablader benannt ist" a.isShipper,
   b "deemed-shipper" [deemedShipperSource] "Der Befrachter gilt als Ablader" a.deemedShipper,
   b "issue-due" [dueSource] "Das Konnossement ist auszustellen, sobald das Gut übernommen ist" a.issueDue,
   b "not-yet-due" [dueSource] "Vor der Übernahme des Gutes ist kein Konnossement auszustellen" a.notYetDue,
   b "confirms" [confirmSource] "Das Konnossement bestätigt den Empfang und verpflichtet zur Beförderung und Ablieferung gegen Rückgabe" a.confirms,
   b "confirms-without-goods" [confirmSource] "Ohne Übernahme des Gutes bestätigt das Konnossement einen nicht erfolgten Empfang" a.confirmsWithoutGoods,
   b "board-bill" [boardSource] "Das Bordkonnossement nennt Tag und Schiff" a.boardBill,
   b "board-bill-defective" [boardSource] "Dem Bordkonnossement fehlt die Angabe von Tag oder Schiff" a.boardBillDefective,
   b "notation-owed" [receivedSource] "Der Verfrachter muss auf Verlangen den Bordvermerk eintragen" a.notationOwed,
   b "notation-missing" [receivedSource] "Der geschuldete Bordvermerk fehlt" a.notationMissing,
   b "copies-right" [copiesSource] "Das Konnossement ist in der geforderten Zahl von Originalen ausgestellt" a.copiesRight,
   b "copies-wrong" [copiesSource] "Die Zahl der Originale weicht von der geforderten ab" a.copiesWrong] ++
  a.itemList.map (fun (id, l, e, s) => b id [s] (l ++ " ist im Konnossement angegeben") (a.item l e s)) ++
  [b "content-complete" [nr1Source, nr2Source, nr3Source, nr4Source, nr5Source, nr6Source, nr7Source, nr8Source, nr9Source, nr10Source]
      "Das Konnossement enthält alle zehn Angaben" a.contentComplete,
   b "content-gap" [nr1Source, nr2Source, nr3Source, nr4Source, nr5Source, nr6Source, nr7Source, nr8Source, nr9Source, nr10Source]
      "Dem Konnossement fehlen sollgemäße Angaben" a.contentGap,
   b "description-owed" [describedSource] "Die Angaben nach Nummer 7 und 8 sind wie vom Ablader mitgeteilt aufzunehmen" a.descriptionOwed,
   b "description-kept" [describedSource] "Die Angaben sind wie mitgeteilt aufgenommen" a.descriptionKept,
   b "description-deviates" [describedSource] "Die Angaben weichen von den mitgeteilten ab" a.descriptionDeviates,
   b "signed" [signSource] "Das Konnossement ist vom Verfrachter unterzeichnet" a.signed,
   b "imprint-suffices" [imprintSource] "Die nachgebildete Unterschrift genügt" a.imprintSuffices,
   b "unsigned" [signSource, imprintSource] "Das Konnossement ist nicht unterzeichnet" a.unsigned,
   b "electronic" [electronicSource] "Die elektronische Aufzeichnung ist dem Konnossement gleichgestellt" (a.recordEquals electronicSource),
   b "electronic-fails" [electronicSource] "Die elektronische Aufzeichnung erfüllt die Voraussetzungen nicht" (a.recordFails electronicSource),
   b "presumes" [presumeSource] "Das Konnossement begründet die Vermutung der Übernahme wie beschrieben" a.presumes,
   b "container-presumes" [containerSource] "Der überprüfte und eingetragene Inhalt des Lademittels begründet die Vermutung" a.containerPresumes,
   b "container-no-presumption" [containerSource] "Der ungeprüfte Inhalt des Lademittels begründet keine Vermutung" a.containerNoPresumption,
   b "silent-presumes" [silentSource] "Ohne Angabe zur Verfassung wird gute äußere Verfassung vermutet" a.silentPresumes,
   b "reservation-removes" [reservationSource] "Der wirksame Vorbehalt beseitigt die Vermutung" a.reservationRemoves,
   b "reservation-invalid" [reservationSource] "Ein Vorbehalt ohne den vorgeschriebenen Inhalt beseitigt die Vermutung nicht" a.reservationInvalid,
   b "reservation-nr1" [res1Source] "Der Vorbehalt nennt die Verfassung des Gutes" (a.resNr a.reservation.condition "Der Vorbehalt gibt die Verfassung oder Beschaffenheit des Gutes bei der Übernahme an" res1Source),
   b "reservation-nr2" [res2Source] "Der Vorbehalt nennt die unrichtige Angabe und die richtige" (a.resNr a.reservation.wrongEntry "Der Vorbehalt nennt die unrichtige Angabe und die richtige" res2Source),
   b "reservation-nr3" [res3Source] "Der Vorbehalt nennt den Grund für die Annahme der Unrichtigkeit" (a.resNr a.reservation.reason "Der Vorbehalt nennt den Grund für die Annahme der Unrichtigkeit" res3Source),
   b "reservation-nr4" [res4Source] "Der Vorbehalt erklärt die fehlende Gelegenheit zur Nachprüfung" (a.resNr a.reservation.noChance "Der Vorbehalt erklärt die fehlende Gelegenheit zur Nachprüfung" res4Source),
   b "reeder-bound" [reederSource] "Aus dem Konnossement ist der Reeder anstelle des Verfrachters berechtigt und verpflichtet" a.reederBound,
   b "reeder-not-bound" [reederSource] "Bei richtiger Verfrachterangabe bleibt der Verfrachter berechtigt und verpflichtet" a.reederNotBound,
   b "holder-bearer" [bearerSource] "Legitimierter Besitzer: Inhaberkonnossement" a.legitNr1,
   b "holder-order" [orderHolderSource] "Legitimierter Besitzer: Orderkonnossement mit Empfängerbenennung oder Indossamentenreihe" a.legitNr2,
   b "holder-named" [namedHolderSource] "Legitimierter Besitzer: Namenskonnossement" a.legitNr3,
   b "presumed-entitled" [presumedEntitledSource] "Der legitimierte Besitzer gilt als der aus dem Konnossement Berechtigte" a.presumedEntitled,
   b "assertion-allowed" [onlyEntitledSource] "Der Berechtigte darf die verbrieften Ansprüche geltend machen" a.assertionAllowed,
   b "assertion-barred" [onlyEntitledSource] "Wer nicht berechtigt ist, kann die verbrieften Ansprüche nicht geltend machen" a.assertionBarred,
   b "disposal" [disposalSource] "Das Verfügungsrecht steht dem legitimierten Besitzer allein zu" a.disposal,
   b "no-disposal" [disposalSource] "Ein Nichtbesitzer hat kein Verfügungsrecht" a.noDisposal,
   b "may-execute" [allCopiesSource] "Der Verfrachter darf die Weisung gegen Vorlage sämtlicher Ausfertigungen ausführen" a.mayExecute,
   b "may-not-execute" [allCopiesSource] "Der Verfrachter darf die Weisung ohne Vorlage sämtlicher Ausfertigungen nicht ausführen" a.mayNotExecute,
   b "must-not-execute" [refuseInstructionSource] "Der Verfrachter darf die Weisung eines erkennbar Nichtberechtigten nicht ausführen" a.mustNotExecute,
   b "instruction-liable" [instructionLiabilitySource] "Der Verfrachter haftet für die Befolgung ohne Vorlage sämtlicher Ausfertigungen" a.instructionLiable,
   b "instruction-capped" [instructionCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.instructionCap,
   b "may-demand" [demandSource] "Der legitimierte Besitzer darf nach Ankunft die Ablieferung verlangen" a.mayDemand,
   b "must-pay" [payFreightSource] "Der verlangende Besitzer muss Fracht und sonstige Vergütung zahlen" a.mustPay,
   b "delivery-owed" [returnSource] "Der Verfrachter muss gegen Rückgabe des Konnossements und Zahlung abliefern" a.deliveryOwed,
   b "delivery-not-owed" [returnSource] "Ohne Rückgabe oder Zahlung muss der Verfrachter nicht abliefern" a.deliveryNotOwed,
   b "must-not-deliver" [refuseHolderSource] "Der Verfrachter darf dem erkennbar Nichtberechtigten nicht abliefern" a.mustNotDeliver,
   b "one-original" [oneOriginalSource] "Dem legitimierten Besitzer einer Ausfertigung ist abzuliefern" a.oneOriginal,
   b "several-holders" [severalHoldersSource] "Bei mehreren Besitzern hat der Verfrachter hinterlegt und benachrichtigt" a.severalHolders,
   b "several-holders-breach" [severalHoldersSource] "Der Verfrachter hat nicht hinterlegt oder nicht benachrichtigt" a.severalHoldersBreach,
   b "sale-allowed" [saleSource] "Das hinterlegte Gut darf nach § 373 verkauft werden" a.saleAllowed,
   b "sale-barred" [saleSource] "Ohne Verkaufsgrund bleibt es bei der Hinterlegung" a.saleBarred,
   b "wrong-delivery" [wrongDeliverySource] "Der Verfrachter haftet für die Ablieferung an den Falschen" a.wrongDelivery,
   b "right-delivery" [wrongDeliverySource] "Die Ablieferung an den gutgläubigen legitimierten Besitzer löst keine Haftung aus" a.rightDelivery,
   b "wrong-delivery-capped" [wrongCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.wrongCap,
   b "objection-allowed" [objectionSource] "Die Einwendung ist zulässig" a.objectionAllowed,
   b "objection-barred" [objectionSource] "Die Einwendung ist ausgeschlossen" a.objectionBarred,
   b "reference-only" [referenceSource] "Die bloß in Bezug genommene Vereinbarung ist nicht Inhalt des Konnossements" a.referenceOnly,
   b "consignee-bar" [consigneeBarSource] "Gegenüber dem benannten Empfänger sind die Vermutungen unwiderlegbar" a.consigneeBar,
   b "third-bar" [thirdBarSource] "Gegenüber dem Dritten sind die Vermutungen unwiderlegbar" a.thirdBar,
   b "rebuttal-open" [consigneeBarSource, thirdBarSource] "Wegen Kenntnis des Erwerbers bleiben die Vermutungen widerlegbar" a.rebuttalOpen,
   b "executing-objection" [executingObjectionSource] "Auch der ausführende Verfrachter kann die Einwendungen geltend machen" a.executingObjection,
   b "executing-rebut" [executingRebutSource] "Der ausführende Verfrachter kann die Vermutungen aus einem fremden Konnossement widerlegen" a.executingRebut,
   b "info-liable" [infoLiabilitySource] "Der Verfrachter haftet für fehlende oder unrichtige Angaben und Vorbehalte" a.infoLiable,
   b "good-condition-liable" [goodConditionSource] "Der Verfrachter haftet für das Schweigen über die schlechte Verfassung des Gutes" a.goodConditionLiable,
   b "excused" [excuseSource] "Ohne Kenntnis und ohne Erkennbarkeit entfällt die Haftung" a.excused,
   b "strict-liable" [strictSource] "Der Verfrachter haftet verschuldensunabhängig für vorzeitige Bordangaben" a.strictLiable,
   b "strict-not" [strictSource] "Ohne vorzeitige Bordangabe besteht keine verschuldensunabhängige Haftung" a.strictNot,
   b "reeder-liable" [reederLiabilitySource] "Auch der Reeder haftet für den unrichtigen Verfrachternamen" a.reederLiable,
   b "reeder-excused" [reederExcuseSource] "Ohne Kenntnis des Ausstellers entfällt die Haftung des Reeders" a.reederExcused,
   b "liability-capped" [capSource] "Die Haftung nach den Absätzen 1 bis 3 ist auf den Betrag bei Verlust des Gutes begrenzt" a.infoCap,
   b "tradition" [traditionSource] "Die Begebung des Konnossements wirkt wie die Übergabe des Gutes" a.tradition,
   b "tradition-third" [traditionThirdSource] "Die Übertragung des Konnossements wirkt wie die Übergabe des Gutes" a.traditionThird,
   b "no-tradition" [traditionSource, traditionThirdSource] "Ohne Besitz des Verfrachters fehlt die Traditionswirkung" a.noTradition,
   b "deviation-effective" [deviationSource] "Die abweichende Bestimmung im Konnossement ist nach § 512 wirksam" a.deviationEffective,
   b "deviation-void" [deviationSource] "Die abweichende Bestimmung im Konnossement ist mangels der Voraussetzungen des § 512 unwirksam" a.deviationVoid,
   b "clause-barred" [clauseBarSource] "Der Verfrachter kann sich auf die nachteilige Klausel nicht berufen" a.clauseBarred,
   b "clause-available" [clauseBarSource] "Ohne Begebung oder Übertragung bleibt die Klausel anwendbar" a.clauseAvailable,
   b "clause-exception" [clauseExceptionSource] "Für eine Bestimmung nach § 512 Absatz 2 Nummer 1 gilt die Sperre nicht" a.clauseException,
   b "waybill-may" [waybillSource] "Der Verfrachter darf einen Seefrachtbrief ausstellen" a.waybillMay,
   b "waybill-barred" [waybillSource] "Neben einem Konnossement ist kein Seefrachtbrief vorgesehen" a.waybillBarred,
   b "waybill-content" [waybillContentSource] "Der Seefrachtbrief enthält die Angaben des § 515 mit dem Befrachter" a.waybillContent,
   b "waybill-gap" [waybillContentSource] "Dem Seefrachtbrief fehlen Angaben nach § 515" a.waybillGap,
   b "waybill-proof" [waybillProofSource] "Der Seefrachtbrief dient als Nachweis für Vertragsschluss, Inhalt und Übernahme" a.waybillProof,
   b "waybill-disproved" [waybillProofSource] "Der Nachweis ist durch Gegenbeweis entkräftet" a.waybillDisproved,
   b "waybill-presumes" [waybillPresumeSource] "Der Seefrachtbrief begründet die Vermutung nach § 517" a.waybillPresumes,
   b "waybill-signed" [waybillSignSource] "Der Seefrachtbrief ist unterzeichnet" a.waybillSigned,
   b "waybill-unsigned" [waybillSignSource] "Der Seefrachtbrief ist nicht unterzeichnet" a.waybillUnsigned,
   b "waybill-electronic" [waybillElectronicSource] "Die elektronische Aufzeichnung ist dem Seefrachtbrief gleichgestellt" (a.recordEquals waybillElectronicSource),
   b "waybill-electronic-fails" [waybillElectronicSource] "Die elektronische Aufzeichnung erfüllt die Voraussetzungen nicht" (a.recordFails waybillElectronicSource)]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def blank (name : String) : Claim :=
  { subject := name, atTime := evaluation, pinnedVersionApplies := .yes, seaContract := .yes }

def allItems : Items := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

/-! Ausstellung und Ablader (§§ 513, 514) -/
def issueCase : Claim :=
  { (blank "Stückgut nach Rotterdam") with
    shipperDemands := .yes, deviatingAgreement := .no, choice := .consignee, captainSigns := .yes, authorisedSigns := .no,
    handedOver := .yes, namedByCharterer := .yes, handedByNamed := .yes, goodsTaken := .yes, billIssued := .yes,
    onBoard := .yes, receivedForShipment := .no, statesDay := .yes, statesShip := .yes, demandsNotation := .no,
    copiesDemanded := 3, copiesIssued := 3 }
def issuePlain : Claim := { issueCase with choice := .plain }
def issueWaived : Claim := { issueCase with deviatingAgreement := .yes }
def issueNoDemand : Claim := { issueCase with shipperDemands := .no }
def issueNoChoice : Claim := { issueCase with choice := .undecided }
def signerAgent : Claim := { issueCase with captainSigns := .no, authorisedSigns := .yes }
def signerNone : Claim := { issueCase with captainSigns := .no, authorisedSigns := .no }
def otherHandsOver : Claim := { issueCase with handedByNamed := .no }
def noShipperNamed : Claim := { issueCase with namedByCharterer := .no, handedByNamed := .no }
def beforeTakeover : Claim := { issueCase with goodsTaken := .no, onBoard := .no }
def boardDefective : Claim := { issueCase with statesShip := .no }
def receivedBill : Claim :=
  { issueCase with receivedForShipment := .yes, onBoard := .yes, demandsNotation := .yes, noted := .no, statesDay := .no, statesShip := .no }
def receivedNoted : Claim := { receivedBill with noted := .yes }
def copiesShort : Claim := { issueCase with copiesIssued := 2 }

/-! Inhalt und Form (§§ 515, 516) -/
def contentCase : Claim :=
  { issueCase with
    items := allItems, communicatedText := .yes, demandsAsCommunicated := .yes, enteredAsCommunicated := .yes,
    handSigned := .yes, imprintSigned := .no }
def contentGap : Claim := { contentCase with items := { allItems with freight := .no, goodsMeasure := .no } }
def descriptionDeviates : Claim := { contentCase with enteredAsCommunicated := .no }
def descriptionLate : Claim := { contentCase with communicatedText := .no }
def stamped : Claim := { contentCase with handSigned := .no, imprintSigned := .yes }
def unsignedBill : Claim := { contentCase with handSigned := .no, imprintSigned := .no }
def electronicBill : Claim :=
  { contentCase with electronicRecord := .yes, sameFunctions := .yes, authentic := .yes, integral := .yes }
def electronicTampered : Claim := { electronicBill with integral := .no }

/-! Beweiskraft und Reeder (§§ 517, 518) -/
def presumeCase : Claim :=
  { contentCase with
    described := .yes, closedContainer := .no, conditionStated := .yes, reservationEntered := .no,
    carrierNamed := .yes, namedIsCarrier := .yes }
def containerChecked : Claim := { presumeCase with closedContainer := .yes, contentsChecked := .yes }
def containerUnchecked : Claim := { presumeCase with closedContainer := .yes, contentsChecked := .no }
def silentBill : Claim := { presumeCase with conditionStated := .no }
def reservedBill : Claim :=
  { presumeCase with reservationEntered := .yes, reservation := ⟨.yes, .no, .no, .no⟩ }
def reservedWrongEntry : Claim := { reservedBill with reservation := ⟨.no, .yes, .no, .no⟩ }
def reservedReason : Claim := { reservedBill with reservation := ⟨.no, .no, .yes, .no⟩ }
def reservedNoChance : Claim := { reservedBill with reservation := ⟨.no, .no, .no, .yes⟩ }
def reservedEmpty : Claim := { reservedBill with reservation := ⟨.no, .no, .no, .no⟩ }
def wrongCarrier : Claim := { presumeCase with namedIsCarrier := .no }
def noCarrierNamed : Claim := { presumeCase with carrierNamed := .no, namedIsCarrier := .unknown }
def agentWrongCarrier : Claim := { wrongCarrier with captainSigns := .no, authorisedSigns := .yes }
def unauthorisedWrongCarrier : Claim := { wrongCarrier with captainSigns := .no, authorisedSigns := .no }

/-! Legitimation, Weisungen, Ablieferung (§§ 519 bis 521) -/
def holderBearer : Claim :=
  { (blank "Inhaberkonnossement") with
    billIssued := .yes, bearerForm := .yes, orderForm := .no, namedForm := .no, holdsBill := .yes, assertedByEntitled := .yes,
    knewNotEntitled := .no, lossCents := 3000000 }
def holderOrder : Claim := { holderBearer with bearerForm := .no, orderForm := .yes, namesHolder := .yes }
def holderEndorsed : Claim := { holderOrder with namesHolder := .no, endorsementChain := .yes }
def holderNamed : Claim := { holderBearer with bearerForm := .no, namedForm := .yes }
def holderNone : Claim := { holderBearer with bearerForm := .no, holdsBill := .no, assertedByEntitled := .no }
def instructionOk : Claim := { holderBearer with instructionGiven := .yes, allCopiesPresented := .yes, instructionFollowed := .yes }
def instructionShort : Claim :=
  { instructionOk with allCopiesPresented := .no, damageToEntitled := .yes, damageCents := 4000000 }
def instructionKnew : Claim := { instructionOk with knewNotEntitled := .yes }
def instructionNoHolder : Claim := { holderNone with instructionGiven := .yes }
def deliveryCase : Claim :=
  { holderBearer with
    arrived := .yes, demandsDelivery := .yes, returned := .yes, paid := .yes, delivered := .no,
    damageToEntitled := .no, copiesIssued := 1, holdersReporting := 1 }
def deliveryUnpaid : Claim := { deliveryCase with paid := .no }
def deliveryKnew : Claim :=
  { deliveryCase with knewNotEntitled := .yes, delivered := .yes, damageToEntitled := .yes, damageCents := 5000000 }
def deliveryLowDamage : Claim := { deliveryKnew with damageCents := 1000000 }
def deliveryWrongPerson : Claim :=
  { holderNone with arrived := .yes, delivered := .yes, damageToEntitled := .yes, damageCents := 2000000, lossCents := 3000000 }
def rivalHolders : Claim :=
  { deliveryCase with
    copiesIssued := 3, holdersReporting := 2, deposited := .yes, notified := .yes,
    perishable := .yes, stateJustifiesSale := .no, disproportionateCost := .no }
def rivalNoSale : Claim := { rivalHolders with perishable := .no }
def rivalNoDeposit : Claim := { rivalHolders with deposited := .no }
def threeCopiesOneHolder : Claim := { deliveryCase with copiesIssued := 3, holdersReporting := 1 }

/-! Einwendungen und Haftung (§§ 522, 523) -/
def objectionCase : Claim :=
  { holderBearer with
    objectionRaised := .yes, objection := .content, basedOnReference := .no,
    issuedToConsignee := .no, transferredToThird := .no, knewIncorrect := .no, againstExecuting := .no }
def objectionReference : Claim := { objectionCase with basedOnReference := .yes }
def objectionOther : Claim := { objectionCase with objection := .other }
def objectionExecuting : Claim := { objectionCase with objection := .validity, againstExecuting := .yes, issuedByExecuting := .yes }
def consigneeBarCase : Claim := { objectionCase with issuedToConsignee := .yes, issuedByExecuting := .no }
def thirdBarCase : Claim := { consigneeBarCase with issuedToConsignee := .no, transferredToThird := .yes }
def consigneeKnew : Claim := { consigneeBarCase with knewIncorrect := .yes }
def foreignBillCase : Claim := { consigneeBarCase with againstExecuting := .yes, issuedByExecuting := .no }
def infoCase : Claim :=
  { holderBearer with
    entriesWrong := .yes, damageToEntitled := .yes, carrierKnewOrShould := .yes, damageCents := 5000000,
    boardBeforeTakeover := .no, notationBeforeLoading := .no, carrierNameWrong := .no, conditionStated := .no, reservationEntered := .no,
    goodsNotInGoodCondition := .no, captainSigns := .yes, issuerKnewOrShould := .no }
def infoLowDamage : Claim := { infoCase with damageCents := 1000000 }
def infoExcused : Claim := { infoCase with carrierKnewOrShould := .no }
def silentDamaged : Claim := { infoCase with entriesWrong := .no, goodsNotInGoodCondition := .yes }
def silentDamagedReserved : Claim := { silentDamaged with reservationEntered := .yes }
def earlyBoardBill : Claim :=
  { infoCase with entriesWrong := .no, carrierKnewOrShould := .no, boardBeforeTakeover := .yes }
def earlyNotation : Claim :=
  { infoCase with entriesWrong := .no, carrierKnewOrShould := .no, notationBeforeLoading := .yes }
def reederWrongName : Claim :=
  { infoCase with entriesWrong := .no, carrierNameWrong := .yes, issuerKnewOrShould := .yes }
def reederNoKnowledge : Claim := { reederWrongName with issuerKnewOrShould := .no }

/-! Traditionswirkung, abweichende Bestimmung, Seefrachtbrief (§§ 524 bis 526) -/
def traditionCase : Claim :=
  { holderBearer with issuedToConsignee := .yes, transferredToThird := .no, carrierHasGoods := .yes }
def traditionThirdCase : Claim := { traditionCase with issuedToConsignee := .no, transferredToThird := .yes }
def traditionNone : Claim := { traditionCase with carrierHasGoods := .no }
def clauseCase : Claim :=
  { holderBearer with
    deviatesInBill := .yes, cond512 := .yes, toDetriment := .yes, art512Nr1 := .no,
    issuedToConsignee := .yes, transferredToThird := .no }
def clauseVoid : Claim := { clauseCase with cond512 := .no }
def clauseSender : Claim := { clauseCase with issuedToConsignee := .no }
def clauseNr1 : Claim := { clauseCase with art512Nr1 := .yes }
def waybillCase : Claim :=
  { (blank "Seefrachtbrief") with
    waybillIssued := .yes, billIssued := .no, items := allItems, handSigned := .yes, imprintSigned := .no,
    counterProof := .no, described := .yes, closedContainer := .no, reservationEntered := .no }
def waybillAfterBill : Claim := { waybillCase with billIssued := .yes }
def waybillGap : Claim := { waybillCase with items := { allItems with shipper := .no } }
def waybillDisproved : Claim := { waybillCase with counterProof := .yes }
def waybillReserved : Claim :=
  { waybillCase with reservationEntered := .yes, reservation := ⟨.no, .no, .yes, .no⟩ }
def waybillUnsigned : Claim := { waybillCase with handSigned := .no }
def waybillElectronic : Claim :=
  { waybillCase with handSigned := .no, electronicRecord := .yes, sameFunctions := .yes, authentic := .yes, integral := .yes }
def waybillTampered : Claim := { waybillElectronic with authentic := .no }

theorem the_bill_is_owed_on_demand_by_the_shipper_the_carrier_signs_and_the_charterer_stands_in_for_a_missing_shipper :
    issueCase.issueDuty.established ∧ issueWaived.issueDuty.established = false ∧ issueWaived.noIssueDuty.established ∧
    issueNoDemand.noIssueDuty.established ∧ issueNoChoice.issueDuty.established = false ∧
    issuePlain.plainOrder.established ∧ issueCase.plainOrder.established = false ∧
    issueCase.signerMay.established ∧ signerAgent.signerMay.established ∧ signerNone.signerMay.established = false ∧
    signerNone.signerMayNot.established ∧ issueCase.isShipper.established ∧ issueCase.deemedShipper.established = false ∧
    otherHandsOver.isShipper.established = false ∧ otherHandsOver.deemedShipper.established ∧
    noShipperNamed.deemedShipper.established ∧ issueCase.issueDue.established ∧ beforeTakeover.issueDue.established = false ∧
    beforeTakeover.notYetDue.established ∧ issueCase.confirms.established ∧ beforeTakeover.confirmsWithoutGoods.established ∧
    issueCase.boardBill.established ∧ boardDefective.boardBill.established = false ∧ boardDefective.boardBillDefective.established ∧
    receivedBill.notationMissing.established ∧ receivedBill.boardBill.established = false ∧
    receivedNoted.notationMissing.established = false ∧ receivedNoted.notationOwed.established ∧
    issueCase.copiesRight.established ∧ copiesShort.copiesWrong.established ∧ copiesShort.copiesRight.established = false := by
  decide +kernel

theorem the_bill_content_is_a_target_the_description_follows_the_shipper_and_signature_or_record_is_needed :
    contentCase.contentComplete.established ∧ contentCase.contentGap.established = false ∧
    contentGap.contentGap.established ∧ contentGap.contentComplete.established = false ∧
    (contentGap.item "" contentGap.items.freight nr9Source).established = false ∧
    (contentGap.item "" contentGap.items.carrier nr4Source).established ∧
    contentCase.descriptionKept.established ∧ descriptionDeviates.descriptionDeviates.established ∧
    descriptionDeviates.descriptionKept.established = false ∧ descriptionLate.descriptionOwed.established = false ∧
    contentCase.signed.established ∧ stamped.imprintSuffices.established ∧ contentCase.imprintSuffices.established = false ∧
    unsignedBill.unsigned.established ∧ unsignedBill.signed.established = false ∧
    (electronicBill.recordEquals electronicSource).established ∧ (electronicTampered.recordEquals electronicSource).established = false ∧
    (electronicTampered.recordFails electronicSource).established := by
  decide +kernel

theorem the_presumption_needs_checked_container_contents_and_falls_only_to_a_reservation_with_statutory_content :
    presumeCase.presumes.established ∧ containerChecked.presumes.established ∧ containerChecked.containerPresumes.established ∧
    containerUnchecked.presumes.established = false ∧ containerUnchecked.containerNoPresumption.established ∧
    silentBill.silentPresumes.established ∧ presumeCase.silentPresumes.established = false ∧
    reservedBill.reservationRemoves.established ∧ reservedBill.presumes.established = false ∧
    reservedWrongEntry.reservationRemoves.established ∧ reservedReason.reservationRemoves.established ∧
    reservedNoChance.reservationRemoves.established ∧
    reservedEmpty.reservationInvalid.established ∧ reservedEmpty.reservationRemoves.established = false ∧
    reservedEmpty.presumes.established ∧ reservedBill.silentPresumes.established = false ∧
    wrongCarrier.reederBound.established ∧ noCarrierNamed.reederBound.established ∧ presumeCase.reederBound.established = false ∧
    presumeCase.reederNotBound.established ∧ unauthorisedWrongCarrier.reederBound.established = false ∧
    agentWrongCarrier.reederBound.established := by
  decide +kernel

theorem only_the_legitimate_holder_disposes_and_takes_delivery_against_return_all_originals_and_payment :
    holderBearer.legitNr1.established ∧ holderBearer.presumedEntitled.established ∧ holderOrder.legitNr2.established ∧
    holderEndorsed.legitNr2.established ∧ holderNamed.legitNr3.established ∧ holderNone.legitimate.established = false ∧
    holderNone.assertionBarred.established ∧ holderBearer.assertionAllowed.established ∧
    instructionOk.disposal.established ∧ instructionOk.mayExecute.established ∧ instructionOk.instructionLiable.established = false ∧
    instructionShort.mayNotExecute.established ∧ instructionShort.instructionLiable.established ∧
    instructionShort.instructionCap.established ∧ instructionShort.compensationCents = 3000000 ∧
    instructionKnew.mustNotExecute.established ∧ instructionNoHolder.noDisposal.established ∧
    deliveryCase.mayDemand.established ∧ deliveryCase.mustPay.established ∧ deliveryCase.deliveryOwed.established ∧
    deliveryCase.rightDelivery.established ∧ deliveryCase.wrongDelivery.established = false ∧ deliveryCase.compensationCents = 0 ∧
    deliveryUnpaid.deliveryNotOwed.established ∧ deliveryKnew.mustNotDeliver.established ∧ deliveryKnew.wrongDelivery.established ∧
    deliveryKnew.wrongCap.established ∧ deliveryKnew.compensationCents = 3000000 ∧ deliveryLowDamage.wrongCap.established = false ∧
    deliveryLowDamage.compensationCents = 1000000 ∧ deliveryWrongPerson.wrongDelivery.established ∧
    deliveryWrongPerson.compensationCents = 2000000 ∧ threeCopiesOneHolder.oneOriginal.established ∧
    deliveryCase.oneOriginal.established = false ∧ rivalHolders.severalHolders.established ∧ rivalHolders.saleAllowed.established ∧
    rivalNoSale.saleBarred.established ∧ rivalNoSale.saleAllowed.established = false ∧
    rivalNoDeposit.severalHoldersBreach.established ∧ rivalHolders.oneOriginal.established = false := by
  decide +kernel

theorem objections_and_rebuttal_are_limited_and_the_carrier_is_liable_for_wrong_entries_with_a_cap_at_the_loss_amount :
    objectionCase.objectionAllowed.established ∧ objectionReference.objectionBarred.established ∧
    objectionReference.referenceOnly.established ∧ objectionOther.objectionBarred.established ∧
    objectionOther.objectionAllowed.established = false ∧ objectionExecuting.executingObjection.established ∧
    objectionCase.executingObjection.established = false ∧
    consigneeBarCase.consigneeBar.established ∧ thirdBarCase.thirdBar.established ∧
    consigneeKnew.consigneeBar.established = false ∧ consigneeKnew.rebuttalOpen.established ∧
    foreignBillCase.consigneeBar.established = false ∧ foreignBillCase.executingRebut.established ∧
    consigneeBarCase.executingRebut.established = false ∧
    infoCase.infoLiable.established ∧ infoCase.infoCap.established ∧ infoCase.compensationCents = 3000000 ∧
    infoLowDamage.infoCap.established = false ∧ infoLowDamage.compensationCents = 1000000 ∧
    infoExcused.infoLiable.established = false ∧ infoExcused.excused.established ∧ infoExcused.compensationCents = 0 ∧
    silentDamaged.goodConditionLiable.established ∧ silentDamagedReserved.goodConditionLiable.established = false ∧
    earlyBoardBill.strictLiable.established ∧ earlyNotation.strictLiable.established ∧
    earlyBoardBill.infoLiable.established = false ∧ earlyBoardBill.compensationCents = 3000000 ∧
    infoCase.strictLiable.established = false ∧ infoCase.strictNot.established ∧
    reederWrongName.reederLiable.established ∧ reederNoKnowledge.reederLiable.established = false ∧
    reederNoKnowledge.reederExcused.established := by
  decide +kernel

theorem the_bill_works_like_delivery_a_detrimental_clause_does_not_bind_transferees_and_the_waybill_replaces_only_a_missing_bill :
    traditionCase.tradition.established ∧ traditionThirdCase.traditionThird.established ∧
    traditionNone.noTradition.established ∧ traditionNone.tradition.established = false ∧
    clauseCase.deviationEffective.established ∧ clauseVoid.deviationVoid.established ∧
    clauseVoid.deviationEffective.established = false ∧ clauseCase.clauseBarred.established ∧
    clauseSender.clauseAvailable.established ∧ clauseSender.clauseBarred.established = false ∧
    clauseNr1.clauseException.established ∧ clauseNr1.clauseBarred.established = false ∧
    waybillCase.waybillMay.established ∧ waybillAfterBill.waybillMay.established = false ∧ waybillAfterBill.waybillBarred.established ∧
    waybillCase.waybillContent.established ∧ waybillGap.waybillGap.established ∧ waybillGap.waybillContent.established = false ∧
    waybillCase.waybillProof.established ∧ waybillDisproved.waybillDisproved.established ∧
    waybillDisproved.waybillProof.established = false ∧
    waybillCase.waybillPresumes.established ∧ waybillReserved.waybillPresumes.established = false ∧
    waybillCase.waybillSigned.established ∧ waybillUnsigned.waybillUnsigned.established ∧
    (waybillCase.recordEquals waybillElectronicSource).established = false ∧
    (waybillElectronic.recordEquals waybillElectronicSource).established ∧
    (waybillTampered.recordFails waybillElectronicSource).established := by
  decide +kernel

private def mk (id description : String) (a : Claim) : PackageCase :=
  ⟨"hgb-bill-of-lading-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Tatsachen wie Verlangen, Übergabe, Übernahme, Unterschrift, Besitz, Kenntnis und Erkennbarkeit, Vorbehalt, Erfüllung der Voraussetzungen des § 512 und Gegenbeweis werden als Belege oder Eingaben übernommen; Beträge sind Cent."]⟩

def cases : List PackageCase := [
  mk "issue" "Der Ablader verlangt ein Orderkonnossement an die Order des Empfängers; der Kapitän stellt es nach Übernahme und Verladung in drei Originalen aus." issueCase,
  mk "issue-plain" "Das Konnossement wird lediglich an Order gestellt; gemeint ist die Order des Abladers." issuePlain,
  mk "issue-waived" "Im Stückgutfrachtvertrag ist etwas Abweichendes vereinbart; es besteht kein Anspruch auf ein Konnossement." issueWaived,
  mk "issue-no-demand" "Der Ablader verlangt kein Konnossement." issueNoDemand,
  mk "issue-no-choice" "Der Ablader hat keine der drei Ausstellungsarten gewählt." issueNoChoice,
  mk "signer-agent" "Ein anderer Zeichnungsbefugter des Reeders stellt das Konnossement aus." signerAgent,
  mk "signer-none" "Weder der Kapitän noch ein Zeichnungsbefugter stellt das Konnossement aus." signerNone,
  mk "other-hands-over" "Ein anderer als der benannte Ablader übergibt das Gut; der Befrachter gilt als Ablader." otherHandsOver,
  mk "no-shipper-named" "Es ist kein Ablader benannt; der Befrachter gilt als Ablader." noShipperNamed,
  mk "before-takeover" "Das Gut ist noch nicht übernommen; das Konnossement ist nicht auszustellen." beforeTakeover,
  mk "board-defective" "Das Bordkonnossement nennt das Schiff nicht." boardDefective,
  mk "received-bill" "Das Übernahmekonnossement wurde vor der Verladung ausgestellt; der Ablader verlangt den Bordvermerk, der fehlt." receivedBill,
  mk "received-noted" "Der Bordvermerk ist eingetragen." receivedNoted,
  mk "copies-short" "Der Ablader forderte drei Originale; ausgestellt sind zwei." copiesShort,
  mk "content" "Das Konnossement enthält alle zehn Angaben, die Beschreibung folgt der Mitteilung des Abladers; der Verfrachter hat unterzeichnet." contentCase,
  mk "content-gap" "Fracht und Maß des Gutes fehlen im Konnossement." contentGap,
  mk "description-deviates" "Das Konnossement beschreibt das Gut abweichend von der Mitteilung des Abladers." descriptionDeviates,
  mk "description-late" "Der Ablader hat seine Angaben nicht in Textform mitgeteilt." descriptionLate,
  mk "stamped" "Die Unterschrift ist durch Stempel nachgebildet." stamped,
  mk "unsigned" "Das Konnossement ist nicht unterzeichnet." unsignedBill,
  mk "electronic" "Ein elektronisches Konnossement erfüllt dieselben Funktionen bei gewahrter Authentizität und Integrität." electronicBill,
  mk "electronic-tampered" "Die Integrität der elektronischen Aufzeichnung ist nicht gewahrt." electronicTampered,
  mk "presume" "Das Konnossement beschreibt das Gut und trägt keinen Vorbehalt; es begründet die Vermutung der Übernahme wie beschrieben." presumeCase,
  mk "container-checked" "Der Inhalt eines geschlossenen Containers wurde überprüft und das Ergebnis eingetragen." containerChecked,
  mk "container-unchecked" "Der Inhalt des Containers wurde nicht überprüft; die Vermutung entfällt." containerUnchecked,
  mk "silent" "Das Konnossement schweigt über die äußere Verfassung; gute Verfassung wird vermutet." silentBill,
  mk "reserved" "Der Verfrachter trägt einen Vorbehalt mit Angabe der Verfassung des Gutes ein." reservedBill,
  mk "reserved-wrong-entry" "Der Vorbehalt nennt die unrichtige Angabe und die richtige." reservedWrongEntry,
  mk "reserved-reason" "Der Vorbehalt nennt den Grund für die Annahme der Unrichtigkeit." reservedReason,
  mk "reserved-no-chance" "Der Vorbehalt erklärt, weshalb keine Nachprüfung möglich war." reservedNoChance,
  mk "reserved-empty" "Der Vermerk enthält keine der vier vorgeschriebenen Angaben; die Vermutung bleibt." reservedEmpty,
  mk "wrong-carrier" "Der Kapitän stellt das Konnossement aus und nennt als Verfrachter eine Person, die nicht der Verfrachter ist." wrongCarrier,
  mk "no-carrier-named" "Im vom Kapitän ausgestellten Konnossement ist kein Verfrachter angegeben." noCarrierNamed,
  mk "agent-wrong-carrier" "Ein anderer Zeichnungsbefugter nennt den falschen Verfrachter." agentWrongCarrier,
  mk "unauthorised-wrong-carrier" "Ein Unbefugter nennt den falschen Verfrachter." unauthorisedWrongCarrier,
  mk "holder-bearer" "Der Inhaber eines Inhaberkonnossements ist legitimierter Besitzer und gilt als berechtigt." holderBearer,
  mk "holder-order" "Das Orderkonnossement benennt den Besitzer als Empfänger." holderOrder,
  mk "holder-endorsed" "Der Besitzer ist durch eine ununterbrochene Indossamentenreihe ausgewiesen." holderEndorsed,
  mk "holder-named" "Das Konnossement lautet auf den Namen des Besitzers." holderNamed,
  mk "holder-none" "Der Anspruchsteller besitzt das Konnossement nicht; er darf die Ansprüche nicht geltend machen." holderNone,
  mk "instruction" "Der Besitzer legt alle Ausfertigungen vor und erteilt eine Weisung." instructionOk,
  mk "instruction-short" "Der Verfrachter befolgt eine Weisung ohne Vorlage sämtlicher Ausfertigungen; der Schaden von 40 000 Euro wird auf 30 000 Euro begrenzt." instructionShort,
  mk "instruction-knew" "Der Verfrachter weiß, dass der Besitzer nicht berechtigt ist." instructionKnew,
  mk "instruction-no-holder" "Ein Nichtbesitzer erteilt eine Weisung." instructionNoHolder,
  mk "delivery" "Der legitimierte Besitzer verlangt nach Ankunft die Ablieferung gegen Rückgabe des Konnossements und Zahlung." deliveryCase,
  mk "delivery-unpaid" "Die ausstehenden Zahlungen sind nicht geleistet." deliveryUnpaid,
  mk "delivery-knew" "Der Verfrachter liefert trotz Kenntnis der fehlenden Berechtigung ab; der Schaden von 50 000 Euro wird auf 30 000 Euro begrenzt." deliveryKnew,
  mk "delivery-low-damage" "Der Schaden von 10 000 Euro liegt unter dem Verlustbetrag." deliveryLowDamage,
  mk "delivery-wrong-person" "Das Gut wird einem Nichtlegitimierten abgeliefert." deliveryWrongPerson,
  mk "rival-holders" "Zwei legitimierte Besitzer melden sich; der Verfrachter hinterlegt, benachrichtigt und darf die verderbliche Ware verkaufen." rivalHolders,
  mk "rival-no-sale" "Zwei Besitzer melden sich, die Ware ist nicht verderblich; kein Verkauf." rivalNoSale,
  mk "rival-no-deposit" "Zwei Besitzer melden sich; der Verfrachter hat das Gut nicht hinterlegt." rivalNoDeposit,
  mk "three-copies-one-holder" "Drei Originale sind ausgestellt, ein legitimierter Besitzer meldet sich; ihm ist abzuliefern." threeCopiesOneHolder,
  mk "objection" "Der Verfrachter wendet den Inhalt des Konnossements ein." objectionCase,
  mk "objection-reference" "Die Einwendung beruht auf einer nur in Bezug genommenen Vereinbarung." objectionReference,
  mk "objection-other" "Die Einwendung gehört zu keiner zugelassenen Art." objectionOther,
  mk "objection-executing" "Der ausführende Verfrachter erhebt eine Gültigkeitseinwendung." objectionExecuting,
  mk "consignee-bar" "Das Konnossement wird an den benannten Empfänger begeben; die Vermutungen sind nicht widerlegbar." consigneeBarCase,
  mk "third-bar" "Das Konnossement wird an einen Dritten übertragen; auch ihm gegenüber ist die Widerlegung ausgeschlossen." thirdBarCase,
  mk "consignee-knew" "Dem Empfänger war die Unrichtigkeit bekannt; die Vermutungen bleiben widerlegbar." consigneeKnew,
  mk "foreign-bill" "Der Berechtigte nimmt den ausführenden Verfrachter aus einem fremden Konnossement in Anspruch; er kann die Vermutungen widerlegen." foreignBillCase,
  mk "info" "Eine sollgemäße Angabe fehlt, der Verfrachter kannte die Lücke; der Schaden von 50 000 Euro wird auf 30 000 Euro begrenzt." infoCase,
  mk "info-low-damage" "Der Schaden von 10 000 Euro liegt unter dem Verlustbetrag." infoLowDamage,
  mk "info-excused" "Der Verfrachter kannte die Unrichtigkeit nicht und hätte sie auch nicht erkennen müssen." infoExcused,
  mk "silent-damaged" "Das Gut war äußerlich nicht in guter Verfassung; das Konnossement enthält weder Angabe noch Vorbehalt." silentDamaged,
  mk "silent-damaged-reserved" "Das Konnossement enthält einen Vorbehalt; die besondere Haftung für das Schweigen entfällt." silentDamagedReserved,
  mk "early-board-bill" "Ein Bordkonnossement wird vor der Übernahme des Gutes ausgestellt; der Verfrachter haftet ohne Verschulden." earlyBoardBill,
  mk "early-notation" "Ein Bordvermerk wird eingetragen, bevor das Gut an Bord ist." earlyNotation,
  mk "reeder-wrong-name" "Das vom Kapitän ausgestellte Konnossement nennt den Verfrachter falsch; der Reeder haftet mit." reederWrongName,
  mk "reeder-no-knowledge" "Der Aussteller kannte die Unrichtigkeit nicht und musste sie nicht kennen." reederNoKnowledge,
  mk "tradition" "Das Konnossement wird dem benannten Empfänger begeben; der Verfrachter hat das Gut im Besitz." traditionCase,
  mk "tradition-third" "Das Konnossement wird an einen Dritten übertragen." traditionThirdCase,
  mk "tradition-none" "Der Verfrachter hat das Gut nicht mehr im Besitz; die Traditionswirkung fehlt." traditionNone,
  mk "clause" "Eine nach § 512 wirksame Haftungsklausel im Konnossement zum Nachteil des Berechtigten ist dem Empfänger nicht entgegenzuhalten." clauseCase,
  mk "clause-void" "Die Voraussetzungen des § 512 sind nicht erfüllt; die Klausel ist unwirksam." clauseVoid,
  mk "clause-sender" "Das Konnossement wurde weder begeben noch übertragen; die Klausel bleibt anwendbar." clauseSender,
  mk "clause-nr1" "Die Bestimmung fällt unter § 512 Absatz 2 Nummer 1; die Sperre gilt nicht." clauseNr1,
  mk "waybill" "Der Verfrachter stellt statt eines Konnossements einen vollständigen, unterzeichneten Seefrachtbrief aus." waybillCase,
  mk "waybill-after-bill" "Ein Konnossement ist bereits ausgestellt; ein Seefrachtbrief ist nicht vorgesehen." waybillAfterBill,
  mk "waybill-gap" "Im Seefrachtbrief fehlt der Befrachter." waybillGap,
  mk "waybill-disproved" "Der Gegenbeweis gegen den Seefrachtbrief ist erbracht." waybillDisproved,
  mk "waybill-reserved" "Im Seefrachtbrief steht ein Vorbehalt mit Begründung; die Vermutung entfällt." waybillReserved,
  mk "waybill-unsigned" "Der Seefrachtbrief ist nicht unterzeichnet." waybillUnsigned,
  mk "waybill-electronic" "Ein elektronischer Seefrachtbrief erfüllt dieselben Funktionen." waybillElectronic,
  mk "waybill-tampered" "Die Authentizität des elektronischen Seefrachtbriefs ist nicht gewahrt." waybillTampered
]

end Examples

def package : Package :=
  ⟨"bill-of-lading", "Konnossement und Seefrachtbrief nach §§ 513–526 HGB", Examples.cases⟩

end GermanLegalLean.HGB.BillOfLading
