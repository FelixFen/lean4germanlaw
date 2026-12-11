import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.CarriageClaims

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 439
abbrev oneYearSource := "hgb.439.1.1.claims-from-carriage-expire-in-one-year"
abbrev qualifiedSource := "hgb.439.1.2.three-years-for-intent-or-equivalent-fault"
abbrev deliverySource := "hgb.439.2.1.period-begins-at-the-end-of-the-day-of-delivery"
abbrev dueSource := "hgb.439.2.2.undelivered-goods-start-at-the-day-delivery-was-due"
abbrev recourseSource := "hgb.439.2.3.recourse-starts-with-final-judgment-or-satisfaction"
abbrev holdSource := "hgb.439.3.1.claim-declaration-suspends-until-rejection"
abbrev holdFormSource := "hgb.439.3.2.claim-and-rejection-need-text-form"
abbrev noRenewalSource := "hgb.439.3.3.further-declaration-does-not-suspend-again"
abbrev agreementSource := "hgb.439.4.1.change-only-by-negotiated-agreement"
-- § 440
abbrev pledgeSource := "hgb.440.1.1.pledge-for-all-claims-from-the-contract"
abbrev pledgeOtherSource := "hgb.440.1.2.pledge-for-undisputed-claims-from-other-contracts"
abbrev pledgePapersSource := "hgb.440.1.3.pledge-extends-to-accompanying-papers"
abbrev possessionSource := "hgb.440.2.1.pledge-lasts-while-the-carrier-holds-the-goods"
abbrev afterDeliverySource := "hgb.440.3.1.pledge-survives-delivery-if-asserted-in-court-within-three-days"
abbrev noticeConsigneeSource := "hgb.440.4.1.threat-and-notices-go-to-the-consignee-entitled-to-dispose"
abbrev noticeSenderSource := "hgb.440.4.2.sender-if-consignee-is-unknown-or-refuses"
-- § 441
abbrev lastCarrierSource := "hgb.441.1.1.last-carrier-exercises-the-rights-of-the-preceding-carriers"
abbrev predecessorPledgeSource := "hgb.441.1.2.pledge-of-each-preceding-carrier-lasts-as-long-as-the-last"
abbrev subrogationSource := "hgb.441.2.1.claim-and-pledge-pass-to-the-satisfying-carrier"
abbrev forwarderSource := "hgb.441.3.1.paragraphs-1-and-2-apply-to-a-forwarder"
-- § 442
abbrev ageSource := "hgb.442.1.1.later-pledge-ranks-before-the-earlier"
abbrev behindSource := "hgb.442.2.1.dispatch-pledges-rank-before-other-pledges-and-advance-pledges"
-- § 443
abbrev ladescheinSource := "hgb.443.1.1.carrier-may-issue-a-bill-of-lading-with-the-data-of-408"
abbrev signedSource := "hgb.443.1.2.carrier-signs-printed-or-stamped-signature-suffices"
abbrev orderNamedSource := "hgb.443.2.1.order-bill-names-the-person-to-whose-order-delivery-is-made"
abbrev orderSenderSource := "hgb.443.2.2.without-a-name-the-bill-is-to-the-order-of-the-sender"
abbrev electronicSource := "hgb.443.3.1.electronic-record-is-equal-to-the-bill"
-- § 444
abbrev presumptionSource := "hgb.444.1.1.bill-presumes-receipt-as-described"
abbrev consigneeBarSource := "hgb.444.2.1.no-rebuttal-against-the-named-consignee"
abbrev thirdBarSource := "hgb.444.2.2.same-against-a-third-party-transferee"
abbrev executingSource := "hgb.444.2.3.no-bar-against-the-executing-carrier-for-a-foreign-bill"
abbrev onlyEntitledSource := "hgb.444.3.1.claims-only-by-the-person-entitled-under-the-bill"
abbrev presumedEntitledSource := "hgb.444.3.2.legitimate-holder-is-presumed-entitled"
abbrev bearerSource := "hgb.444.3.3.nr1.bill-payable-to-bearer"
abbrev orderHolderSource := "hgb.444.3.3.nr2.order-bill-naming-the-holder-or-with-an-unbroken-chain"
abbrev namedHolderSource := "hgb.444.3.3.nr3.bill-in-the-name-of-the-holder"
-- § 445
abbrev demandSource := "hgb.445.1.1.holder-may-demand-delivery-after-arrival"
abbrev payFreightSource := "hgb.445.1.2.demanding-holder-must-pay-the-freight"
abbrev returnSource := "hgb.445.2.1.delivery-only-against-return-of-the-bill-and-payment"
abbrev refuseHolderSource := "hgb.445.2.2.no-delivery-to-a-holder-known-not-to-be-entitled"
abbrev wrongDeliverySource := "hgb.445.3.1.liability-for-delivery-to-the-wrong-person"
abbrev wrongCapSource := "hgb.445.3.2.liability-capped-at-the-amount-for-loss"
-- § 446
abbrev disposalSource := "hgb.446.1.1.right-of-disposal-belongs-to-the-legitimate-holder"
abbrev presentSource := "hgb.446.1.2.instructions-only-against-presentation-of-the-bill"
abbrev refuseInstructionSource := "hgb.446.1.3.no-instruction-of-a-holder-known-not-to-be-entitled"
abbrev instructionLiabilitySource := "hgb.446.2.1.liability-for-instructions-followed-without-presentation"
abbrev instructionCapSource := "hgb.446.2.2.liability-capped-at-the-amount-for-loss"
-- § 447
abbrev objectionSource := "hgb.447.1.1.objections-limited-to-validity-content-and-direct-claims"
abbrev referenceSource := "hgb.447.1.2.agreement-only-referred-to-is-not-content-of-the-bill"
abbrev executingObjectionSource := "hgb.447.2.1.executing-carrier-may-raise-the-same-objections"
-- § 448
abbrev traditionSource := "hgb.448.1.issue-to-the-named-consignee-equals-delivery-of-the-goods"
abbrev traditionThirdSource := "hgb.448.2.transfer-to-a-third-party-equals-delivery-of-the-goods"
-- § 449
abbrev negotiationSource := "hgb.449.1.1.deviation-from-liability-rules-only-by-negotiated-agreement"
abbrev billClauseSource := "hgb.449.1.2.carrier-cannot-rely-on-a-detrimental-clause-of-the-bill"
abbrev standardCapSource := "hgb.449.2.1.standard-terms-may-set-another-cap"
abbrev capRangeSource := "hgb.449.2.1.nr1.cap-between-two-and-forty-units-with-notice"
abbrev capWorseSource := "hgb.449.2.1.nr2.cap-less-favourable-to-the-user"
abbrev senderLimitSource := "hgb.449.2.2.standard-terms-may-limit-the-senders-liability"
abbrev consumerBarSource := "hgb.449.3.1.consumer-sender-never-to-his-detriment"
abbrev foreignLawSource := "hgb.449.4.1.paragraphs-1-to-3-apply-despite-foreign-law-if-both-places-domestic"
-- § 450
abbrev seaScopeSource := "hgb.450.1.1.carriage-on-inland-and-sea-waters-without-transhipment"
abbrev billOfLadingSource := "hgb.450.1.nr1.bill-of-lading-issued"
abbrev seaLongerSource := "hgb.450.1.nr2.sea-stretch-is-the-longer"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt
private def dayCount (a b : PlainDate) : Nat := (b.toDaysSinceUNIXEpoch.val - a.toDaysSinceUNIXEpoch.val).toNat

inductive Kind where
  | commission | carrier | forwarder | warehouse | seaCarrier
  deriving BEq, DecidableEq, Repr

/-- Ein Pfandrecht am Gut: Inhaber, Art (§§ 397, 440, 464, 475b, 495), Entstehungstag. -/
structure Pledge where
  holder : String
  kind : Kind
  arisen : PlainDate
  byDispatch : Evidence := .unknown
  forAdvance : Evidence := .unknown
  deriving Repr

inductive Hold where
  | none | open_ | days (n : Nat)
  deriving BEq, DecidableEq, Repr

inductive Objection where
  | validity | content | direct | other
  deriving BEq, DecidableEq, Repr

def firstDay : PlainDate := date("2026-01-01")

structure Claim where
  subject : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  carriage : Evidence := .unknown
  -- § 439
  intent : Evidence := .unknown
  equivalentFault : Evidence := .unknown
  delivered : Option PlainDate := none
  dueDelivery : Option PlainDate := none
  recourse : Bool := false
  judgmentFinal : Option PlainDate := none
  satisfied : Option PlainDate := none
  informedInTime : Evidence := .unknown
  declaration : Option PlainDate := none
  declarationText : Evidence := .unknown
  rejection : Option PlainDate := none
  rejectionText : Evidence := .unknown
  repeatDeclaration : Evidence := .unknown
  limitationAgreement : Evidence := .unknown
  agreementNegotiated : Evidence := .unknown
  agreedYears : Nat := 0
  -- § 440
  handedOver : Evidence := .unknown
  senderGoods : Evidence := .unknown
  thirdConsent : Evidence := .unknown
  contractClaim : Evidence := .unknown
  otherClaim : Evidence := .unknown
  undisputed : Evidence := .unknown
  papers : Evidence := .unknown
  inPossession : Evidence := .unknown
  documentControl : Evidence := .unknown
  deliveryDay : Option PlainDate := none
  suitDay : Option PlainDate := none
  goodsWithConsignee : Evidence := .unknown
  consigneeKnown : Evidence := .unknown
  consigneeRefuses : Evidence := .unknown
  -- § 441
  successive : Evidence := .unknown
  lastCollects : Evidence := .unknown
  lastPledgeLasts : Evidence := .unknown
  satisfiedBySuccessor : Evidence := .unknown
  forwarderTookPart : Evidence := .unknown
  -- § 442
  first : Pledge := ⟨"", .carrier, firstDay, .unknown, .unknown⟩
  second : Pledge := ⟨"", .carrier, firstDay, .unknown, .unknown⟩
  sameGoods : Evidence := .unknown
  -- § 443
  billIssued : Evidence := .unknown
  billComplete : Evidence := .unknown
  handSigned : Evidence := .unknown
  imprintSigned : Evidence := .unknown
  orderForm : Evidence := .unknown
  consigneeNamed : Evidence := .unknown
  electronicRecord : Evidence := .unknown
  sameFunctions : Evidence := .unknown
  authentic : Evidence := .unknown
  integral : Evidence := .unknown
  -- § 444
  issuedToConsignee : Evidence := .unknown
  transferredToThird : Evidence := .unknown
  knewIncorrect : Evidence := .unknown
  againstExecuting : Evidence := .unknown
  issuedByExecuting : Evidence := .unknown
  rebutted : Evidence := .unknown
  assertedByEntitled : Evidence := .unknown
  bearerForm : Evidence := .unknown
  namesHolder : Evidence := .unknown
  endorsementChain : Evidence := .unknown
  namedForm : Evidence := .unknown
  holdsBill : Evidence := .unknown
  -- § 445
  arrived : Evidence := .unknown
  demandsDelivery : Evidence := .unknown
  returned : Evidence := .unknown
  paid : Evidence := .unknown
  knewNotEntitled : Evidence := .unknown
  deliveredToHolder : Evidence := .unknown
  damageToEntitled : Evidence := .unknown
  damageCents : Nat := 0
  lossCents : Nat := 0
  -- § 446
  presented : Evidence := .unknown
  instructionFollowed : Evidence := .unknown
  -- § 447
  objectionRaised : Evidence := .unknown
  objection : Objection := .other
  basedOnReference : Evidence := .unknown
  -- § 448
  carrierHasGoods : Evidence := .unknown
  -- § 449
  letter : Evidence := .unknown
  deviates : Evidence := .unknown
  negotiated : Evidence := .unknown
  clauseInBill : Evidence := .unknown
  standardTerms : Evidence := .unknown
  limitsCarrier : Evidence := .unknown
  /-- Vereinbarter Betrag je Kilogramm in Hundertstel Rechnungseinheiten. -/
  unitsHundredths : Nat := 0
  noticeOfDeviation : Evidence := .unknown
  limitsSender : Evidence := .unknown
  consumer : Evidence := .unknown
  toDetriment : Evidence := .unknown
  foreignLaw : Evidence := .unknown
  pickupDomestic : Evidence := .unknown
  deliveryDomestic : Evidence := .unknown
  -- § 450
  bothWaters : Evidence := .unknown
  transhipment : Evidence := .unknown
  billOfLading : Evidence := .unknown
  seaKm : Nat := 0
  inlandKm : Nat := 0
  deriving Repr

/-- Gesetzlicher Höchstbetrag nach § 431 Abs. 1: 8,33 Rechnungseinheiten je Kilogramm. -/
def statutoryUnitsHundredths : Nat := 833

def Claim.scope (a : Claim) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Claim.under (a : Claim) (source : String) : Guard := .all [
  a.scope source,
  .fact "Die Beförderung unterliegt den Vorschriften des Unterabschnitts" a.carriage [source]]

def Claim.bill (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Ein Ladeschein ist ausgestellt" a.billIssued [source]]

/-! ### § 439: Verjährung -/

def Claim.qualified (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .any [.fact "Der Anspruch beruht auf Vorsatz" a.intent [source],
        .fact "Ein dem Vorsatz nach § 435 gleichstehendes Verschulden liegt vor" a.equivalentFault [source]]]

def Claim.oneYear (a : Claim) : Guard := .all [
  a.under oneYearSource,
  .deny (.fact "Der Anspruch beruht auf Vorsatz" a.intent [oneYearSource]),
  .deny (.fact "Ein dem Vorsatz nach § 435 gleichstehendes Verschulden liegt vor" a.equivalentFault [oneYearSource])]

def Claim.agreementEffective (a : Claim) : Guard := .all [
  a.under agreementSource,
  .fact "Die Verjährung wird durch Vereinbarung erleichtert oder erschwert" a.limitationAgreement [agreementSource],
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.agreementNegotiated [agreementSource]]

def Claim.agreementVoid (a : Claim) : Guard := .all [
  a.under agreementSource,
  .fact "Die Verjährung wird durch Vereinbarung erleichtert oder erschwert" a.limitationAgreement [agreementSource],
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.agreementNegotiated [agreementSource])]

/-- Verjährungsfrist in Jahren: vereinbart (nur wenn ausgehandelt), sonst drei Jahre bei Vorsatz, sonst ein Jahr. -/
def Claim.years (a : Claim) : Nat :=
  if a.agreementEffective.established && a.agreedYears > 0 then a.agreedYears
  else if (a.qualified qualifiedSource).established then 3 else 1

def Claim.ordinaryEvent (a : Claim) : Option PlainDate := a.delivered.orElse fun _ => a.dueDelivery

/-- Tag, mit dessen Ablauf die Verjährung beginnt. -/
def Claim.event (a : Claim) : Option PlainDate :=
  if a.recourse then
    match a.informedInTime with
    | .yes => a.judgmentFinal.orElse fun _ => a.satisfied
    | .no => a.ordinaryEvent
    | _ => none
  else a.ordinaryEvent

def Claim.start (a : Claim) : Option PlainDate := a.event.map (·.addDays 1)

def Claim.baseEnd (a : Claim) : Option PlainDate :=
  a.start.map fun s => (s.addYearsClip (Int.ofNat a.years)).subDays 1

/-- Hemmung: nur durch textförmliche Erklärung vor Fristablauf; sie endet mit der textförmlichen Ablehnung. -/
def Claim.hold (a : Claim) : Hold :=
  match a.baseEnd, a.declaration with
  | some e, some d =>
    if a.declarationText == .yes && onOrBefore d e then
      match a.rejection with
      | some r => if a.rejectionText == .yes then .days (dayCount d r) else .open_
      | none => .open_
    else .none
  | _, _ => .none

def Claim.lastDay? (a : Claim) : Option PlainDate :=
  match a.baseEnd, a.hold with
  | some e, .none => some e
  | some e, .days n => some (e.addDays (.ofNat n))
  | _, _ => none

def Claim.expired (a : Claim) : Guard :=
  match a.lastDay? with
  | some e => .all [a.under oneYearSource, .check "Das Fristende liegt vor dem Prüftag" (compare e a.atTime.day == .lt)]
  | none => .fact "Das Fristende steht fest" .unknown [oneYearSource]

def Claim.running (a : Claim) : Guard :=
  match a.lastDay? with
  | some e => .all [a.under oneYearSource, .check "Das Fristende liegt nicht vor dem Prüftag" (compare e a.atTime.day != .lt)]
  | none => .fact "Das Fristende steht fest" .unknown [oneYearSource]

def Claim.fromDelivery (a : Claim) : Guard := .all [
  a.under deliverySource,
  .check "Das Gut wurde abgeliefert und der Fristbeginn richtet sich nach der Ablieferung"
    (a.delivered.isSome && a.event == a.delivered)]

def Claim.fromDueDate (a : Claim) : Guard := .all [
  a.under dueSource,
  .check "Das Gut wurde nicht abgeliefert; der Fristbeginn richtet sich nach dem Tag der gebotenen Ablieferung"
    (a.delivered.isNone && a.dueDelivery.isSome && a.event == a.dueDelivery)]

def Claim.recourseStart (a : Claim) : Guard := .all [
  a.under recourseSource,
  .check "Es handelt sich um einen Rückgriffsanspruch" a.recourse,
  .fact "Der Rückgriffsschuldner wurde binnen drei Monaten unterrichtet" a.informedInTime [recourseSource],
  .check "Urteil oder Befriedigung liegt vor" a.event.isSome]

def Claim.recourseUninformed (a : Claim) : Guard := .all [
  a.under recourseSource,
  .check "Es handelt sich um einen Rückgriffsanspruch" a.recourse,
  .deny (.fact "Der Rückgriffsschuldner wurde binnen drei Monaten unterrichtet" a.informedInTime [recourseSource])]

def Claim.suspended (a : Claim) : Guard := .all [
  a.under holdSource,
  .check "Die Verjährung ist gehemmt" (a.hold != .none)]

def Claim.suspensionEnded (a : Claim) : Guard := .all [
  a.under holdSource,
  .check "Die Ablehnung beendet die Hemmung" (match a.hold with | .days _ => true | _ => false)]

def Claim.suspensionOpen (a : Claim) : Guard := .all [
  a.under holdSource,
  .check "Die Hemmung dauert an" (a.hold == .open_)]

def Claim.textFormMet (a : Claim) : Guard := .all [
  a.under holdFormSource,
  .check "Eine Erklärung liegt vor" a.declaration.isSome,
  .fact "Die Erklärung ist in Textform abgegeben" a.declarationText [holdFormSource]]

def Claim.textFormMissed (a : Claim) : Guard := .all [
  a.under holdFormSource,
  .check "Eine Erklärung liegt vor" a.declaration.isSome,
  .deny (.fact "Die Erklärung ist in Textform abgegeben" a.declarationText [holdFormSource])]

def Claim.noRenewal (a : Claim) : Guard := .all [
  a.under noRenewalSource,
  .fact "Eine weitere Erklärung betrifft denselben Ersatzanspruch" a.repeatDeclaration [noRenewalSource],
  .check "Die erste Erklärung hat bereits gehemmt" (a.hold != .none)]

/-! ### § 440: Pfandrecht -/

def Claim.ownedOrConsented (a : Claim) (source : String) : Guard := .all [
  .fact "Das Gut ist dem Frachtführer zur Beförderung übergeben" a.handedOver [source],
  .any [.fact "Das Gut gehört dem Absender" a.senderGoods [source],
        .fact "Ein Dritter, dessen Gut es ist, hat der Beförderung zugestimmt" a.thirdConsent [source]]]

def Claim.pledgeContract (a : Claim) (source : String) : Guard := .all [
  a.under source, a.ownedOrConsented source,
  .fact "Die Forderung stammt aus dem Frachtvertrag" a.contractClaim [source]]

def Claim.pledgeOther (a : Claim) : Guard := .all [
  a.under pledgeOtherSource,
  .fact "Das Gut ist dem Frachtführer zur Beförderung übergeben" a.handedOver [pledgeOtherSource],
  .fact "Das Gut gehört dem Absender" a.senderGoods [pledgeOtherSource],
  .fact "Die Forderung stammt aus einem anderen Fracht-, Seefracht-, Speditions- oder Lagervertrag mit dem Absender" a.otherClaim [pledgeOtherSource],
  .fact "Die Forderung ist unbestritten" a.undisputed [pledgeOtherSource]]

def Claim.pledgeAny (a : Claim) (source : String) : Guard := .any [a.pledgeContract source, a.pledgeOther]

def Claim.pledgePapers (a : Claim) : Guard := .all [
  a.pledgeAny pledgePapersSource,
  .fact "Es bestehen Begleitpapiere zum Gut" a.papers [pledgePapersSource]]

def Claim.holds (a : Claim) (source : String) : Guard := .any [
  .fact "Der Frachtführer hat das Gut in seinem Besitz" a.inPossession [source],
  .fact "Der Frachtführer kann mittels Konnossements, Ladescheins oder Lagerscheins darüber verfügen" a.documentControl [source]]

def Claim.suitInTime (a : Claim) : Bool :=
  match a.deliveryDay, a.suitDay with
  | some d, some j => onOrBefore d j && onOrBefore j (d.addDays 3)
  | _, _ => false

def Claim.survivesDelivery (a : Claim) : Guard := .all [
  a.pledgeAny afterDeliverySource,
  .check "Das Gut ist abgeliefert" a.deliveryDay.isSome,
  .check "Das Pfandrecht ist binnen drei Tagen nach der Ablieferung gerichtlich geltend gemacht" a.suitInTime,
  .fact "Das Gut ist noch im Besitz des Empfängers" a.goodsWithConsignee [afterDeliverySource]]

def Claim.lostByDelivery (a : Claim) : Guard := .all [
  a.pledgeAny afterDeliverySource,
  .check "Das Gut ist abgeliefert" a.deliveryDay.isSome,
  .any [.deny (.check "Das Pfandrecht ist binnen drei Tagen nach der Ablieferung gerichtlich geltend gemacht" a.suitInTime),
        .deny (.fact "Das Gut ist noch im Besitz des Empfängers" a.goodsWithConsignee [afterDeliverySource])]]

def Claim.lasts (a : Claim) : Guard := .all [a.pledgeAny possessionSource, a.holds possessionSource]

def Claim.ceased (a : Claim) : Guard := .all [
  a.pledgeAny possessionSource,
  .deny (a.holds possessionSource),
  .check "Das Gut ist nicht abgeliefert" a.deliveryDay.isNone]

def Claim.noticeToConsignee (a : Claim) : Guard := .all [
  a.under noticeConsigneeSource,
  .fact "Der verfügungsberechtigte Empfänger ist zu ermitteln" a.consigneeKnown [noticeConsigneeSource],
  .deny (.fact "Der Empfänger verweigert die Annahme des Gutes" a.consigneeRefuses [noticeConsigneeSource])]

def Claim.noticeToSender (a : Claim) : Guard := .all [
  a.under noticeSenderSource,
  .any [.deny (.fact "Der verfügungsberechtigte Empfänger ist zu ermitteln" a.consigneeKnown [noticeSenderSource]),
        .fact "Der Empfänger verweigert die Annahme des Gutes" a.consigneeRefuses [noticeSenderSource]]]

/-! ### § 441: Nachfolgender Frachtführer -/

def Claim.succession (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Mehrere Frachtführer haben nacheinander befördert" a.successive [source]]

def Claim.lastExercises (a : Claim) : Guard := .all [
  a.succession lastCarrierSource,
  .fact "Der letzte Frachtführer hat bei der Ablieferung die Forderungen der vorhergehenden einzuziehen" a.lastCollects [lastCarrierSource]]

def Claim.predecessorPledge (a : Claim) : Guard := .all [
  a.succession predecessorPledgeSource,
  .fact "Das Pfandrecht des letzten Frachtführers besteht" a.lastPledgeLasts [predecessorPledgeSource]]

def Claim.subrogation (a : Claim) : Guard := .all [
  a.succession subrogationSource,
  .fact "Ein vorhergehender Frachtführer wird von einem nachgehenden befriedigt" a.satisfiedBySuccessor [subrogationSource]]

def Claim.forwarderEquals (a : Claim) : Guard := .all [
  a.succession forwarderSource,
  .fact "Ein Spediteur hat an der Beförderung mitgewirkt" a.forwarderTookPart [forwarderSource]]

/-! ### § 442: Rang mehrerer Pfandrechte -/

def Pledge.dispatch (p : Pledge) (source : String) : Guard :=
  .fact s!"Das Pfandrecht von {p.holder} ist durch Versendung oder Beförderung entstanden" p.byDispatch [source]

def Claim.sameGoodsG (a : Claim) (source : String) : Guard :=
  .fact "Die Pfandrechte bestehen an demselben Gut" a.sameGoods [source]

/-- § 442 Abs. 1: unter den Beförderungspfandrechten geht das später entstandene vor. -/
def Claim.laterRanksFirst (a : Claim) (x y : Pledge) : Guard := .all [
  a.scope ageSource, a.sameGoodsG ageSource, x.dispatch ageSource, y.dispatch ageSource,
  .deny (.fact "Das Pfandrecht sichert Vorschüsse" x.forAdvance [ageSource]),
  .deny (.fact "Das Pfandrecht sichert Vorschüsse" y.forAdvance [ageSource]),
  .check "Das Pfandrecht ist später entstanden" (compare x.arisen y.arisen == .gt)]

def Claim.sameAge (a : Claim) : Guard := .all [
  a.scope ageSource, a.sameGoodsG ageSource, a.first.dispatch ageSource, a.second.dispatch ageSource,
  .deny (.fact "Das Pfandrecht sichert Vorschüsse" a.first.forAdvance [ageSource]),
  .deny (.fact "Das Pfandrecht sichert Vorschüsse" a.second.forAdvance [ageSource]),
  .check "Beide Pfandrechte sind am selben Tag entstanden" (a.first.arisen == a.second.arisen)]

/-- § 442 Abs. 2: Beförderungspfandrechte gehen Pfandrechten des Kommissionärs und Lagerhalters ohne Versendung
    sowie Vorschusspfandrechten vor. -/
def Claim.outranksOthers (a : Claim) (x y : Pledge) : Guard := .all [
  a.scope behindSource, a.sameGoodsG behindSource, x.dispatch behindSource,
  .deny (.fact "Das Pfandrecht sichert Vorschüsse" x.forAdvance [behindSource]),
  .any [
    .all [.deny (y.dispatch behindSource), .check "Das andere Pfandrecht ist das des Kommissionärs oder Lagerhalters"
            (y.kind == .commission || y.kind == .warehouse)],
    .all [.fact "Das andere Pfandrecht sichert Vorschüsse" y.forAdvance [behindSource],
          .check "Das andere Pfandrecht ist das des Spediteurs, Frachtführers oder Verfrachters"
            (y.kind == .forwarder || y.kind == .carrier || y.kind == .seaCarrier)]]]

/-! ### §§ 443 und 444: Ladeschein -/

def Claim.issuedBill (a : Claim) : Guard := .all [
  a.bill ladescheinSource,
  .fact "Der Ladeschein betrifft die Verpflichtung zur Ablieferung des Gutes und ist vom Frachtführer ausgestellt" a.billIssued [ladescheinSource]]

def Claim.completeBill (a : Claim) : Guard := .all [
  a.bill ladescheinSource,
  .fact "Der Ladeschein enthält die Angaben des § 408 Abs. 1" a.billComplete [ladescheinSource]]

def Claim.incompleteBill (a : Claim) : Guard := .all [
  a.bill ladescheinSource,
  .deny (.fact "Der Ladeschein enthält die Angaben des § 408 Abs. 1" a.billComplete [ladescheinSource])]

def Claim.signed (a : Claim) : Guard := .all [
  a.bill signedSource,
  .any [.fact "Der Frachtführer hat eigenhändig unterzeichnet" a.handSigned [signedSource],
        .fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [signedSource]]]

def Claim.unsigned (a : Claim) : Guard := .all [
  a.bill signedSource,
  .deny (.fact "Der Frachtführer hat eigenhändig unterzeichnet" a.handSigned [signedSource]),
  .deny (.fact "Die Unterschrift ist durch Druck oder Stempel nachgebildet" a.imprintSigned [signedSource])]

def Claim.orderNamed (a : Claim) : Guard := .all [
  a.bill orderNamedSource,
  .fact "Der Ladeschein ist an Order gestellt" a.orderForm [orderNamedSource],
  .fact "Der Ladeschein nennt den, an dessen Order das Gut abgeliefert werden soll" a.consigneeNamed [orderNamedSource]]

def Claim.orderSender (a : Claim) : Guard := .all [
  a.bill orderSenderSource,
  .fact "Der Ladeschein ist an Order gestellt" a.orderForm [orderSenderSource],
  .deny (.fact "Der Ladeschein nennt den, an dessen Order das Gut abgeliefert werden soll" a.consigneeNamed [orderSenderSource])]

def Claim.electronic (a : Claim) : Guard := .all [
  a.under electronicSource,
  .fact "Eine elektronische Aufzeichnung liegt vor" a.electronicRecord [electronicSource],
  .fact "Sie erfüllt dieselben Funktionen wie der Ladeschein" a.sameFunctions [electronicSource],
  .fact "Die Authentizität ist gewahrt" a.authentic [electronicSource],
  .fact "Die Integrität ist gewahrt" a.integral [electronicSource]]

def Claim.notElectronic (a : Claim) : Guard := .all [
  a.under electronicSource,
  .fact "Eine elektronische Aufzeichnung liegt vor" a.electronicRecord [electronicSource],
  .any [.deny (.fact "Sie erfüllt dieselben Funktionen wie der Ladeschein" a.sameFunctions [electronicSource]),
        .deny (.fact "Die Authentizität ist gewahrt" a.authentic [electronicSource]),
        .deny (.fact "Die Integrität ist gewahrt" a.integral [electronicSource])]]

def Claim.presumption (a : Claim) : Guard := .all [
  a.bill presumptionSource,
  .deny (.fact "Die Vermutung ist widerlegt" a.rebutted [presumptionSource])]

/-- Die Ausnahme des § 444 Abs. 2 Satz 3: Inanspruchnahme des ausführenden Frachtführers aus einem fremden Ladeschein. -/
def Claim.foreignBill (a : Claim) (source : String) : Guard := .all [
  .fact "Der Berechtigte nimmt den ausführenden Frachtführer nach § 437 in Anspruch" a.againstExecuting [source],
  .deny (.fact "Der Ladeschein wurde vom ausführenden Frachtführer oder einem Zeichnungsbefugten ausgestellt" a.issuedByExecuting [source])]

def Claim.consigneeBar (a : Claim) : Guard := .all [
  a.bill consigneeBarSource,
  .fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [consigneeBarSource],
  .deny (.fact "Dem Empfänger war die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [consigneeBarSource]),
  .deny (a.foreignBill consigneeBarSource)]

def Claim.thirdBar (a : Claim) : Guard := .all [
  a.bill thirdBarSource,
  .fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [thirdBarSource],
  .deny (.fact "Dem Dritten war die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [thirdBarSource]),
  .deny (a.foreignBill thirdBarSource)]

def Claim.rebuttalOpen (a : Claim) : Guard := .all [
  a.bill consigneeBarSource,
  .any [.fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [consigneeBarSource],
        .fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [consigneeBarSource]],
  .any [.fact "Dem Erwerber war die Unrichtigkeit bekannt oder grob fahrlässig unbekannt" a.knewIncorrect [consigneeBarSource],
        a.foreignBill consigneeBarSource]]

def Claim.foreignBillGuard (a : Claim) : Guard := .all [a.bill executingSource, a.foreignBill executingSource]

def Claim.legitNr1 (a : Claim) : Guard := .all [
  a.bill bearerSource,
  .fact "Der Ladeschein lautet auf den Inhaber" a.bearerForm [bearerSource],
  .fact "Der Besitzer hat den Ladeschein" a.holdsBill [bearerSource]]

def Claim.legitNr2 (a : Claim) : Guard := .all [
  a.bill orderHolderSource,
  .fact "Der Ladeschein lautet an Order" a.orderForm [orderHolderSource],
  .any [.fact "Der Ladeschein benennt den Besitzer als Empfänger" a.namesHolder [orderHolderSource],
        .fact "Der Besitzer ist durch eine ununterbrochene Reihe von Indossamenten ausgewiesen" a.endorsementChain [orderHolderSource]],
  .fact "Der Besitzer hat den Ladeschein" a.holdsBill [orderHolderSource]]

def Claim.legitNr3 (a : Claim) : Guard := .all [
  a.bill namedHolderSource,
  .fact "Der Ladeschein lautet auf den Namen des Besitzers" a.namedForm [namedHolderSource],
  .fact "Der Besitzer hat den Ladeschein" a.holdsBill [namedHolderSource]]

def Claim.legitimate (a : Claim) : Guard := .any [a.legitNr1, a.legitNr2, a.legitNr3]

def Claim.presumedEntitled (a : Claim) : Guard := .all [
  a.bill presumedEntitledSource,
  .any [.fact "Der Ladeschein lautet auf den Inhaber" a.bearerForm [presumedEntitledSource],
        .fact "Der Ladeschein lautet an Order" a.orderForm [presumedEntitledSource],
        .fact "Der Ladeschein lautet auf den Namen des Besitzers" a.namedForm [presumedEntitledSource]],
  a.legitimate]

def Claim.assertionAllowed (a : Claim) : Guard := .all [
  a.bill onlyEntitledSource,
  .fact "Der aus dem Ladeschein Berechtigte macht den Anspruch geltend" a.assertedByEntitled [onlyEntitledSource]]

def Claim.assertionBarred (a : Claim) : Guard := .all [
  a.bill onlyEntitledSource,
  .deny (.fact "Der aus dem Ladeschein Berechtigte macht den Anspruch geltend" a.assertedByEntitled [onlyEntitledSource])]

/-! ### § 445: Ablieferung gegen Rückgabe -/

def Claim.mayDemand (a : Claim) : Guard := .all [
  a.bill demandSource,
  .fact "Das Gut ist an der Ablieferungsstelle angekommen" a.arrived [demandSource],
  a.legitimate]

def Claim.mustPay (a : Claim) : Guard := .all [
  a.bill payFreightSource,
  .fact "Das Gut ist an der Ablieferungsstelle angekommen" a.arrived [payFreightSource],
  .fact "Der Besitzer verlangt die Ablieferung" a.demandsDelivery [payFreightSource],
  a.legitimate]

def Claim.deliveryOwed (a : Claim) : Guard := .all [
  a.bill returnSource,
  .fact "Der Ladeschein mit Ablieferungsbescheinigung wird zurückgegeben" a.returned [returnSource],
  .fact "Die ausstehenden Zahlungen sind geleistet" a.paid [returnSource]]

def Claim.deliveryNotOwed (a : Claim) : Guard := .all [
  a.bill returnSource,
  .any [.deny (.fact "Der Ladeschein mit Ablieferungsbescheinigung wird zurückgegeben" a.returned [returnSource]),
        .deny (.fact "Die ausstehenden Zahlungen sind geleistet" a.paid [returnSource])]]

def Claim.mustNotDeliver (a : Claim) : Guard := .all [
  a.bill refuseHolderSource,
  a.legitimate,
  .fact "Dem Frachtführer war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [refuseHolderSource]]

def Claim.wrongDelivery (a : Claim) : Guard := .all [
  a.bill wrongDeliverySource,
  .any [.deny a.legitimate,
        .all [a.legitimate, .fact "Dem Frachtführer war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [wrongDeliverySource]]],
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [wrongDeliverySource]]

def Claim.rightDelivery (a : Claim) : Guard := .all [
  a.bill wrongDeliverySource,
  a.legitimate,
  .deny (.fact "Dem Frachtführer war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [wrongDeliverySource])]

def Claim.instructionLiable (a : Claim) : Guard := .all [
  a.bill instructionLiabilitySource,
  .fact "Der Frachtführer hat Weisungen befolgt" a.instructionFollowed [instructionLiabilitySource],
  .deny (.fact "Der Ladeschein wurde vorgelegt" a.presented [instructionLiabilitySource]),
  .fact "Dem Berechtigten ist ein Schaden entstanden" a.damageToEntitled [instructionLiabilitySource]]

/-- Haftung nach § 445 Abs. 3 und § 446 Abs. 2: der Schaden, höchstens der Betrag bei Verlust des Gutes. -/
def Claim.compensationCents (a : Claim) : Nat :=
  if a.wrongDelivery.established || a.instructionLiable.established then min a.damageCents a.lossCents else 0

def Claim.wrongCap (a : Claim) : Guard := .all [
  a.wrongDelivery,
  .check "Der Schaden übersteigt den Betrag bei Verlust des Gutes" (a.damageCents > a.lossCents)]

/-! ### § 446: Weisungen -/

def Claim.disposal (a : Claim) : Guard := .all [a.bill disposalSource, a.legitimate]

def Claim.noDisposal (a : Claim) : Guard := .all [
  a.bill disposalSource, .deny a.legitimate,
  .fact "Ein Beteiligter erteilt eine Weisung" a.instructionFollowed [disposalSource]]

def Claim.mayExecute (a : Claim) : Guard := .all [
  a.bill presentSource,
  .fact "Der Ladeschein wird vorgelegt" a.presented [presentSource]]

def Claim.mayNotExecute (a : Claim) : Guard := .all [
  a.bill presentSource,
  .deny (.fact "Der Ladeschein wird vorgelegt" a.presented [presentSource])]

def Claim.mustNotExecute (a : Claim) : Guard := .all [
  a.bill refuseInstructionSource,
  a.legitimate,
  .fact "Dem Frachtführer war bekannt oder grob fahrlässig unbekannt, dass der Besitzer nicht berechtigt ist" a.knewNotEntitled [refuseInstructionSource]]

def Claim.instructionCap (a : Claim) : Guard := .all [
  a.instructionLiable,
  .check "Der Schaden übersteigt den Betrag bei Verlust des Gutes" (a.damageCents > a.lossCents)]

/-! ### § 447: Einwendungen -/

def Claim.objectionAllowed (a : Claim) : Guard := .all [
  a.bill objectionSource,
  .fact "Der Frachtführer erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [objectionSource],
  .check "Die Einwendung betrifft die Gültigkeit, den Inhalt oder ein unmittelbares Recht gegen den Berechtigten"
    (a.objection != .other),
  .deny (.fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Ladeschein nur verwiesen wird" a.basedOnReference [objectionSource])]

def Claim.objectionBarred (a : Claim) : Guard := .all [
  a.bill objectionSource,
  .fact "Der Frachtführer erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [objectionSource],
  .any [.check "Die Einwendung gehört zu keiner der zugelassenen Arten" (a.objection == .other),
        .fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Ladeschein nur verwiesen wird" a.basedOnReference [objectionSource]]]

def Claim.referenceOnly (a : Claim) : Guard := .all [
  a.bill referenceSource,
  .fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Ladeschein nur verwiesen wird" a.basedOnReference [referenceSource]]

def Claim.executingObjection (a : Claim) : Guard := .all [
  a.bill executingObjectionSource,
  .fact "Der Berechtigte nimmt den ausführenden Frachtführer nach § 437 in Anspruch" a.againstExecuting [executingObjectionSource],
  .fact "Der Frachtführer erhebt eine Einwendung gegen den Berechtigten" a.objectionRaised [executingObjectionSource],
  .check "Die Einwendung betrifft die Gültigkeit, den Inhalt oder ein unmittelbares Recht gegen den Berechtigten"
    (a.objection != .other),
  .deny (.fact "Die Einwendung beruht auf einer Vereinbarung, auf die im Ladeschein nur verwiesen wird" a.basedOnReference [executingObjectionSource])]

/-! ### § 448: Traditionswirkung -/

def Claim.tradition (a : Claim) : Guard := .all [
  a.bill traditionSource,
  .fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [traditionSource],
  .fact "Der Frachtführer hat das Gut im Besitz" a.carrierHasGoods [traditionSource]]

def Claim.traditionThird (a : Claim) : Guard := .all [
  a.bill traditionThirdSource,
  .fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [traditionThirdSource],
  .fact "Der Frachtführer hat das Gut im Besitz" a.carrierHasGoods [traditionThirdSource]]

def Claim.noTradition (a : Claim) : Guard := .all [
  a.bill traditionSource,
  .any [.fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [traditionSource],
        .fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [traditionSource]],
  .deny (.fact "Der Frachtführer hat das Gut im Besitz" a.carrierHasGoods [traditionSource])]

/-! ### § 449: Abweichende Vereinbarungen -/

def Claim.negotiationNeeded (a : Claim) : Guard := .all [
  a.under negotiationSource,
  .deny (.fact "Der Frachtvertrag hat Briefe oder briefähnliche Sendungen zum Gegenstand" a.letter [negotiationSource]),
  .fact "Eine Abweichung von den Haftungsvorschriften ist vereinbart" a.deviates [negotiationSource]]

def Claim.deviationEffective (a : Claim) : Guard := .all [
  a.negotiationNeeded,
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [negotiationSource]]

def Claim.deviationVoid (a : Claim) : Guard := .all [
  a.negotiationNeeded,
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [negotiationSource])]

def Claim.letterFree (a : Claim) : Guard := .all [
  a.under negotiationSource,
  .fact "Der Frachtvertrag hat Briefe oder briefähnliche Sendungen zum Gegenstand" a.letter [negotiationSource],
  .fact "Eine Abweichung von den Haftungsvorschriften ist vereinbart" a.deviates [negotiationSource]]

def Claim.clauseBarred (a : Claim) : Guard := .all [
  a.bill billClauseSource,
  .fact "Eine Klausel im Ladeschein weicht zu Lasten des Berechtigten ab" a.clauseInBill [billClauseSource],
  .any [.fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [billClauseSource],
        .fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [billClauseSource]]]

def Claim.clauseAvailable (a : Claim) : Guard := .all [
  a.bill billClauseSource,
  .fact "Eine Klausel im Ladeschein weicht zu Lasten des Berechtigten ab" a.clauseInBill [billClauseSource],
  .deny (.fact "Der Ladeschein wurde an den benannten Empfänger begeben" a.issuedToConsignee [billClauseSource]),
  .deny (.fact "Der Ladeschein wurde an einen Dritten übertragen" a.transferredToThird [billClauseSource])]

def Claim.standardCapBase (a : Claim) (source : String) : Guard := .all [
  a.under source,
  .fact "Die Bedingungen sind vorformuliert" a.standardTerms [source],
  .fact "Sie begrenzen die Entschädigung des Frachtführers auf einen anderen Betrag als in § 431 Abs. 1 und 2" a.limitsCarrier [source]]

def Claim.capRange (a : Claim) : Guard := .all [
  a.standardCapBase capRangeSource,
  .check "Der Betrag liegt zwischen 2 und 40 Rechnungseinheiten" (200 ≤ a.unitsHundredths && a.unitsHundredths ≤ 4000),
  .fact "Der Verwender hat in geeigneter Weise auf den abweichenden Betrag hingewiesen" a.noticeOfDeviation [capRangeSource]]

def Claim.capWorse (a : Claim) : Guard := .all [
  a.standardCapBase capWorseSource,
  .check "Der Betrag ist für den Verwender ungünstiger als der gesetzliche" (a.unitsHundredths > statutoryUnitsHundredths)]

def Claim.standardCap (a : Claim) : Guard := .all [
  a.standardCapBase standardCapSource,
  .any [a.capRange, a.capWorse]]

def Claim.standardCapInvalid (a : Claim) : Guard := .all [
  a.standardCapBase standardCapSource,
  .deny a.capRange, .deny a.capWorse]

def Claim.consumerBar (a : Claim) : Guard := .all [
  a.under consumerBarSource,
  .fact "Der Absender ist Verbraucher" a.consumer [consumerBarSource],
  .deny (.fact "Der Frachtvertrag hat Briefe oder briefähnliche Sendungen zum Gegenstand" a.letter [consumerBarSource]),
  .fact "Die Abweichung geht zum Nachteil des Absenders" a.toDetriment [consumerBarSource]]

/-- Wirksamer Höchstbetrag je Kilogramm in Hundertstel Rechnungseinheiten. -/
def Claim.effectiveUnits (a : Claim) : Nat :=
  if a.standardCap.established && !a.consumerBar.established then a.unitsHundredths else statutoryUnitsHundredths

def Claim.senderLimit (a : Claim) : Guard := .all [
  a.under senderLimitSource,
  .fact "Die Bedingungen sind vorformuliert" a.standardTerms [senderLimitSource],
  .fact "Sie beschränken die Entschädigung des Absenders nach § 414 der Höhe nach" a.limitsSender [senderLimitSource]]

def Claim.consumerFree (a : Claim) : Guard := .all [
  a.under consumerBarSource,
  .fact "Der Absender ist Verbraucher" a.consumer [consumerBarSource],
  .deny (.fact "Die Abweichung geht zum Nachteil des Absenders" a.toDetriment [consumerBarSource])]

def Claim.foreignStill (a : Claim) : Guard := .all [
  a.under foreignLawSource,
  .fact "Der Frachtvertrag unterliegt ausländischem Recht" a.foreignLaw [foreignLawSource],
  .fact "Der Ort der Übernahme liegt im Inland" a.pickupDomestic [foreignLawSource],
  .fact "Der Ort der Ablieferung liegt im Inland" a.deliveryDomestic [foreignLawSource]]

def Claim.foreignNot (a : Claim) : Guard := .all [
  a.under foreignLawSource,
  .fact "Der Frachtvertrag unterliegt ausländischem Recht" a.foreignLaw [foreignLawSource],
  .any [.deny (.fact "Der Ort der Übernahme liegt im Inland" a.pickupDomestic [foreignLawSource]),
        .deny (.fact "Der Ort der Ablieferung liegt im Inland" a.deliveryDomestic [foreignLawSource])]]

/-! ### § 450: Seefrachtrecht -/

def Claim.mixedRoute (a : Claim) (source : String) : Guard := .all [
  a.scope source,
  .fact "Der Frachtvertrag hat die Beförderung auf Binnen- und auf Seegewässern zum Gegenstand" a.bothWaters [source],
  .deny (.fact "Das Gut wird umgeladen" a.transhipment [source])]

def Claim.byBill (a : Claim) : Guard := .all [
  a.mixedRoute billOfLadingSource,
  .fact "Ein Konnossement ist ausgestellt" a.billOfLading [billOfLadingSource]]

def Claim.bySeaStretch (a : Claim) : Guard := .all [
  a.mixedRoute seaLongerSource,
  .check "Die Seestrecke ist die größere" (a.seaKm > a.inlandKm)]

def Claim.seaLaw (a : Claim) : Guard := .all [
  a.mixedRoute seaScopeSource,
  .any [.fact "Ein Konnossement ist ausgestellt" a.billOfLading [seaScopeSource],
        .check "Die Seestrecke ist die größere" (a.seaKm > a.inlandKm)]]

def Claim.landLaw (a : Claim) : Guard := .all [
  a.mixedRoute seaScopeSource,
  .deny (.fact "Ein Konnossement ist ausgestellt" a.billOfLading [seaScopeSource]),
  .check "Die Seestrecke ist nicht die größere" (a.seaKm ≤ a.inlandKm)]

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "one-year" [oneYearSource] "Der Anspruch verjährt in einem Jahr" a.oneYear,
   b "three-years" [qualifiedSource] "Der Anspruch verjährt bei Vorsatz oder gleichstehendem Verschulden in drei Jahren" (a.qualified qualifiedSource),
   b "start-delivery" [deliverySource] "Die Verjährung beginnt mit Ablauf des Tages der Ablieferung" a.fromDelivery,
   b "start-due" [dueSource] "Die Verjährung beginnt mit Ablauf des Tages, an dem das Gut hätte abgeliefert werden müssen" a.fromDueDate,
   b "start-recourse" [recourseSource] "Die Verjährung des Rückgriffsanspruchs beginnt mit Rechtskraft oder Befriedigung" a.recourseStart,
   b "start-recourse-uninformed" [recourseSource] "Ohne Unterrichtung binnen drei Monaten gilt der gewöhnliche Fristbeginn" a.recourseUninformed,
   b "expired" [oneYearSource, qualifiedSource] "Der Anspruch ist verjährt" a.expired,
   b "running" [oneYearSource, qualifiedSource] "Die Verjährungsfrist läuft noch" a.running,
   b "suspended" [holdSource] "Die Verjährung ist durch die Anspruchserhebung gehemmt" a.suspended,
   b "suspension-ended" [holdSource] "Die Ablehnung hat die Hemmung beendet" a.suspensionEnded,
   b "suspension-open" [holdSource] "Die Hemmung dauert bis zur Ablehnung an" a.suspensionOpen,
   b "text-form-met" [holdFormSource] "Die Erklärung wahrt die Textform" a.textFormMet,
   b "text-form-missed" [holdFormSource] "Die Erklärung ohne Textform hemmt nicht" a.textFormMissed,
   b "no-renewal" [noRenewalSource] "Eine weitere Erklärung hemmt nicht erneut" a.noRenewal,
   b "agreement-effective" [agreementSource] "Die ausgehandelte Vereinbarung über die Verjährung ist wirksam" a.agreementEffective,
   b "agreement-void" [agreementSource] "Die nicht ausgehandelte Vereinbarung über die Verjährung ist unwirksam" a.agreementVoid,
   b "pledge-contract" [pledgeSource] "Der Frachtführer hat ein Pfandrecht für alle Forderungen aus dem Frachtvertrag" (a.pledgeContract pledgeSource),
   b "pledge-other" [pledgeOtherSource] "Das Pfandrecht sichert auch unbestrittene Forderungen aus anderen Verträgen mit dem Absender" a.pledgeOther,
   b "pledge-papers" [pledgePapersSource] "Das Pfandrecht erstreckt sich auf die Begleitpapiere" a.pledgePapers,
   b "pledge-lasts" [possessionSource] "Das Pfandrecht besteht, solange der Frachtführer das Gut besitzt oder darüber verfügen kann" a.lasts,
   b "pledge-ceased" [possessionSource] "Das Pfandrecht besteht nicht mehr" a.ceased,
   b "pledge-survives-delivery" [afterDeliverySource] "Das Pfandrecht besteht nach der Ablieferung fort" a.survivesDelivery,
   b "pledge-lost-by-delivery" [afterDeliverySource] "Das Pfandrecht ist mit der Ablieferung erloschen" a.lostByDelivery,
   b "notice-consignee" [noticeConsigneeSource] "Androhung und Benachrichtigung sind an den Empfänger zu richten" a.noticeToConsignee,
   b "notice-sender" [noticeSenderSource] "Androhung und Benachrichtigung sind an den Absender zu richten" a.noticeToSender,
   b "last-carrier" [lastCarrierSource] "Der letzte Frachtführer übt die Rechte der vorhergehenden aus" a.lastExercises,
   b "predecessor-pledge" [predecessorPledgeSource] "Das Pfandrecht der vorhergehenden Frachtführer besteht so lange wie das des letzten" a.predecessorPledge,
   b "subrogation" [subrogationSource] "Forderung und Pfandrecht gehen auf den befriedigenden Frachtführer über" a.subrogation,
   b "forwarder-equals" [forwarderSource] "Die Absätze 1 und 2 gelten auch für den mitwirkenden Spediteur" a.forwarderEquals,
   b "first-ranks-first" [ageSource] "Das erste Pfandrecht geht als das spätere vor" (a.laterRanksFirst a.first a.second),
   b "second-ranks-first" [ageSource] "Das zweite Pfandrecht geht als das spätere vor" (a.laterRanksFirst a.second a.first),
   b "same-age" [ageSource] "Die Pfandrechte sind gleichzeitig entstanden; das Gesetz ordnet keinen Vorrang an" a.sameAge,
   b "first-outranks-others" [behindSource] "Das erste Pfandrecht hat Vorrang vor dem anderen" (a.outranksOthers a.first a.second),
   b "second-outranks-others" [behindSource] "Das zweite Pfandrecht hat Vorrang vor dem anderen" (a.outranksOthers a.second a.first),
   b "bill" [ladescheinSource] "Der Frachtführer hat einen Ladeschein ausgestellt" a.issuedBill,
   b "bill-complete" [ladescheinSource] "Der Ladeschein enthält die Angaben des § 408 Abs. 1" a.completeBill,
   b "bill-incomplete" [ladescheinSource] "Dem Ladeschein fehlen Angaben nach § 408 Abs. 1" a.incompleteBill,
   b "bill-signed" [signedSource] "Der Ladeschein ist unterzeichnet" a.signed,
   b "bill-unsigned" [signedSource] "Der Ladeschein ist nicht unterzeichnet" a.unsigned,
   b "order-named" [orderNamedSource] "Der Orderladeschein nennt den Empfänger" a.orderNamed,
   b "order-sender" [orderSenderSource] "Der Ladeschein gilt als an Order des Absenders gestellt" a.orderSender,
   b "electronic" [electronicSource] "Die elektronische Aufzeichnung ist dem Ladeschein gleichgestellt" a.electronic,
   b "not-electronic" [electronicSource] "Die Aufzeichnung ist dem Ladeschein nicht gleichgestellt" a.notElectronic,
   b "presumption" [presumptionSource] "Es wird vermutet, dass das Gut wie beschrieben übernommen wurde" a.presumption,
   b "no-rebuttal-consignee" [consigneeBarSource] "Gegenüber dem benannten Empfänger ist die Vermutung nicht widerlegbar" a.consigneeBar,
   b "no-rebuttal-third" [thirdBarSource] "Gegenüber dem Dritten ist die Vermutung nicht widerlegbar" a.thirdBar,
   b "rebuttal-open" [consigneeBarSource, thirdBarSource] "Die Vermutung kann widerlegt werden" a.rebuttalOpen,
   b "foreign-bill" [executingSource] "Gegenüber dem ausführenden Frachtführer gelten die Sätze 1 und 2 nicht" a.foreignBillGuard,
   b "assertion-allowed" [onlyEntitledSource] "Der Berechtigte darf die Ansprüche aus dem Ladeschein geltend machen" a.assertionAllowed,
   b "assertion-barred" [onlyEntitledSource] "Ein Nichtberechtigter darf die Ansprüche nicht geltend machen" a.assertionBarred,
   b "presumed-entitled" [presumedEntitledSource] "Der legitimierte Besitzer gilt als Berechtigter" a.presumedEntitled,
   b "holder-bearer" [bearerSource] "Legitimierter Besitzer: Inhaberladeschein" a.legitNr1,
   b "holder-order" [orderHolderSource] "Legitimierter Besitzer: Orderladeschein mit Empfängerbenennung oder Indossamentenreihe" a.legitNr2,
   b "holder-named" [namedHolderSource] "Legitimierter Besitzer: Namensladeschein" a.legitNr3,
   b "may-demand" [demandSource] "Der legitimierte Besitzer darf die Ablieferung verlangen" a.mayDemand,
   b "must-pay" [payFreightSource] "Der verlangende Besitzer muss Fracht und sonstige Vergütung zahlen" a.mustPay,
   b "delivery-owed" [returnSource] "Der Frachtführer muss gegen Rückgabe des Ladescheins und Zahlung abliefern" a.deliveryOwed,
   b "delivery-not-owed" [returnSource] "Der Frachtführer muss ohne Rückgabe oder Zahlung nicht abliefern" a.deliveryNotOwed,
   b "must-not-deliver" [refuseHolderSource] "Der Frachtführer darf dem Besitzer nicht abliefern" a.mustNotDeliver,
   b "wrong-delivery" [wrongDeliverySource] "Der Frachtführer haftet für die Ablieferung an den Falschen" a.wrongDelivery,
   b "right-delivery" [wrongDeliverySource] "Die Ablieferung an den gutgläubigen Besitzer löst keine Haftung aus" a.rightDelivery,
   b "wrong-delivery-capped" [wrongCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.wrongCap,
   b "disposal" [disposalSource] "Das Verfügungsrecht steht dem legitimierten Besitzer zu" a.disposal,
   b "no-disposal" [disposalSource] "Ein Nichtbesitzer hat kein Verfügungsrecht" a.noDisposal,
   b "may-execute" [presentSource] "Der Frachtführer darf die Weisung gegen Vorlage ausführen" a.mayExecute,
   b "may-not-execute" [presentSource] "Der Frachtführer darf die Weisung ohne Vorlage nicht ausführen" a.mayNotExecute,
   b "must-not-execute" [refuseInstructionSource] "Der Frachtführer darf die Weisung nicht ausführen" a.mustNotExecute,
   b "instruction-liable" [instructionLiabilitySource] "Der Frachtführer haftet für die Befolgung ohne Vorlage" a.instructionLiable,
   b "instruction-capped" [instructionCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.instructionCap,
   b "objection-allowed" [objectionSource, executingObjectionSource] "Die Einwendung ist zulässig" a.objectionAllowed,
   b "objection-barred" [objectionSource] "Die Einwendung ist ausgeschlossen" a.objectionBarred,
   b "reference-only" [referenceSource] "Die bloß in Bezug genommene Vereinbarung ist nicht Inhalt des Ladescheins" a.referenceOnly,
   b "executing-objection" [executingObjectionSource] "Auch der ausführende Frachtführer kann die Einwendungen geltend machen" a.executingObjection,
   b "tradition" [traditionSource] "Die Begebung des Ladescheins wirkt wie die Übergabe des Gutes" a.tradition,
   b "tradition-third" [traditionThirdSource] "Die Übertragung des Ladescheins wirkt wie die Übergabe des Gutes" a.traditionThird,
   b "no-tradition" [traditionSource, traditionThirdSource] "Ohne Besitz des Frachtführers fehlt die Traditionswirkung" a.noTradition,
   b "negotiation-needed" [negotiationSource] "Abweichungen von den Haftungsvorschriften bedürfen einer ausgehandelten Vereinbarung" a.negotiationNeeded,
   b "deviation-effective" [negotiationSource] "Die ausgehandelte Abweichung ist wirksam" a.deviationEffective,
   b "deviation-void" [negotiationSource] "Die nicht ausgehandelte Abweichung ist unwirksam" a.deviationVoid,
   b "letter-free" [negotiationSource] "Für Briefe gilt die Beschränkung nicht" a.letterFree,
   b "clause-barred" [billClauseSource] "Auf die Klausel im Ladeschein kann sich der Frachtführer nicht berufen" a.clauseBarred,
   b "clause-available" [billClauseSource] "Die Klausel im Ladeschein bleibt gegenüber dem ursprünglichen Absender anwendbar" a.clauseAvailable,
   b "standard-cap" [standardCapSource] "Vorformulierte Bedingungen dürfen den Höchstbetrag abweichend festlegen" a.standardCap,
   b "standard-cap-invalid" [standardCapSource] "Die vorformulierte Betragsbegrenzung ist unwirksam" a.standardCapInvalid,
   b "cap-range" [capRangeSource] "Der Betrag liegt zwischen 2 und 40 Rechnungseinheiten und der Verwender hat hingewiesen" a.capRange,
   b "cap-worse" [capWorseSource] "Der Betrag ist für den Verwender ungünstiger als der gesetzliche" a.capWorse,
   b "sender-limit" [senderLimitSource] "Die Entschädigung des Absenders kann der Höhe nach beschränkt werden" a.senderLimit,
   b "consumer-bar" [consumerBarSource] "Zum Nachteil des Verbrauchers kann nicht abgewichen werden" a.consumerBar,
   b "consumer-free" [consumerBarSource] "Die Abweichung zugunsten des Verbrauchers bleibt zulässig" a.consumerFree,
   b "foreign-law" [foreignLawSource] "Die Absätze 1 bis 3 gelten trotz ausländischen Rechts" a.foreignStill,
   b "foreign-law-not" [foreignLawSource] "Die Absätze 1 bis 3 gelten wegen des Auslandsbezugs nicht" a.foreignNot,
   b "sea-scope" [seaScopeSource] "Der Vertrag betrifft die Beförderung auf Binnen- und Seegewässern ohne Umladung" (a.mixedRoute seaScopeSource),
   b "sea-bill" [billOfLadingSource] "Seefrachtrecht gilt, weil ein Konnossement ausgestellt ist" a.byBill,
   b "sea-longer" [seaLongerSource] "Seefrachtrecht gilt, weil die Seestrecke die größere ist" a.bySeaStretch,
   b "sea-law" [seaScopeSource, billOfLadingSource, seaLongerSource] "Auf den Vertrag ist Seefrachtrecht anzuwenden" a.seaLaw,
   b "land-law" [seaScopeSource] "Es bleibt beim Landfrachtrecht" a.landLaw]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩
private def stichtag (d : PlainDate) : Moment := ⟨d, 0⟩

def blank (name : String) : Claim :=
  { subject := name, atTime := evaluation, pinnedVersionApplies := .yes, carriage := .yes }

/-! Verjährung (§ 439) -/
def delivered : Claim :=
  { (blank "Stückgut Hamburg–München") with
    intent := .no, equivalentFault := .no,
    delivered := some date("2026-03-10"), atTime := stichtag date("2027-03-10") }
def deliveredExpired : Claim := { delivered with atTime := stichtag date("2027-03-11") }
def intentCase : Claim := { delivered with intent := .yes, atTime := stichtag date("2027-06-01") }
def gravelyNegligent : Claim :=
  { intentCase with intent := .no, equivalentFault := .yes, atTime := stichtag date("2029-03-11") }
def lostGoods : Claim :=
  { delivered with delivered := none, dueDelivery := some date("2026-03-01"), atTime := stichtag date("2027-03-01") }
def leapDelivery : Claim :=
  { delivered with delivered := some date("2028-02-29"), atTime := stichtag date("2029-02-28") }
def recourseCase : Claim :=
  { delivered with
    recourse := true, informedInTime := .yes, judgmentFinal := some date("2026-06-01"),
    atTime := stichtag date("2027-06-01") }
def recourseNoNotice : Claim := { recourseCase with informedInTime := .no, atTime := stichtag date("2027-03-11") }
def recourseSatisfied : Claim :=
  { recourseCase with judgmentFinal := none, satisfied := some date("2026-07-15"), atTime := stichtag date("2027-07-15") }
def suspendedCase : Claim :=
  { delivered with
    declaration := some date("2026-12-01"), declarationText := .yes,
    rejection := some date("2027-01-15"), rejectionText := .yes, repeatDeclaration := .yes,
    atTime := stichtag date("2027-03-20") }
def holdOpen : Claim := { suspendedCase with rejection := none, atTime := stichtag date("2028-01-01") }
def holdFormless : Claim := { suspendedCase with declarationText := .no }
def lateDeclaration : Claim := { suspendedCase with declaration := some date("2027-03-11") }
def agreementCase : Claim :=
  { delivered with
    limitationAgreement := .yes, agreementNegotiated := .yes, agreedYears := 2,
    atTime := stichtag date("2027-06-01") }
def agreementVoidCase : Claim := { agreementCase with agreementNegotiated := .no }

/-! Pfandrecht (§§ 440 bis 442) -/
def pledgeCase : Claim :=
  { (blank "Pfandrecht Stückgut") with
    handedOver := .yes, senderGoods := .yes, thirdConsent := .no,
    contractClaim := .yes, otherClaim := .yes, undisputed := .yes, papers := .yes, inPossession := .yes }
def pledgeThird : Claim :=
  { pledgeCase with senderGoods := .no, thirdConsent := .yes, otherClaim := .no, undisputed := .no }
def pledgeDisputed : Claim := { pledgeCase with contractClaim := .no, undisputed := .no }
def pledgeReleased : Claim := { pledgeCase with inPossession := .no, documentControl := .no }
def pledgeDocument : Claim := { pledgeReleased with documentControl := .yes }
def pledgeAfterDelivery : Claim :=
  { pledgeReleased with
    deliveryDay := some date("2026-12-01"), suitDay := some date("2026-12-04"),
    goodsWithConsignee := .yes }
def pledgeLateSuit : Claim := { pledgeAfterDelivery with suitDay := some date("2026-12-05") }
def pledgeGoodsGone : Claim := { pledgeAfterDelivery with goodsWithConsignee := .no }
def noticeConsignee : Claim := { pledgeCase with consigneeKnown := .yes, consigneeRefuses := .no }
def noticeSender : Claim := { pledgeCase with consigneeKnown := .no, consigneeRefuses := .no }
def noticeRefused : Claim := { pledgeCase with consigneeKnown := .yes, consigneeRefuses := .yes }
def successiveCase : Claim :=
  { (blank "Beförderung durch mehrere Frachtführer") with
    successive := .yes, lastCollects := .yes,
    lastPledgeLasts := .yes, satisfiedBySuccessor := .yes, forwarderTookPart := .yes }
def singleCarrier : Claim := { successiveCase with successive := .no }

def earlyP : Pledge := ⟨"Frachtführer A", .carrier, date("2026-03-01"), .yes, .no⟩
def lateP : Pledge := ⟨"Frachtführer B", .carrier, date("2026-05-01"), .yes, .no⟩
def commissionP : Pledge := ⟨"Kommissionär", .commission, date("2026-01-15"), .no, .no⟩
def advanceP : Pledge := ⟨"Spediteur", .forwarder, date("2026-06-01"), .yes, .yes⟩
def rankAge : Claim := { (blank "Mehrere Pfandrechte") with first := lateP, second := earlyP, sameGoods := .yes }
def rankReverse : Claim := { rankAge with first := earlyP, second := lateP }
def rankSame : Claim := { rankAge with second := { earlyP with arisen := date("2026-05-01") } }
def rankCommission : Claim := { rankAge with first := earlyP, second := commissionP }
def rankAdvance : Claim := { rankAge with first := earlyP, second := advanceP }
def rankOtherGoods : Claim := { rankAge with sameGoods := .no }

/-! Ladeschein (§§ 443 bis 448) -/
def billCase : Claim :=
  { (blank "Ladeschein") with
    billIssued := .yes, billComplete := .yes, handSigned := .yes, orderForm := .yes,
    consigneeNamed := .yes }
def billDefective : Claim :=
  { billCase with billComplete := .no, handSigned := .no, imprintSigned := .no, consigneeNamed := .no }
def billStamped : Claim := { billDefective with imprintSigned := .yes }
def electronicCase : Claim :=
  { (blank "Elektronischer Ladeschein") with
    electronicRecord := .yes, sameFunctions := .yes, authentic := .yes,
    integral := .yes }
def electronicTampered : Claim := { electronicCase with integral := .no }

def holderBearer : Claim :=
  { (blank "Inhaberladeschein") with
    billIssued := .yes, bearerForm := .yes, orderForm := .no, namedForm := .no,
    holdsBill := .yes, rebutted := .no, assertedByEntitled := .yes }
def holderOrder : Claim := { holderBearer with bearerForm := .no, orderForm := .yes, namesHolder := .yes }
def holderEndorsed : Claim := { holderOrder with namesHolder := .no, endorsementChain := .yes }
def holderNamed : Claim := { holderBearer with bearerForm := .no, namedForm := .yes }
def holderNone : Claim := { holderBearer with bearerForm := .no, holdsBill := .no, assertedByEntitled := .no }
def presumptionRebutted : Claim := { holderBearer with rebutted := .yes }
def consigneeBarCase : Claim :=
  { holderBearer with issuedToConsignee := .yes, knewIncorrect := .no, againstExecuting := .no }
def thirdBarCase : Claim := { consigneeBarCase with issuedToConsignee := .no, transferredToThird := .yes }
def consigneeKnew : Claim := { consigneeBarCase with knewIncorrect := .yes }
def foreignBillCase : Claim := { consigneeBarCase with againstExecuting := .yes, issuedByExecuting := .no }

def deliveryCase : Claim :=
  { holderBearer with
    arrived := .yes, demandsDelivery := .yes, returned := .yes, paid := .yes,
    knewNotEntitled := .no, deliveredToHolder := .yes, damageToEntitled := .no, damageCents := 0, lossCents := 3000000 }
def deliveryUnpaid : Claim := { deliveryCase with paid := .no }
def deliveryKnew : Claim :=
  { deliveryCase with knewNotEntitled := .yes, damageToEntitled := .yes, damageCents := 5000000 }
def deliveryLowDamage : Claim := { deliveryKnew with damageCents := 1000000 }
def deliveryWrongPerson : Claim :=
  { holderNone with
    arrived := .yes, deliveredToHolder := .no, damageToEntitled := .yes, damageCents := 2000000,
    lossCents := 3000000 }

def instructionCase : Claim :=
  { holderBearer with presented := .yes, instructionFollowed := .yes, knewNotEntitled := .no, lossCents := 3000000 }
def instructionUnpresented : Claim :=
  { instructionCase with presented := .no, damageToEntitled := .yes, damageCents := 4000000 }
def instructionKnew : Claim := { instructionCase with knewNotEntitled := .yes }
def instructionNoHolder : Claim := { holderNone with instructionFollowed := .yes }

def objectionCase : Claim :=
  { holderBearer with objectionRaised := .yes, objection := .content, basedOnReference := .no }
def objectionReference : Claim := { objectionCase with basedOnReference := .yes }
def objectionOther : Claim := { objectionCase with objection := .other }
def objectionExecuting : Claim := { objectionCase with objection := .validity, againstExecuting := .yes }

def traditionCase : Claim := { holderBearer with issuedToConsignee := .yes, carrierHasGoods := .yes }
def traditionThirdCase : Claim := { holderBearer with transferredToThird := .yes, carrierHasGoods := .yes }
def traditionNone : Claim := { traditionCase with carrierHasGoods := .no }

/-! Abweichende Vereinbarungen (§ 449) und Seefrachtrecht (§ 450) -/
def deviationCase : Claim := { (blank "Haftungsabrede") with letter := .no, deviates := .yes, negotiated := .yes }
def deviationUnnegotiated : Claim := { deviationCase with negotiated := .no }
def deviationLetter : Claim := { deviationCase with letter := .yes }
def clauseCase : Claim :=
  { (blank "Klausel im Ladeschein") with billIssued := .yes, clauseInBill := .yes, issuedToConsignee := .yes }
def clauseSender : Claim := { clauseCase with issuedToConsignee := .no, transferredToThird := .no }
def capCase : Claim :=
  { (blank "Allgemeine Geschäftsbedingungen") with
    standardTerms := .yes, limitsCarrier := .yes,
    unitsHundredths := 600, noticeOfDeviation := .yes }
def capWorseCase : Claim := { capCase with unitsHundredths := 5000, noticeOfDeviation := .no }
def capInvalid : Claim := { capCase with noticeOfDeviation := .no }
def capTooLow : Claim := { capCase with unitsHundredths := 100 }
def senderLimitCase : Claim := { (blank "Absenderhaftung") with standardTerms := .yes, limitsSender := .yes }
def consumerCase : Claim :=
  { capCase with consumer := .yes, letter := .no, toDetriment := .yes, deviates := .yes }
def consumerFavourable : Claim := { consumerCase with toDetriment := .no }
def foreignDomestic : Claim :=
  { (blank "Ausländisches Recht") with foreignLaw := .yes, pickupDomestic := .yes, deliveryDomestic := .yes }
def foreignAbroad : Claim := { foreignDomestic with deliveryDomestic := .no }

def seaBill : Claim :=
  { (blank "Binnen- und Seestrecke") with
    bothWaters := .yes, transhipment := .no, billOfLading := .yes,
    seaKm := 100, inlandKm := 300 }
def seaLonger : Claim := { seaBill with billOfLading := .no, seaKm := 400, inlandKm := 120 }
def landCase : Claim := { seaBill with billOfLading := .no }
def seaTranship : Claim := { seaBill with transhipment := .yes }

theorem periods_run_one_year_or_three_years_from_the_end_of_the_day_of_delivery_or_due_date :
    delivered.years = 1 ∧ delivered.start = some date("2026-03-11") ∧ delivered.baseEnd = some date("2027-03-10") ∧
    delivered.oneYear.established ∧ (delivered.qualified qualifiedSource).established = false ∧
    delivered.fromDelivery.established ∧ delivered.fromDueDate.established = false ∧
    delivered.running.established ∧ delivered.expired.established = false ∧ deliveredExpired.expired.established ∧
    intentCase.years = 3 ∧ intentCase.baseEnd = some date("2029-03-10") ∧ intentCase.oneYear.established = false ∧
    (intentCase.qualified qualifiedSource).established ∧ intentCase.expired.established = false ∧
    gravelyNegligent.years = 3 ∧ gravelyNegligent.expired.established ∧
    lostGoods.fromDueDate.established ∧ lostGoods.fromDelivery.established = false ∧
    lostGoods.baseEnd = some date("2027-03-01") ∧ lostGoods.expired.established = false ∧
    leapDelivery.baseEnd = some date("2029-02-28") ∧ leapDelivery.expired.established = false := by
  decide +kernel

theorem recourse_claims_start_with_judgment_or_satisfaction_unless_the_debtor_was_not_informed :
    recourseCase.recourseStart.established ∧ recourseCase.event = some date("2026-06-01") ∧
    recourseCase.baseEnd = some date("2027-06-01") ∧ recourseCase.expired.established = false ∧
    recourseNoNotice.recourseUninformed.established ∧ recourseNoNotice.recourseStart.established = false ∧
    recourseNoNotice.event = some date("2026-03-10") ∧ recourseNoNotice.expired.established ∧
    recourseSatisfied.event = some date("2026-07-15") ∧ recourseSatisfied.baseEnd = some date("2027-07-15") ∧
    recourseSatisfied.expired.established = false ∧
    ({ recourseCase with informedInTime := .unknown } : Claim).event = none ∧
    !({ recourseCase with informedInTime := .unknown } : Claim).expired.established := by
  decide +kernel

theorem declarations_suspend_until_a_text_form_rejection_and_only_once_and_agreements_need_negotiation :
    suspendedCase.hold = Hold.days 45 ∧ suspendedCase.lastDay? = some date("2027-04-24") ∧
    suspendedCase.suspended.established ∧ suspendedCase.suspensionEnded.established ∧
    suspendedCase.running.established ∧ suspendedCase.expired.established = false ∧
    suspendedCase.textFormMet.established ∧ suspendedCase.noRenewal.established ∧
    holdOpen.hold = Hold.open_ ∧ holdOpen.lastDay? = none ∧ holdOpen.suspensionOpen.established ∧
    !holdOpen.expired.established ∧ !holdOpen.running.established ∧
    holdFormless.hold = Hold.none ∧ holdFormless.textFormMissed.established ∧ holdFormless.expired.established ∧
    lateDeclaration.hold = Hold.none ∧ lateDeclaration.expired.established ∧
    ({ suspendedCase with rejectionText := .no } : Claim).hold = Hold.open_ ∧
    agreementCase.agreementEffective.established ∧ agreementCase.years = 2 ∧
    agreementCase.baseEnd = some date("2028-03-10") ∧ agreementCase.expired.established = false ∧
    agreementVoidCase.agreementVoid.established ∧ agreementVoidCase.years = 1 ∧
    agreementVoidCase.expired.established := by
  decide +kernel

theorem the_pledge_covers_contract_and_undisputed_claims_lasts_with_possession_and_survives_delivery_for_three_days :
    (pledgeCase.pledgeContract pledgeSource).established ∧ pledgeCase.pledgeOther.established ∧
    pledgeCase.pledgePapers.established ∧ pledgeCase.lasts.established ∧ pledgeCase.ceased.established = false ∧
    (pledgeThird.pledgeContract pledgeSource).established ∧ pledgeThird.pledgeOther.established = false ∧
    (pledgeDisputed.pledgeContract pledgeSource).established = false ∧ pledgeDisputed.pledgeOther.established = false ∧
    (pledgeDisputed.pledgeAny pledgeSource).established = false ∧
    pledgeReleased.ceased.established ∧ pledgeReleased.lasts.established = false ∧
    pledgeDocument.lasts.established ∧ pledgeAfterDelivery.survivesDelivery.established ∧
    pledgeAfterDelivery.suitInTime ∧ pledgeLateSuit.suitInTime = false ∧ pledgeLateSuit.lostByDelivery.established ∧
    pledgeGoodsGone.lostByDelivery.established ∧ pledgeGoodsGone.survivesDelivery.established = false ∧
    noticeConsignee.noticeToConsignee.established ∧ noticeConsignee.noticeToSender.established = false ∧
    noticeSender.noticeToSender.established ∧ noticeRefused.noticeToSender.established ∧
    noticeRefused.noticeToConsignee.established = false ∧
    successiveCase.lastExercises.established ∧ successiveCase.predecessorPledge.established ∧
    successiveCase.subrogation.established ∧ successiveCase.forwarderEquals.established ∧
    singleCarrier.lastExercises.established = false ∧ singleCarrier.subrogation.established = false := by
  decide +kernel

theorem later_carriage_pledges_rank_first_and_before_commission_warehouse_and_advance_pledges :
    (rankAge.laterRanksFirst rankAge.first rankAge.second).established ∧
    (rankAge.laterRanksFirst rankAge.second rankAge.first).established = false ∧
    (rankReverse.laterRanksFirst rankReverse.second rankReverse.first).established ∧
    rankSame.sameAge.established ∧ (rankSame.laterRanksFirst rankSame.first rankSame.second).established = false ∧
    (rankCommission.outranksOthers rankCommission.first rankCommission.second).established ∧
    (rankCommission.outranksOthers rankCommission.second rankCommission.first).established = false ∧
    (rankAdvance.outranksOthers rankAdvance.first rankAdvance.second).established ∧
    (rankAdvance.laterRanksFirst rankAdvance.second rankAdvance.first).established = false ∧
    (rankOtherGoods.laterRanksFirst rankOtherGoods.first rankOtherGoods.second).established = false := by
  decide +kernel

theorem the_bill_needs_signature_names_the_order_and_legitimates_the_holder :
    billCase.issuedBill.established ∧ billCase.completeBill.established ∧ billCase.incompleteBill.established = false ∧
    billCase.signed.established ∧ billCase.orderNamed.established ∧ billCase.orderSender.established = false ∧
    billDefective.incompleteBill.established ∧ billDefective.unsigned.established ∧
    billDefective.orderSender.established ∧ billStamped.signed.established ∧
    electronicCase.electronic.established ∧ electronicTampered.electronic.established = false ∧
    electronicTampered.notElectronic.established ∧
    holderBearer.legitNr1.established ∧ holderBearer.presumedEntitled.established ∧ holderBearer.presumption.established ∧
    holderOrder.legitNr2.established ∧ holderEndorsed.legitNr2.established ∧ holderNamed.legitNr3.established ∧
    holderNone.legitimate.established = false ∧ holderNone.assertionBarred.established ∧
    holderBearer.assertionAllowed.established ∧ presumptionRebutted.presumption.established = false ∧
    consigneeBarCase.consigneeBar.established ∧ thirdBarCase.thirdBar.established ∧
    consigneeKnew.consigneeBar.established = false ∧ consigneeKnew.rebuttalOpen.established ∧
    foreignBillCase.consigneeBar.established = false ∧ foreignBillCase.foreignBillGuard.established ∧
    foreignBillCase.rebuttalOpen.established := by
  decide +kernel

theorem delivery_instructions_and_objections_follow_the_bill_and_liability_is_capped_at_the_loss_amount :
    deliveryCase.mayDemand.established ∧ deliveryCase.mustPay.established ∧ deliveryCase.deliveryOwed.established ∧
    deliveryCase.rightDelivery.established ∧ deliveryCase.wrongDelivery.established = false ∧
    deliveryCase.compensationCents = 0 ∧ deliveryUnpaid.deliveryNotOwed.established ∧
    deliveryKnew.mustNotDeliver.established ∧ deliveryKnew.wrongDelivery.established ∧ deliveryKnew.wrongCap.established ∧
    deliveryKnew.compensationCents = 3000000 ∧ deliveryLowDamage.wrongCap.established = false ∧
    deliveryLowDamage.compensationCents = 1000000 ∧ deliveryWrongPerson.wrongDelivery.established ∧
    deliveryWrongPerson.compensationCents = 2000000 ∧
    instructionCase.disposal.established ∧ instructionCase.mayExecute.established ∧
    instructionCase.instructionLiable.established = false ∧ instructionUnpresented.mayNotExecute.established ∧
    instructionUnpresented.instructionLiable.established ∧ instructionUnpresented.instructionCap.established ∧
    instructionUnpresented.compensationCents = 3000000 ∧ instructionKnew.mustNotExecute.established ∧
    instructionNoHolder.noDisposal.established ∧
    objectionCase.objectionAllowed.established ∧ objectionReference.objectionBarred.established ∧
    objectionReference.referenceOnly.established ∧ objectionOther.objectionBarred.established ∧
    objectionOther.objectionAllowed.established = false ∧ objectionExecuting.executingObjection.established ∧
    objectionCase.executingObjection.established = false ∧
    traditionCase.tradition.established ∧ traditionThirdCase.traditionThird.established ∧
    traditionNone.noTradition.established ∧ traditionNone.tradition.established = false := by
  decide +kernel

theorem liability_deviations_need_negotiation_standard_terms_are_bounded_and_sea_law_follows_bill_or_longer_sea_stretch :
    deviationCase.deviationEffective.established ∧ deviationUnnegotiated.deviationVoid.established ∧
    deviationUnnegotiated.deviationEffective.established = false ∧ deviationLetter.letterFree.established ∧
    deviationLetter.negotiationNeeded.established = false ∧
    clauseCase.clauseBarred.established ∧ clauseSender.clauseAvailable.established ∧
    clauseSender.clauseBarred.established = false ∧
    capCase.capRange.established ∧ capCase.capWorse.established = false ∧ capCase.standardCap.established ∧
    capCase.effectiveUnits = 600 ∧ capWorseCase.capWorse.established ∧ capWorseCase.capRange.established = false ∧
    capWorseCase.effectiveUnits = 5000 ∧ capInvalid.standardCapInvalid.established ∧ capInvalid.effectiveUnits = 833 ∧
    capTooLow.standardCapInvalid.established ∧ senderLimitCase.senderLimit.established ∧
    consumerCase.consumerBar.established ∧ consumerCase.effectiveUnits = 833 ∧
    consumerFavourable.consumerFree.established ∧ consumerFavourable.consumerBar.established = false ∧
    foreignDomestic.foreignStill.established ∧ foreignAbroad.foreignNot.established ∧
    foreignAbroad.foreignStill.established = false ∧
    seaBill.byBill.established ∧ seaBill.seaLaw.established ∧ seaBill.bySeaStretch.established = false ∧
    seaLonger.bySeaStretch.established ∧ seaLonger.seaLaw.established ∧ landCase.landLaw.established ∧
    landCase.seaLaw.established = false ∧ seaTranship.seaLaw.established = false ∧
    seaTranship.landLaw.established = false := by
  decide +kernel

private def ccCase (id description : String) (a : Claim) : PackageCase :=
  ⟨"hgb-carriage-claims-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Fristen werden nach Kalendertagen gerechnet (Fristbeginn mit Ablauf des Ereignistages); § 193 BGB und die Feinheiten des § 209 BGB sind nicht abgebildet. Beträge sind Cent, Beträge je Kilogramm Hundertstel Rechnungseinheiten. Pfandrechte, Ladescheinlage, Kenntnis, Aushandeln und Wegstrecken werden als Belege oder Eingaben übernommen."]⟩

def cases : List PackageCase := [
  ccCase "delivered" "Ein Stückgut wird am 10. März 2026 abgeliefert; am 10. März 2027 läuft die Jahresfrist noch." delivered,
  ccCase "delivered-expired" "Einen Tag später ist der Anspruch verjährt." deliveredExpired,
  ccCase "intent" "Bei Vorsatz verjährt der Anspruch erst nach drei Jahren." intentCase,
  ccCase "gross-negligence" "Ein dem Vorsatz gleichstehendes Verschulden verlängert die Frist ebenfalls; nach drei Jahren ist der Anspruch verjährt." gravelyNegligent,
  ccCase "lost-goods" "Das Gut wurde nicht abgeliefert; die Frist läuft ab dem Tag, an dem es hätte abgeliefert werden müssen." lostGoods,
  ccCase "leap-day" "Ablieferung am Schalttag; die Frist endet am 28. Februar des übernächsten Jahres." leapDelivery,
  ccCase "recourse" "Rückgriffsanspruch nach rechtskräftigem Urteil, Schuldner rechtzeitig unterrichtet." recourseCase,
  ccCase "recourse-no-notice" "Der Rückgriffsschuldner wurde nicht binnen drei Monaten unterrichtet; es bleibt beim gewöhnlichen Fristbeginn." recourseNoNotice,
  ccCase "recourse-satisfied" "Ohne rechtskräftiges Urteil beginnt die Frist mit der Befriedigung des Rückgriffsgläubigers." recourseSatisfied,
  ccCase "suspended" "Der Absender erhebt in Textform Ansprüche; der Frachtführer lehnt nach 45 Tagen ab. Eine weitere Erklärung hemmt nicht erneut." suspendedCase,
  ccCase "hold-open" "Der Frachtführer hat noch nicht abgelehnt; die Hemmung dauert an." holdOpen,
  ccCase "hold-formless" "Die Anspruchserhebung ist nicht in Textform erfolgt; es tritt keine Hemmung ein." holdFormless,
  ccCase "late-declaration" "Die Erklärung geht erst nach Fristablauf ein." lateDeclaration,
  ccCase "agreement" "Eine im Einzelnen ausgehandelte Vereinbarung verlängert die Frist auf zwei Jahre." agreementCase,
  ccCase "agreement-void" "Die Vereinbarung ist nicht ausgehandelt und daher unwirksam." agreementVoidCase,
  ccCase "pledge" "Der Frachtführer hält Gut des Absenders; er hat ein Pfandrecht für Forderungen aus dem Frachtvertrag, für unbestrittene andere Forderungen und an den Begleitpapieren." pledgeCase,
  ccCase "pledge-third" "Das Gut gehört einem Dritten, der der Beförderung zugestimmt hat; nur die Forderungen aus dem Frachtvertrag sind gesichert." pledgeThird,
  ccCase "pledge-disputed" "Die Forderung ist bestritten und stammt nicht aus dem Frachtvertrag; es besteht kein Pfandrecht." pledgeDisputed,
  ccCase "pledge-released" "Der Frachtführer hat das Gut aus der Hand gegeben und kann nicht mehr darüber verfügen." pledgeReleased,
  ccCase "pledge-document" "Der Frachtführer kann über das Gut mittels Ladescheins verfügen; das Pfandrecht besteht." pledgeDocument,
  ccCase "pledge-after-delivery" "Das Pfandrecht wird am dritten Tag nach der Ablieferung gerichtlich geltend gemacht; das Gut ist beim Empfänger." pledgeAfterDelivery,
  ccCase "pledge-late-suit" "Die gerichtliche Geltendmachung erfolgt erst am vierten Tag; das Pfandrecht ist erloschen." pledgeLateSuit,
  ccCase "pledge-goods-gone" "Das Gut ist nicht mehr beim Empfänger; das Pfandrecht ist erloschen." pledgeGoodsGone,
  ccCase "notice-consignee" "Androhung und Benachrichtigung gehen an den ermittelbaren Empfänger." noticeConsignee,
  ccCase "notice-sender" "Der Empfänger ist nicht zu ermitteln; Androhung und Benachrichtigung gehen an den Absender." noticeSender,
  ccCase "notice-refused" "Der Empfänger verweigert die Annahme; Androhung und Benachrichtigung gehen an den Absender." noticeRefused,
  ccCase "successive" "Mehrere Frachtführer und ein Spediteur befördern nacheinander; der letzte zieht die Forderungen ein und befriedigt die vorherigen." successiveCase,
  ccCase "single-carrier" "Es hat nur ein Frachtführer befördert." singleCarrier,
  ccCase "rank-age" "Zwei Beförderungspfandrechte am selben Gut: das spätere geht vor." rankAge,
  ccCase "rank-reverse" "Dieselben Pfandrechte in umgekehrter Reihenfolge." rankReverse,
  ccCase "rank-same-day" "Beide Pfandrechte sind am selben Tag entstanden; das Gesetz bestimmt keinen Vorrang." rankSame,
  ccCase "rank-commission" "Das Beförderungspfandrecht geht dem nicht aus der Versendung entstandenen Pfandrecht des Kommissionärs vor." rankCommission,
  ccCase "rank-advance" "Das Beförderungspfandrecht geht dem Pfandrecht des Spediteurs für Vorschüsse vor, obwohl dieses später entstanden ist." rankAdvance,
  ccCase "rank-other-goods" "Die Pfandrechte bestehen an verschiedenem Gut; keine Rangfolge." rankOtherGoods,
  ccCase "bill" "Der Frachtführer stellt einen vollständigen, unterzeichneten Orderladeschein mit Empfängerbenennung aus." billCase,
  ccCase "bill-defective" "Dem Ladeschein fehlen Angaben und die Unterschrift; er nennt keinen Empfänger und gilt als an Order des Absenders gestellt." billDefective,
  ccCase "bill-stamped" "Die Unterschrift ist durch Stempel nachgebildet." billStamped,
  ccCase "electronic" "Ein elektronischer Ladeschein erfüllt dieselben Funktionen bei gewahrter Authentizität und Integrität." electronicCase,
  ccCase "electronic-tampered" "Die Integrität der Aufzeichnung ist nicht gewahrt." electronicTampered,
  ccCase "holder-bearer" "Der Inhaber eines Inhaberladescheins ist legitimierter Besitzer und gilt als berechtigt." holderBearer,
  ccCase "holder-order" "Der Orderladeschein benennt den Besitzer als Empfänger." holderOrder,
  ccCase "holder-endorsed" "Der Besitzer des Orderladescheins ist durch eine lückenlose Indossamentenreihe ausgewiesen." holderEndorsed,
  ccCase "holder-named" "Der Ladeschein lautet auf den Namen des Besitzers." holderNamed,
  ccCase "holder-none" "Der Besitzer ist nicht legitimiert; er darf die Ansprüche nicht geltend machen." holderNone,
  ccCase "presumption-rebutted" "Der Frachtführer weist nach, dass er das Gut anders übernommen hat." presumptionRebutted,
  ccCase "consignee-bar" "Der Ladeschein wird an den benannten Empfänger begeben; der Frachtführer kann die Vermutung nicht widerlegen." consigneeBarCase,
  ccCase "third-bar" "Der Ladeschein wird an einen Dritten übertragen; auch ihm gegenüber ist die Vermutung nicht widerlegbar." thirdBarCase,
  ccCase "consignee-knew" "Dem Empfänger war die Unrichtigkeit bekannt; die Vermutung ist widerlegbar." consigneeKnew,
  ccCase "foreign-bill" "Der Berechtigte nimmt den ausführenden Frachtführer in Anspruch; der Ladeschein stammt nicht von diesem." foreignBillCase,
  ccCase "delivery" "Der legitimierte Besitzer verlangt nach Ankunft die Ablieferung gegen Rückgabe des Ladescheins und Zahlung." deliveryCase,
  ccCase "delivery-unpaid" "Die ausstehenden Zahlungen sind nicht geleistet; der Frachtführer muss nicht abliefern." deliveryUnpaid,
  ccCase "delivery-knew" "Der Frachtführer liefert dem Besitzer ab, obwohl er dessen fehlende Berechtigung kannte; der Schaden von 50 000 Euro wird auf den Verlustbetrag von 30 000 Euro begrenzt." deliveryKnew,
  ccCase "delivery-low-damage" "Der Schaden von 10 000 Euro liegt unter dem Verlustbetrag." deliveryLowDamage,
  ccCase "delivery-wrong-person" "Das Gut wird einem anderen als dem legitimierten Besitzer abgeliefert." deliveryWrongPerson,
  ccCase "instruction" "Der Besitzer legt den Ladeschein vor und erteilt eine Weisung." instructionCase,
  ccCase "instruction-unpresented" "Der Frachtführer befolgt eine Weisung ohne Vorlage; der Schaden von 40 000 Euro wird auf 30 000 Euro begrenzt." instructionUnpresented,
  ccCase "instruction-knew" "Der Frachtführer weiß, dass der Besitzer nicht berechtigt ist; er darf die Weisung nicht ausführen." instructionKnew,
  ccCase "instruction-no-holder" "Ein Nichtbesitzer erteilt eine Weisung." instructionNoHolder,
  ccCase "objection" "Der Frachtführer wendet den Inhalt des Ladescheins ein." objectionCase,
  ccCase "objection-reference" "Die Einwendung beruht auf einer im Ladeschein nur in Bezug genommenen Vereinbarung." objectionReference,
  ccCase "objection-other" "Die Einwendung gehört zu keiner zugelassenen Art." objectionOther,
  ccCase "objection-executing" "Der ausführende Frachtführer erhebt eine Gültigkeitseinwendung." objectionExecuting,
  ccCase "tradition" "Der Ladeschein wird dem benannten Empfänger begeben, der Frachtführer hat das Gut im Besitz." traditionCase,
  ccCase "tradition-third" "Der Ladeschein wird an einen Dritten übertragen." traditionThirdCase,
  ccCase "tradition-none" "Der Frachtführer hat das Gut nicht mehr im Besitz; die Traditionswirkung fehlt." traditionNone,
  ccCase "deviation" "Eine im Einzelnen ausgehandelte Haftungsabrede ist wirksam." deviationCase,
  ccCase "deviation-unnegotiated" "Die nicht ausgehandelte Haftungsabrede ist unwirksam." deviationUnnegotiated,
  ccCase "deviation-letter" "Bei Briefen und briefähnlichen Sendungen gilt die Beschränkung nicht." deviationLetter,
  ccCase "clause-bill" "Eine nachteilige Klausel im Ladeschein kann dem Empfänger nicht entgegengehalten werden." clauseCase,
  ccCase "clause-sender" "Ohne Begebung oder Übertragung bleibt die Klausel anwendbar." clauseSender,
  ccCase "cap-range" "Vorformulierte Bedingungen setzen 6 Rechnungseinheiten je Kilogramm mit Hinweis fest." capCase,
  ccCase "cap-worse" "Der Betrag von 50 Rechnungseinheiten ist für den Verwender ungünstiger als der gesetzliche." capWorseCase,
  ccCase "cap-no-notice" "Der Betrag von 6 Rechnungseinheiten ohne Hinweis ist unwirksam." capInvalid,
  ccCase "cap-too-low" "Ein Betrag von einer Rechnungseinheit liegt unter der Untergrenze." capTooLow,
  ccCase "sender-limit" "Vorformulierte Bedingungen beschränken die Entschädigung des Absenders nach § 414." senderLimitCase,
  ccCase "consumer" "Eine Abweichung belastet einen Verbraucher; es bleibt beim gesetzlichen Höchstbetrag." consumerCase,
  ccCase "consumer-favourable" "Die Abweichung begünstigt den Verbraucher." consumerFavourable,
  ccCase "foreign-domestic" "Ausländisches Recht, Übernahme und Ablieferung im Inland." foreignDomestic,
  ccCase "foreign-abroad" "Ausländisches Recht, Ablieferung im Ausland." foreignAbroad,
  ccCase "sea-bill" "Beförderung auf Binnen- und Seegewässern ohne Umladung mit Konnossement; Seefrachtrecht." seaBill,
  ccCase "sea-longer" "Ohne Konnossement, aber mit größerer Seestrecke; Seefrachtrecht." seaLonger,
  ccCase "land" "Ohne Konnossement und mit kürzerer Seestrecke bleibt es beim Landfrachtrecht." landCase,
  ccCase "sea-transhipment" "Das Gut wird umgeladen; § 450 ist nicht anwendbar." seaTranship
]

end Examples

def package : Package :=
  ⟨"carriage-claims", "Verjährung, Pfandrecht, Ladeschein und abweichende Vereinbarungen nach §§ 439–450 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CarriageClaims

