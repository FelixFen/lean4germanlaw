import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.FreightForwarding

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev dutySource := "hgb.453.1.1.forwarder-must-arrange-the-shipment"
abbrev paymentSource := "hgb.453.2.1.shipper-must-pay-the-agreed-remuneration"
abbrev scopeSource := "hgb.453.3.1.section-applies-to-commercial-forwarding-only"
abbrev supplementSource := "hgb.453.3.2.first-section-of-fourth-book-applies-in-addition-except-348-to-350"
abbrev organisationSource := "hgb.454.1.1.duty-covers-the-organisation-of-the-carriage"
abbrev otherServicesSource := "hgb.454.2.1.agreed-ancillary-services-are-performed"
abbrev contractOnlySource := "hgb.454.2.2.only-the-contracts-are-owed-if-so-agreed"
abbrev ownNameSource := "hgb.454.3.1.contracts-in-own-name"
abbrev shipperNameSource := "hgb.454.3.2.contracts-in-shippers-name-if-authorised"
abbrev interestSource := "hgb.454.4.1.safeguard-shippers-interest-and-follow-instructions"
abbrev packagingSource := "hgb.455.1.1.shipper-packs-and-marks-and-provides-papers"
abbrev dangerSource := "hgb.455.1.2.shipper-notifies-dangerous-goods-in-text-form"
abbrev causeNr1Source := "hgb.455.2.nr1.insufficient-packaging-or-marking"
abbrev causeNr2Source := "hgb.455.2.nr2.omitted-notice-of-dangerous-goods"
abbrev causeNr3Source := "hgb.455.2.nr3.missing-or-wrong-documents-for-official-handling"
abbrev reimburseSource := "hgb.455.2.1.shipper-reimburses-without-fault"
abbrev contributionSource := "hgb.455.2.2.contribution-of-the-forwarder-under-414-2"
abbrev consumerSource := "hgb.455.3.1.consumer-shipper-reimburses-only-with-fault"
abbrev dueSource := "hgb.456.1.remuneration-due-on-handover-to-the-carrier"
abbrev assertSource := "hgb.457.1.shipper-asserts-claims-only-after-assignment"
abbrev creditorsSource := "hgb.457.2.claims-deemed-transferred-towards-creditors"
abbrev selfEntryRightSource := "hgb.458.1.forwarder-may-carry-by-self-entry"
abbrev selfEntryCarrierSource := "hgb.458.2.self-entry-gives-rights-and-duties-of-a-carrier"
abbrev selfEntryFreightSource := "hgb.458.3.ordinary-freight-in-addition-to-remuneration"
abbrev fixedCarrierSource := "hgb.459.1.fixed-price-with-carriage-gives-carrier-position"
abbrev fixedExpensesSource := "hgb.459.2.expenses-only-if-customary"
abbrev consolidationRightSource := "hgb.460.1.forwarder-may-consolidate-shipments"
abbrev consolidationCarrierSource := "hgb.460.2.1.consolidation-gives-rights-and-duties-of-a-carrier"
abbrev consolidationFeeSource := "hgb.460.2.2.appropriate-remuneration-capped-at-ordinary-freight"
abbrev custodySource := "hgb.461.1.1.liability-for-loss-or-damage-in-custody"
abbrev carrierRulesSource := "hgb.461.1.2.carrier-rules-on-exemption-and-cap-apply-accordingly"
abbrev breachSource := "hgb.461.2.1.liability-for-breach-of-duty-under-454"
abbrev careSource := "hgb.461.2.2.release-if-damage-unavoidable-with-merchant-care"
abbrev apportionSource := "hgb.461.3.1.contribution-of-shipper-or-defect-of-goods"
abbrev staffSource := "hgb.462.1.forwarder-answers-for-staff-acting-in-their-duties"
abbrev auxiliarySource := "hgb.462.2.forwarder-answers-for-others-used-to-arrange-the-shipment"
abbrev pledgeContractSource := "hgb.464.1.pledge-for-all-claims-from-the-contract"
abbrev pledgeOtherSource := "hgb.464.2.pledge-for-undisputed-claims-from-other-contracts"
abbrev pledgeRulesSource := "hgb.464.3.rules-of-440-on-possession-papers-and-notices-apply"
abbrev successorSource := "hgb.465.1.forwarder-delivering-with-a-carrier-exercises-prior-rights"
abbrev transferSource := "hgb.465.2.claim-and-pledge-pass-to-the-paying-successor"
abbrev negotiationSource := "hgb.466.1.1.deviation-only-by-individually-negotiated-agreement"
abbrev standardCapSource := "hgb.466.2.1.standard-terms-may-change-the-cap-within-limits"
abbrev shipperLimitSource := "hgb.466.2.2.standard-terms-may-limit-the-shippers-liability"
abbrev carrierRuleDeviationSource := "hgb.466.3.1.deviation-from-carrier-rules-only-as-freight-law-allows"
abbrev consumerBarSource := "hgb.466.4.1.consumer-shipper-never-to-his-detriment"
abbrev foreignLawSource := "hgb.466.5.1.paragraphs-1-to-4-apply-despite-foreign-law-if-both-places-domestic"
abbrev limitationSource := "hgb.463.1.limitation-follows-section-439"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Name, unter dem der Spediteur die Verträge schließt. -/
inductive NameUsed where
  | own | shipper
  deriving BEq, DecidableEq, Repr

/-- Eigene Leute, sonstige zur Besorgung eingesetzte Personen, andere. -/
inductive Helper where
  | staff | auxiliary | stranger
  deriving BEq, DecidableEq, Repr

inductive GoodsOwner where
  | shipper | third
  deriving BEq, DecidableEq, Repr

inductive ClaimKind where
  | thisContract | otherUndisputed | otherDisputed
  deriving BEq, DecidableEq, Repr

inductive Predecessor where
  | carrier | forwarder | other
  deriving BEq, DecidableEq, Repr

/-- Ein Speditionsgeschäft. Beträge sind Cent, Gewichte ganze Kilogramm, `capHundredths` und `szrCents` siehe unten. -/
structure Order where
  forwarder : String
  atTime : Moment
  -- § 453
  shipmentContract : Evidence := .unknown
  feeAgreed : Evidence := .unknown
  commercial : Evidence := .unknown
  merchantSetupNeeded : Evidence := .unknown
  registeredUnderSec2 : Evidence := .unknown
  -- § 454
  otherServicesAgreed : Evidence := .unknown
  contractOnly : Evidence := .unknown
  actsInName : NameUsed := .own
  authorized : Evidence := .unknown
  instructionGiven : Evidence := .unknown
  instructionFollowed : Evidence := .unknown
  -- § 455
  packagingNeeded : Evidence := .unknown
  packagingInsufficient : Evidence := .unknown
  dangerous : Evidence := .unknown
  noticeGiven : Evidence := .unknown
  docsDefective : Evidence := .unknown
  consumer : Evidence := .unknown
  shipperFault : Evidence := .unknown
  forwarderLoss : Nat := 0
  forwarderContributed : Evidence := .unknown
  forwarderContributionPct : Nat := 0
  -- §§ 456, 457
  handedOver : Evidence := .unknown
  ownNameForShipper : Evidence := .unknown
  assigned : Evidence := .unknown
  againstCreditors : Evidence := .unknown
  -- §§ 458 bis 460
  selfEntry : Evidence := .unknown
  fixedPrice : Evidence := .unknown
  priceIncludesTransport : Evidence := .unknown
  expensesCustomary : Evidence := .unknown
  ownAccountContract : Evidence := .unknown
  otherShippersGoods : Evidence := .unknown
  fee : Nat := 0
  ordinaryFreight : Nat := 0
  appropriateFee : Nat := 0
  expenses : Nat := 0
  -- §§ 461, 462
  inCustody : Evidence := .unknown
  lossOrDamage : Evidence := .unknown
  unavoidable : Evidence := .unknown
  qualifiedFault : Evidence := .unknown
  /-- Rohgewicht der ganzen Sendung und des entwerteten Teils; ob die ganze Sendung entwertet ist. -/
  wholeKg : Nat := 0
  devaluedKg : Nat := 0
  wholeDevalued : Bool := true
  /-- Cent je Sonderziehungsrecht am Tag der Übernahme (Eingabe). -/
  szrCents : Nat := 0
  damage : Nat := 0
  breachOf454 : Evidence := .unknown
  careful : Evidence := .unknown
  contributed : Evidence := .unknown
  contributionPct : Nat := 0
  helper : Helper := .stranger
  inDuties : Evidence := .unknown
  usedForArranging : Evidence := .unknown
  -- §§ 464, 465
  handedForShipping : Evidence := .unknown
  goodsOwner : GoodsOwner := .shipper
  thirdConsented : Evidence := .unknown
  claim : ClaimKind := .thisContract
  inPossession : Evidence := .unknown
  delivered : Evidence := .unknown
  suedWithinThreeDays : Evidence := .unknown
  recipientHolds : Evidence := .unknown
  recipientDeterminable : Evidence := .unknown
  alsoDelivers : Evidence := .unknown
  predecessor : Predecessor := .other
  paidBySuccessor : Evidence := .unknown
  -- § 466
  deviates : Evidence := .unknown
  negotiated : Evidence := .unknown
  letters : Evidence := .unknown
  standardTerms : Evidence := .unknown
  /-- Vereinbarter Höchstbetrag je Kilogramm in Hundertsteln einer Rechnungseinheit (8,33 = 833). -/
  capHundredths : Nat := 833
  notice : Evidence := .unknown
  limitsShipper : Evidence := .unknown
  deviatesCarrierRules : Evidence := .unknown
  freightLawAllows : Evidence := .unknown
  toDetriment : Evidence := .unknown
  foreignLaw : Evidence := .unknown
  pickupDomestic : Evidence := .unknown
  deliveryDomestic : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Order.scope (a : Order) (source : String) : Guard := .all [
  .check "Der Spediteur ist bezeichnet" (!a.forwarder.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

/-! ### § 453 -/

def Order.duty (a : Order) : Guard := .all [
  a.scope dutySource,
  .fact "Der Spediteur ist durch Vertrag verpflichtet, die Versendung des Gutes zu besorgen" a.shipmentContract [dutySource]]

def Order.payment (a : Order) : Guard := .all [
  a.scope paymentSource,
  .fact "Der Spediteur ist durch Vertrag verpflichtet, die Versendung zu besorgen" a.shipmentContract [paymentSource],
  .fact "Eine Vergütung ist vereinbart" a.feeAgreed [paymentSource]]

/-- Speditionsvertrag über gewerbliche Besorgung: Voraussetzung der folgenden Vorschriften. -/
def Order.applies (a : Order) (source : String) : Guard := .all [
  a.scope source,
  .fact "Ein Speditionsvertrag liegt vor" a.shipmentContract [source],
  .fact "Die Besorgung der Versendung gehört zum Betrieb eines gewerblichen Unternehmens" a.commercial [source]]

def Order.supplement (a : Order) : Guard := .all [
  a.applies supplementSource,
  .deny (.fact "Das Unternehmen erfordert nach Art oder Umfang einen kaufmännisch eingerichteten Geschäftsbetrieb"
    a.merchantSetupNeeded [supplementSource]),
  .deny (.fact "Die Firma ist nach § 2 in das Handelsregister eingetragen" a.registeredUnderSec2 [supplementSource])]

/-! ### § 454 -/

def Order.organisation (a : Order) : Guard := a.applies organisationSource

def Order.otherServices (a : Order) (source : String) : Guard := .all [
  a.applies source,
  .fact "Sonstige auf die Beförderung bezogene Leistungen sind vereinbart" a.otherServicesAgreed [source]]

def Order.performServices (a : Order) : Guard := .all [
  a.otherServices otherServicesSource,
  .deny (.fact "Nach der Vereinbarung schuldet der Spediteur nur den Abschluss der Verträge" a.contractOnly [otherServicesSource])]

def Order.contractServicesOnly (a : Order) : Guard := .all [
  a.otherServices contractOnlySource,
  .fact "Nach der Vereinbarung schuldet der Spediteur nur den Abschluss der Verträge" a.contractOnly [contractOnlySource]]

def Order.ownName (a : Order) : Guard := .all [
  a.applies ownNameSource, .check "Der Spediteur schließt im eigenen Namen" (a.actsInName == .own)]

def Order.shipperName (a : Order) : Guard := .all [
  a.applies shipperNameSource, .check "Der Spediteur schließt im Namen des Versenders" (a.actsInName == .shipper),
  .fact "Der Spediteur ist zum Handeln im Namen des Versenders bevollmächtigt" a.authorized [shipperNameSource]]

def Order.interest (a : Order) : Guard := a.applies interestSource

def Order.instructionBreach (a : Order) : Guard := .all [
  a.applies interestSource,
  .fact "Der Versender hat eine Weisung erteilt" a.instructionGiven [interestSource],
  .deny (.fact "Der Spediteur hat die Weisung befolgt" a.instructionFollowed [interestSource])]

/-! ### § 455 -/

def Order.packagingDuty (a : Order) : Guard := .all [
  a.applies packagingSource, .fact "Verpackung, Kennzeichnung, Urkunden oder Auskünfte sind für die Pflichten des Spediteurs erforderlich" a.packagingNeeded [packagingSource]]

def Order.dangerDuty (a : Order) : Guard := .all [
  a.applies dangerSource, .fact "Gefährliches Gut soll versendet werden" a.dangerous [dangerSource]]

def Order.dangerOmitted (a : Order) : Guard := .all [
  a.dangerDuty, .deny (.fact "Der Versender hat rechtzeitig in Textform die Art der Gefahr mitgeteilt" a.noticeGiven [dangerSource])]

def Order.causeNr1 (a : Order) : Guard := .all [
  a.applies causeNr1Source,
  .fact "Verpackung oder Kennzeichnung sind ungenügend" a.packagingInsufficient [causeNr1Source]]

def Order.causeNr2 (a : Order) : Guard := .all [
  a.applies causeNr2Source,
  .fact "Gefährliches Gut soll versendet werden" a.dangerous [causeNr2Source],
  .deny (.fact "Der Versender hat rechtzeitig in Textform die Art der Gefahr mitgeteilt" a.noticeGiven [causeNr2Source])]

def Order.causeNr3 (a : Order) : Guard := .all [
  a.applies causeNr3Source,
  .fact "Urkunden oder Auskünfte für die amtliche Behandlung fehlen oder sind unvollständig oder unrichtig" a.docsDefective
    [causeNr3Source]]

def Order.cause (a : Order) : Guard := .any [a.causeNr1, a.causeNr2, a.causeNr3]

def Order.reimbursement (a : Order) : Guard := .all [
  a.applies reimburseSource, a.cause,
  .deny (.fact "Der Versender ist Verbraucher" a.consumer [reimburseSource])]

def Order.consumerReimbursement (a : Order) : Guard := .all [
  a.applies consumerSource, a.cause,
  .fact "Der Versender ist Verbraucher" a.consumer [consumerSource],
  .fact "Den Versender trifft ein Verschulden" a.shipperFault [consumerSource]]

def Order.reimbursable (a : Order) : Bool := a.reimbursement.established || a.consumerReimbursement.established

def Order.contribution (a : Order) : Guard := .all [
  a.applies contributionSource,
  .fact "Ein Verhalten des Spediteurs hat zum Schaden beigetragen" a.forwarderContributed [contributionSource]]

/-- Ersatz des Versenders an den Spediteur, nach dem Mitwirkungsanteil des Spediteurs gekürzt (§ 414 Absatz 2). -/
def Order.shipperOwes (a : Order) : Nat :=
  if a.reimbursable then
    (if a.contribution.established then a.forwarderLoss * (100 - min a.forwarderContributionPct 100) / 100
     else a.forwarderLoss)
  else 0

/-! ### §§ 456 und 457 -/

def Order.due (a : Order) : Guard := .all [
  a.applies dueSource,
  .fact "Das Gut ist dem Frachtführer oder Verfrachter übergeben worden" a.handedOver [dueSource]]

def Order.blockedClaim (a : Order) : Guard := .all [
  a.applies assertSource,
  .fact "Der Spediteur hat für Rechnung des Versenders im eigenen Namen abgeschlossen" a.ownNameForShipper [assertSource],
  .deny (.fact "Die Forderung ist an den Versender abgetreten" a.assigned [assertSource])]

def Order.mayAssert (a : Order) : Guard := .all [
  a.applies assertSource,
  .fact "Der Spediteur hat für Rechnung des Versenders im eigenen Namen abgeschlossen" a.ownNameForShipper [assertSource],
  .fact "Die Forderung ist an den Versender abgetreten" a.assigned [assertSource]]

def Order.deemedTransferred (a : Order) : Guard := .all [
  a.applies creditorsSource,
  .fact "Der Spediteur hat für Rechnung des Versenders im eigenen Namen abgeschlossen" a.ownNameForShipper [creditorsSource],
  .fact "Streitig ist das Verhältnis zu den Gläubigern des Spediteurs" a.againstCreditors [creditorsSource]]

/-! ### §§ 458 bis 460 -/

def Order.selfEntryRight (a : Order) : Guard := a.applies selfEntryRightSource

def Order.selfEntryCarrier (a : Order) (source : String) : Guard := .all [
  a.applies source, .fact "Der Spediteur führt die Beförderung durch Selbsteintritt aus" a.selfEntry [source]]

/-- Forderung des Spediteurs: Vergütung zuzüglich gewöhnlicher Fracht bei Selbsteintritt. -/
def Order.claimWithSelfEntry (a : Order) : Nat :=
  a.fee + (if (a.selfEntryCarrier selfEntryFreightSource).established then a.ordinaryFreight else 0)

def Order.fixedCarrier (a : Order) (source : String) : Guard := .all [
  a.applies source,
  .fact "Als Vergütung ist ein bestimmter Betrag vereinbart" a.fixedPrice [source],
  .fact "Der Betrag schließt die Kosten der Beförderung ein" a.priceIncludesTransport [source]]

def Order.fixedExpenses (a : Order) : Guard := .all [
  a.fixedCarrier fixedExpensesSource,
  .fact "Der Ersatz von Aufwendungen ist üblich" a.expensesCustomary [fixedExpensesSource]]

def Order.fixedNoExpenses (a : Order) : Guard := .all [
  a.fixedCarrier fixedExpensesSource,
  .deny (.fact "Der Ersatz von Aufwendungen ist üblich" a.expensesCustomary [fixedExpensesSource])]

/-- Ersatzfähige Aufwendungen: bei Fixkostenspedition nur, soweit üblich. -/
def Order.expensesClaim (a : Order) : Nat :=
  if a.fixedNoExpenses.established then 0 else a.expenses

def Order.consolidationRight (a : Order) : Guard := a.applies consolidationRightSource

def Order.consolidation (a : Order) (source : String) : Guard := .all [
  a.applies source,
  .fact "Das Gut wird zusammen mit Gut eines anderen Versenders befördert" a.otherShippersGoods [source],
  .fact "Der Frachtvertrag über die Sammelladung ist für Rechnung des Spediteurs geschlossen" a.ownAccountContract [source]]

/-- Vergütung bei Sammelladung: angemessen, höchstens die gewöhnliche Fracht des einzelnen Gutes. -/
def Order.consolidationFee (a : Order) : Nat :=
  if (a.consolidation consolidationFeeSource).established then min a.appropriateFee a.ordinaryFreight else a.fee

/-! ### § 461 -/

def Order.custodyDamage (a : Order) (source : String) : Guard := .all [
  a.applies source,
  .fact "Das Gut befand sich in der Obhut des Spediteurs" a.inCustody [source],
  .fact "Das Gut ist verloren gegangen oder beschädigt worden" a.lossOrDamage [source]]

def Order.custodyLiable (a : Order) : Guard := .all [
  a.custodyDamage custodySource,
  .deny (.fact "Der Schaden beruht auf Umständen, die auch bei größter Sorgfalt nicht vermeidbar waren (§ 426)" a.unavoidable
    [custodySource])]

def Order.exempt (a : Order) : Guard := .all [
  a.custodyDamage carrierRulesSource,
  .fact "Der Schaden beruht auf Umständen, die auch bei größter Sorgfalt nicht vermeidbar waren (§ 426)" a.unavoidable
    [carrierRulesSource]]

def Order.capLifted (a : Order) : Guard := .all [
  a.custodyDamage carrierRulesSource,
  .fact "Vorsatz oder qualifizierte Leichtfertigkeit des Spediteurs oder seiner Leute (§ 435)" a.qualifiedFault [carrierRulesSource]]

/-- Berechnungsgrundlage nach § 431 Absatz 2: die ganze Sendung oder der entwertete Teil, in Kilogramm. -/
def Order.baseKg (a : Order) : Nat := if a.wholeDevalued then a.wholeKg else a.devaluedKg

/-- Höchstbetrag in Hundertsteln Rechnungseinheiten: 8,33 je Kilogramm. -/
def Order.capSzrHundredths (a : Order) : Nat := a.baseKg * 833

/-- Höchstbetrag in Cent nach Umrechnung der Rechnungseinheit (§ 431 Absatz 4). -/
def Order.capCents (a : Order) : Nat := a.capSzrHundredths * a.szrCents / 100

def Order.cap (a : Order) : Guard := .all [
  a.custodyDamage carrierRulesSource,
  .deny (.fact "Der Schaden beruht auf Umständen, die auch bei größter Sorgfalt nicht vermeidbar waren (§ 426)" a.unavoidable
    [carrierRulesSource]),
  .deny (.fact "Vorsatz oder qualifizierte Leichtfertigkeit des Spediteurs oder seiner Leute (§ 435)" a.qualifiedFault
    [carrierRulesSource])]

def Order.notCustodyDamage (a : Order) : Guard := .any [
  .deny (.fact "Das Gut befand sich in der Obhut des Spediteurs" a.inCustody),
  .deny (.fact "Das Gut ist verloren gegangen oder beschädigt worden" a.lossOrDamage)]

def Order.breachLiable (a : Order) : Guard := .all [
  a.applies breachSource, a.notCustodyDamage,
  .fact "Der Spediteur hat eine ihm nach § 454 obliegende Pflicht verletzt" a.breachOf454 [breachSource],
  .deny (.fact "Der Schaden war durch die Sorgfalt eines ordentlichen Kaufmanns nicht abzuwenden" a.careful [breachSource])]

def Order.released (a : Order) : Guard := .all [
  a.applies careSource, a.notCustodyDamage,
  .fact "Der Spediteur hat eine ihm nach § 454 obliegende Pflicht verletzt" a.breachOf454 [careSource],
  .fact "Der Schaden war durch die Sorgfalt eines ordentlichen Kaufmanns nicht abzuwenden" a.careful [careSource]]

def Order.apportioned (a : Order) : Guard := .all [
  a.applies apportionSource,
  .fact "Ein Verhalten des Versenders oder ein besonderer Mangel des Gutes hat mitgewirkt" a.contributed [apportionSource]]

/-- Schaden nach Abzug des Mitwirkungsanteils (§ 461 Absatz 3). -/
def Order.shareOfDamage (a : Order) : Nat :=
  if a.apportioned.established then a.damage * (100 - min a.contributionPct 100) / 100 else a.damage

/-- Zu leistender Ersatz des Spediteurs: in der Obhut begrenzt auf den Höchstbetrag, sonst in voller Höhe. -/
def Order.compensation (a : Order) : Nat :=
  if a.custodyLiable.established then
    (if a.capLifted.established then a.shareOfDamage else min a.shareOfDamage a.capCents)
  else if a.breachLiable.established then a.shareOfDamage
  else 0

def Order.staff (a : Order) : Guard := .all [
  a.applies staffSource, .check "Der Handelnde gehört zu den Leuten des Spediteurs" (a.helper == .staff),
  .fact "Die Leute handeln in Ausübung ihrer Verrichtungen" a.inDuties [staffSource]]

def Order.auxiliaryPerson (a : Order) : Guard := .all [
  a.applies auxiliarySource, .check "Der Handelnde ist eine sonstige eingesetzte Person" (a.helper == .auxiliary),
  .fact "Der Spediteur hat sich der Person zur Besorgung der Versendung bedient" a.usedForArranging [auxiliarySource]]

/-! ### §§ 464 und 465 -/

def Order.pledgedGoods (a : Order) (source : String) : Guard := .all [
  a.applies source,
  .fact "Das Gut ist dem Spediteur zur Versendung übergeben worden" a.handedForShipping [source],
  .any [.check "Das Gut gehört dem Versender" (a.goodsOwner == .shipper),
    .all [.check "Das Gut gehört einem Dritten" (a.goodsOwner == .third),
      .fact "Der Dritte hat der Versendung zugestimmt" a.thirdConsented [source]]]]

def Order.possession (a : Order) : Guard := .any [
  .fact "Der Spediteur hat das Gut in seinem Besitz" a.inPossession [pledgeRulesSource],
  .all [.fact "Das Gut ist abgeliefert worden" a.delivered [pledgeRulesSource],
    .fact "Der Spediteur hat das Pfandrecht binnen drei Tagen gerichtlich geltend gemacht" a.suedWithinThreeDays [pledgeRulesSource],
    .fact "Das Gut ist noch im Besitz des Empfängers" a.recipientHolds [pledgeRulesSource]]]

def Order.pledgeContract (a : Order) : Guard := .all [
  a.pledgedGoods pledgeContractSource, .check "Die Forderung folgt aus diesem Speditionsvertrag" (a.claim == .thisContract),
  a.possession]

def Order.pledgeOther (a : Order) : Guard := .all [
  a.pledgedGoods pledgeOtherSource, .check "Das Gut gehört dem Versender" (a.goodsOwner == .shipper),
  .check "Die Forderung ist unbestritten und folgt aus einem anderen Vertrag mit dem Versender" (a.claim == .otherUndisputed),
  a.possession]

def Order.pledge (a : Order) : Guard := .any [a.pledgeContract, a.pledgeOther]

def Order.pledgeEnded (a : Order) : Guard := .all [
  a.pledgedGoods pledgeRulesSource, .deny a.possession]

def Order.papers (a : Order) : Guard := .all [a.pledge, a.applies pledgeRulesSource]

def Order.threatToRecipient (a : Order) : Guard := .all [
  a.pledge, .fact "Der verfügungsberechtigte Empfänger ist zu ermitteln und nimmt das Gut an" a.recipientDeterminable
    [pledgeRulesSource]]

def Order.threatToShipper (a : Order) : Guard := .all [
  a.pledge, .deny (.fact "Der verfügungsberechtigte Empfänger ist zu ermitteln und nimmt das Gut an" a.recipientDeterminable
    [pledgeRulesSource])]

def Order.successor (a : Order) : Guard := .all [
  a.applies successorSource,
  .fact "Der Spediteur wirkt neben dem Frachtführer an der Beförderung mit und hat die Ablieferung zu bewirken" a.alsoDelivers
    [successorSource]]

def Order.transfer (a : Order) : Guard := .all [
  a.applies transferSource, .check "Der Vorgänger ist Frachtführer oder Spediteur" (a.predecessor != .other),
  .fact "Der nachfolgende Spediteur hat den Vorgänger befriedigt" a.paidBySuccessor [transferSource]]

/-! ### § 466 -/

def Order.deviationNeedsNegotiation (a : Order) : Guard := .all [
  a.applies negotiationSource,
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [negotiationSource],
  .deny (.fact "Der Speditionsvertrag betrifft Briefe oder briefähnliche Sendungen" a.letters [negotiationSource])]

def Order.deviationVoid (a : Order) : Guard := .all [
  a.deviationNeedsNegotiation,
  .deny (.fact "Die Abweichung ist im Einzelnen ausgehandelt" a.negotiated [negotiationSource])]

def Order.consumerBar (a : Order) : Guard := .all [
  a.applies consumerBarSource,
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [consumerBarSource],
  .fact "Der Versender ist Verbraucher" a.consumer [consumerBarSource],
  .fact "Die Abweichung geht zu Lasten des Versenders" a.toDetriment [consumerBarSource],
  .deny (.fact "Der Speditionsvertrag betrifft Briefe oder briefähnliche Sendungen" a.letters [consumerBarSource])]

def Order.deviationEffective (a : Order) : Guard := .all [
  a.applies negotiationSource,
  .fact "Die Vereinbarung weicht von den Haftungsvorschriften ab" a.deviates [negotiationSource],
  .any [.fact "Der Speditionsvertrag betrifft Briefe oder briefähnliche Sendungen" a.letters [negotiationSource],
    .fact "Die Abweichung ist im Einzelnen ausgehandelt" a.negotiated [negotiationSource]],
  .deny (a.consumerBar)]

/-- Betrag zwischen 2 und 40 Rechnungseinheiten (in Hundertsteln). -/
def Order.inRange (a : Order) : Bool := 200 ≤ a.capHundredths && a.capHundredths ≤ 4000

def Order.standardCap (a : Order) : Guard := .all [
  a.applies standardCapSource,
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [standardCapSource],
  .any [.all [.check "Der Betrag liegt zwischen 2 und 40 Rechnungseinheiten" a.inRange,
      .fact "Der Verwender hat in geeigneter Weise auf den abweichenden Betrag hingewiesen" a.notice [standardCapSource]],
    .check "Der Betrag ist für den Verwender ungünstiger als 8,33 Rechnungseinheiten je Kilogramm" (a.capHundredths > 833)],
  .deny (.all [.fact "Der Versender ist Verbraucher" a.consumer [standardCapSource],
    .check "Der Betrag liegt unter 8,33 Rechnungseinheiten je Kilogramm" (a.capHundredths < 833),
    .deny (.fact "Der Speditionsvertrag betrifft Briefe oder briefähnliche Sendungen" a.letters [standardCapSource])])]

def Order.standardCapInvalid (a : Order) : Guard := .all [
  a.applies standardCapSource,
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [standardCapSource],
  .deny a.standardCap]

def Order.shipperLimit (a : Order) : Guard := .all [
  a.applies shipperLimitSource,
  .fact "Die Entschädigung des Versenders wird durch vorformulierte Vertragsbedingungen der Höhe nach beschränkt" a.limitsShipper
    [shipperLimitSource],
  .fact "Die Begrenzung steht in vorformulierten Vertragsbedingungen" a.standardTerms [shipperLimitSource]]

def Order.carrierDeviationValid (a : Order) : Guard := .all [
  a.applies carrierRuleDeviationSource,
  .fact "Die Vereinbarung weicht von der Frachtführerstellung ab" a.deviatesCarrierRules [carrierRuleDeviationSource],
  .fact "Die in Bezug genommenen Frachtvorschriften lassen die Abweichung zu" a.freightLawAllows [carrierRuleDeviationSource]]

def Order.carrierDeviationInvalid (a : Order) : Guard := .all [
  a.applies carrierRuleDeviationSource,
  .fact "Die Vereinbarung weicht von der Frachtführerstellung ab" a.deviatesCarrierRules [carrierRuleDeviationSource],
  .deny (.fact "Die in Bezug genommenen Frachtvorschriften lassen die Abweichung zu" a.freightLawAllows [carrierRuleDeviationSource])]

def Order.foreignLawStillApplies (a : Order) : Guard := .all [
  a.applies foreignLawSource,
  .fact "Der Speditionsvertrag unterliegt ausländischem Recht" a.foreignLaw [foreignLawSource],
  .fact "Der Ort der Übernahme liegt im Inland" a.pickupDomestic [foreignLawSource],
  .fact "Der Ort der Ablieferung liegt im Inland" a.deliveryDomestic [foreignLawSource]]

/-! ### § 463 -/

/-- Verjährung: § 439 gilt entsprechend; die Fristen selbst werden nicht nachgebildet. -/
def Order.limitation (a : Order) : Guard := a.applies limitationSource

def Order.findings (a : Order) : List (Branch String) :=
  let b := branch a.forwarder a.atTime.tick?
  [b "duty" [dutySource] "Der Spediteur muss die Versendung des Gutes besorgen" a.duty,
   b "payment" [paymentSource] "Der Versender muss die vereinbarte Vergütung zahlen" a.payment,
   b "scope" [scopeSource] "Die Vorschriften des Abschnitts gelten" (a.applies scopeSource),
   b "supplement" [supplementSource] "Die Vorschriften des Ersten Abschnitts des Vierten Buches gelten ergänzend, nicht aber die §§ 348 bis 350"
     a.supplement,
   b "organisation" [organisationSource] "Der Spediteur schuldet die Organisation der Beförderung" a.organisation,
   b "perform-services" [otherServicesSource] "Der Spediteur muss die vereinbarten sonstigen Leistungen ausführen" a.performServices,
   b "contract-services-only" [contractOnlySource] "Der Spediteur schuldet nur den Abschluss der Verträge über die sonstigen Leistungen"
     a.contractServicesOnly,
   b "own-name" [ownNameSource] "Der Spediteur schließt die Verträge im eigenen Namen" a.ownName,
   b "shipper-name" [shipperNameSource] "Der Spediteur schließt die Verträge im Namen des Versenders" a.shipperName,
   b "interest" [interestSource] "Der Spediteur muss das Interesse des Versenders wahrnehmen und Weisungen befolgen" a.interest,
   b "instruction-breach" [interestSource] "Der Spediteur hat eine Weisung des Versenders nicht befolgt" a.instructionBreach,
   b "packaging" [packagingSource] "Der Versender muss das Gut verpacken, kennzeichnen und Urkunden und Auskünfte liefern" a.packagingDuty,
   b "danger" [dangerSource] "Der Versender muss die Gefahr rechtzeitig in Textform mitteilen" a.dangerDuty,
   b "cause-packaging" [causeNr1Source] "Ersatzpflicht des Versenders wegen ungenügender Verpackung oder Kennzeichnung" a.causeNr1,
   b "cause-danger" [causeNr2Source] "Ersatzpflicht des Versenders wegen unterlassener Mitteilung der Gefährlichkeit" a.causeNr2,
   b "cause-documents" [causeNr3Source] "Ersatzpflicht des Versenders wegen fehlender oder unrichtiger Urkunden oder Auskünfte" a.causeNr3,
   b "reimbursement" [reimburseSource] "Der Versender ersetzt Schäden und Aufwendungen ohne Rücksicht auf Verschulden" a.reimbursement,
   b "reimbursement-contribution" [contributionSource] "Der Ersatz richtet sich nach dem Beitrag des Spediteurs zum Schaden" a.contribution,
   b "reimbursement-consumer" [consumerSource] "Der Verbraucher ersetzt Schäden und Aufwendungen, weil ihn ein Verschulden trifft"
     a.consumerReimbursement,
   b "due" [dueSource] "Die Vergütung ist fällig" a.due,
   b "claim-blocked" [assertSource] "Der Versender kann die Forderung vor der Abtretung nicht geltend machen" a.blockedClaim,
   b "claim-assigned" [assertSource] "Der Versender kann die abgetretene Forderung geltend machen" a.mayAssert,
   b "claim-deemed-transferred" [creditorsSource] "Die Forderung gilt gegenüber den Gläubigern des Spediteurs als auf den Versender übertragen"
     a.deemedTransferred,
   b "self-entry-right" [selfEntryRightSource] "Der Spediteur darf die Beförderung durch Selbsteintritt ausführen" a.selfEntryRight,
   b "self-entry-carrier" [selfEntryCarrierSource] "Der Spediteur hat hinsichtlich der Beförderung die Rechte und Pflichten eines Frachtführers"
     (a.selfEntryCarrier selfEntryCarrierSource),
   b "self-entry-freight" [selfEntryFreightSource] "Der Spediteur kann neben der Vergütung die gewöhnliche Fracht verlangen"
     (a.selfEntryCarrier selfEntryFreightSource),
   b "fixed-carrier" [fixedCarrierSource] "Der Spediteur zu festen Kosten hat die Rechte und Pflichten eines Frachtführers"
     (a.fixedCarrier fixedCarrierSource),
   b "fixed-expenses" [fixedExpensesSource] "Aufwendungsersatz ist üblich und kann verlangt werden" a.fixedExpenses,
   b "fixed-no-expenses" [fixedExpensesSource] "Aufwendungsersatz besteht bei fester Vergütung nicht, weil er nicht üblich ist"
     a.fixedNoExpenses,
   b "consolidation-right" [consolidationRightSource] "Der Spediteur darf die Versendung in Sammelladung bewirken" a.consolidationRight,
   b "consolidation-carrier" [consolidationCarrierSource] "Der Spediteur hat hinsichtlich der Sammelladung die Rechte und Pflichten eines Frachtführers"
     (a.consolidation consolidationCarrierSource),
   b "consolidation-fee" [consolidationFeeSource] "Der Spediteur kann eine angemessene Vergütung bis zur gewöhnlichen Fracht verlangen"
     (a.consolidation consolidationFeeSource),
   b "custody-liability" [custodySource] "Der Spediteur haftet für Verlust oder Beschädigung des Gutes in seiner Obhut" a.custodyLiable,
   b "custody-exempt" [carrierRulesSource] "Der Spediteur ist von der Haftung befreit (§ 426 entsprechend)" a.exempt,
   b "custody-capped" [carrierRulesSource] "Die Entschädigung ist auf 8,33 Rechnungseinheiten je Kilogramm begrenzt" a.cap,
   b "custody-cap-lifted" [carrierRulesSource] "Die Haftungsbegrenzung entfällt (§ 435 entsprechend)" a.capLifted,
   b "breach-liability" [breachSource] "Der Spediteur haftet für den Schaden aus der Pflichtverletzung" a.breachLiable,
   b "breach-released" [careSource] "Der Spediteur ist von der Haftung für die Pflichtverletzung befreit" a.released,
   b "apportioned" [apportionSource] "Verpflichtung und Umfang des Ersatzes richten sich nach dem Beitrag des Versenders oder des Gutes" a.apportioned,
   b "staff" [staffSource] "Der Spediteur muss das Handeln seiner Leute wie eigenes vertreten" a.staff,
   b "auxiliary" [auxiliarySource] "Der Spediteur muss das Handeln der eingesetzten Person wie eigenes vertreten" a.auxiliaryPerson,
   b "pledge-contract" [pledgeContractSource] "Der Spediteur hat ein Pfandrecht für Forderungen aus dem Speditionsvertrag" a.pledgeContract,
   b "pledge-other" [pledgeOtherSource] "Der Spediteur hat ein Pfandrecht für unbestrittene Forderungen aus anderen Verträgen" a.pledgeOther,
   b "pledge-ended" [pledgeRulesSource] "Das Pfandrecht besteht nicht mehr, weil der Besitz fehlt" a.pledgeEnded,
   b "pledge-papers" [pledgeRulesSource] "Das Pfandrecht erstreckt sich auf die Begleitpapiere" a.papers,
   b "pledge-threat-recipient" [pledgeRulesSource] "Androhung und Benachrichtigung ergehen an den Empfänger" a.threatToRecipient,
   b "pledge-threat-shipper" [pledgeRulesSource] "Androhung und Benachrichtigung ergehen an den Versender" a.threatToShipper,
   b "limitation" [limitationSource] "Für die Verjährung der Ansprüche gilt § 439 entsprechend" a.limitation,
   b "successor" [successorSource] "Der Spediteur übt die Rechte der vorhergehenden Frachtführer aus (§ 441 Absatz 1 entsprechend)" a.successor,
   b "transfer" [transferSource] "Forderung und Pfandrecht des Vorgängers gehen auf den nachfolgenden Spediteur über" a.transfer,
   b "deviation-needs-negotiation" [negotiationSource] "Abweichung nur durch im Einzelnen ausgehandelte Vereinbarung" a.deviationNeedsNegotiation,
   b "deviation-void" [negotiationSource] "Die Abweichung ist unwirksam" a.deviationVoid,
   b "deviation-effective" [negotiationSource] "Die Abweichung ist wirksam" a.deviationEffective,
   b "standard-cap" [standardCapSource] "Der Höchstbetrag in vorformulierten Bedingungen ist wirksam" a.standardCap,
   b "standard-cap-invalid" [standardCapSource] "Der Höchstbetrag in vorformulierten Bedingungen ist unwirksam" a.standardCapInvalid,
   b "shipper-limit" [shipperLimitSource] "Die Entschädigung des Versenders kann der Höhe nach beschränkt werden" a.shipperLimit,
   b "carrier-deviation-valid" [carrierRuleDeviationSource] "Die Abweichung von der Frachtführerstellung ist wirksam" a.carrierDeviationValid,
   b "carrier-deviation-invalid" [carrierRuleDeviationSource] "Die Abweichung von der Frachtführerstellung ist unwirksam"
     a.carrierDeviationInvalid,
   b "consumer-bar" [consumerBarSource] "Zum Nachteil des Verbrauchers kann nicht abgewichen werden" a.consumerBar,
   b "foreign-law" [foreignLawSource] "Die Absätze 1 bis 4 gelten trotz ausländischen Rechts" a.foreignLawStillApplies]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

/-- Regelfall: gewerblicher Spediteur, Gut in der Obhut, Selbsteintritt, feste Kosten und Sammelladung zugleich geprüft. -/
def base : Order :=
  { forwarder := "Spedition Nordlicht", atTime := evaluation, shipmentContract := .yes, feeAgreed := .yes, commercial := .yes,
    merchantSetupNeeded := .no, registeredUnderSec2 := .no, otherServicesAgreed := .yes, contractOnly := .no,
    actsInName := .own, authorized := .yes, instructionGiven := .yes, instructionFollowed := .no, packagingNeeded := .yes,
    packagingInsufficient := .yes, dangerous := .yes, noticeGiven := .no, docsDefective := .yes, consumer := .no,
    shipperFault := .yes, forwarderLoss := 100000, forwarderContributed := .no, handedOver := .yes,
    ownNameForShipper := .yes, assigned := .no, againstCreditors := .yes, selfEntry := .yes, fixedPrice := .yes,
    priceIncludesTransport := .yes, expensesCustomary := .yes, ownAccountContract := .yes, otherShippersGoods := .yes,
    fee := 30000, ordinaryFreight := 45000, appropriateFee := 52000, expenses := 8000, inCustody := .yes,
    lossOrDamage := .yes, unavoidable := .no, qualifiedFault := .no, wholeKg := 500, devaluedKg := 200,
    wholeDevalued := true, szrCents := 125, damage := 800000, breachOf454 := .yes, careful := .no, contributed := .no,
    helper := .staff, inDuties := .yes, usedForArranging := .yes, handedForShipping := .yes, goodsOwner := .shipper,
    thirdConsented := .unknown, claim := .thisContract, inPossession := .yes, delivered := .no, suedWithinThreeDays := .no,
    recipientHolds := .no, recipientDeterminable := .yes, alsoDelivers := .yes, predecessor := .carrier,
    paidBySuccessor := .yes, deviates := .yes, negotiated := .yes, letters := .no, standardTerms := .no,
    capHundredths := 833, notice := .no, limitsShipper := .no, deviatesCarrierRules := .yes, freightLawAllows := .yes,
    toDetriment := .yes, foreignLaw := .no, pickupDomestic := .yes, deliveryDomestic := .yes, pinnedVersionApplies := .yes }

/-! #### Beispiele -/

def notCommercial : Order := { base with commercial := .no }
def merchantSetup : Order := { base with merchantSetupNeeded := .yes }
def contractOnlyCase : Order := { base with contractOnly := .yes }
def inShipperName : Order := { base with actsInName := .shipper }
def unauthorisedShipperName : Order := { base with actsInName := .shipper, authorized := .no }
def instructionFollowed : Order := { base with instructionFollowed := .yes }
def consumerNoFault : Order := { base with consumer := .yes, shipperFault := .no }
def consumerFault : Order := { base with consumer := .yes, shipperFault := .yes }
def noCause : Order := { base with packagingInsufficient := .no, noticeGiven := .yes, docsDefective := .no }
def forwarderShare : Order := { base with forwarderContributed := .yes, forwarderContributionPct := 25 }
def assignedNotDue : Order := { base with assigned := .yes, handedOver := .no }
def plainForwarder : Order :=
  { base with selfEntry := .no, fixedPrice := .no, ownAccountContract := .no, otherShippersGoods := .no }
def fixedNotCustomary : Order := { base with expensesCustomary := .no }
def fixedWithoutTransport : Order := { base with priceIncludesTransport := .no }
def consolidationBelow : Order := { base with appropriateFee := 40000 }
def outsideCustody : Order := { base with inCustody := .no, lossOrDamage := .no }
def outsideCareful : Order := { outsideCustody with careful := .yes }
def unavoidableCase : Order := { base with unavoidable := .yes }
def qualified : Order := { base with qualifiedFault := .yes }
def partDevalued : Order := { base with wholeDevalued := false }
def contributedCase : Order := { base with contributed := .yes, contributionPct := 30, damage := 400000 }
def staffOutside : Order := { base with inDuties := .no }
def auxiliaryCase : Order := { base with helper := .auxiliary }
def strangerCase : Order := { base with helper := .stranger, usedForArranging := .no }
def pledgeSued : Order :=
  { base with inPossession := .no, delivered := .yes, suedWithinThreeDays := .yes, recipientHolds := .yes, recipientDeterminable := .no }
def pledgeLost : Order :=
  { base with inPossession := .no, delivered := .yes, suedWithinThreeDays := .no, recipientHolds := .no }
def thirdConsent : Order := { base with goodsOwner := .third, thirdConsented := .yes }
def thirdNoConsent : Order := { base with goodsOwner := .third, thirdConsented := .no }
def otherUndisputed : Order := { base with claim := .otherUndisputed }
def otherDisputed : Order := { base with claim := .otherDisputed }
def thirdOtherUndisputed : Order :=
  { base with goodsOwner := .third, thirdConsented := .yes, claim := .otherUndisputed }
def notDelivering : Order := { base with alsoDelivers := .no, predecessor := .other, paidBySuccessor := .no }
def unnegotiated : Order := { base with negotiated := .no }
def consumerDeviation : Order := { base with consumer := .yes, toDetriment := .yes }
def letterDeviation : Order := { base with letters := .yes, negotiated := .no }
def standardCap5 : Order := { base with standardTerms := .yes, capHundredths := 500, notice := .yes, negotiated := .no }
def standardCapNoNotice : Order := { standardCap5 with notice := .no }
def standardCapHigher : Order := { base with standardTerms := .yes, capHundredths := 1000, notice := .no, negotiated := .no }
def standardCapConsumer : Order := { standardCap5 with consumer := .yes }
def shipperLimited : Order := { base with standardTerms := .yes, limitsShipper := .yes }
def freightLawForbids : Order := { base with freightLawAllows := .no }
def foreignDomestic : Order := { base with foreignLaw := .yes }
def foreignAbroad : Order := { foreignDomestic with deliveryDomestic := .no }

theorem agreement_scope_services_names_and_instructions_follow_the_facts :
    base.duty.established ∧ base.payment.established ∧ (base.applies scopeSource).established ∧
    (notCommercial.applies scopeSource).established = false ∧ notCommercial.organisation.established = false ∧
    base.supplement.established ∧ merchantSetup.supplement.established = false ∧
    notCommercial.supplement.established = false ∧
    base.organisation.established ∧ base.performServices.established ∧ contractOnlyCase.performServices.established = false ∧
    contractOnlyCase.contractServicesOnly.established ∧ base.contractServicesOnly.established = false ∧
    base.ownName.established ∧ base.shipperName.established = false ∧ inShipperName.ownName.established = false ∧
    inShipperName.shipperName.established ∧ unauthorisedShipperName.shipperName.established = false ∧
    base.interest.established ∧ base.instructionBreach.established ∧ instructionFollowed.instructionBreach.established = false := by
  decide +kernel

theorem limitation_follows_section_439_only_for_a_commercial_forwarding_contract :
    base.limitation.established ∧ notCommercial.limitation.established = false := by
  decide +kernel

theorem shipper_reimburses_without_fault_a_consumer_only_with_fault_and_the_forwarder_share_is_deducted :
    base.packagingDuty.established ∧ base.dangerDuty.established ∧ base.dangerOmitted.established ∧
    noCause.dangerOmitted.established = false ∧ base.causeNr1.established ∧ base.causeNr2.established ∧
    base.causeNr3.established ∧ noCause.cause.established = false ∧ base.reimbursement.established ∧
    consumerNoFault.reimbursement.established = false ∧ consumerNoFault.consumerReimbursement.established = false ∧
    consumerFault.consumerReimbursement.established ∧ noCause.reimbursement.established = false ∧
    base.shipperOwes = 100000 ∧ forwarderShare.shipperOwes = 75000 ∧ consumerNoFault.shipperOwes = 0 ∧
    consumerFault.shipperOwes = 100000 ∧ noCause.shipperOwes = 0 ∧ base.contribution.established = false ∧
    forwarderShare.contribution.established ∧ base.due.established ∧ assignedNotDue.due.established = false ∧
    base.blockedClaim.established ∧ base.mayAssert.established = false ∧ assignedNotDue.mayAssert.established ∧
    assignedNotDue.blockedClaim.established = false ∧ base.deemedTransferred.established := by
  decide +kernel

theorem self_entry_fixed_costs_and_consolidation_give_the_carrier_position_with_their_amounts :
    base.selfEntryRight.established ∧ (base.selfEntryCarrier selfEntryCarrierSource).established ∧
    (plainForwarder.selfEntryCarrier selfEntryCarrierSource).established = false ∧
    base.claimWithSelfEntry = 75000 ∧ plainForwarder.claimWithSelfEntry = 30000 ∧
    (base.fixedCarrier fixedCarrierSource).established ∧ (fixedWithoutTransport.fixedCarrier fixedCarrierSource).established = false ∧
    base.fixedExpenses.established ∧ fixedNotCustomary.fixedNoExpenses.established ∧
    fixedNotCustomary.fixedExpenses.established = false ∧ base.expensesClaim = 8000 ∧ fixedNotCustomary.expensesClaim = 0 ∧
    fixedWithoutTransport.expensesClaim = 8000 ∧ base.consolidationRight.established ∧
    (base.consolidation consolidationCarrierSource).established ∧
    (plainForwarder.consolidation consolidationCarrierSource).established = false ∧
    base.consolidationFee = 45000 ∧ consolidationBelow.consolidationFee = 40000 ∧ plainForwarder.consolidationFee = 30000 := by
  decide +kernel

theorem custody_liability_is_capped_at_833_units_per_kilogram_unless_exempt_or_qualified :
    base.baseKg = 500 ∧ base.capSzrHundredths = 416500 ∧ base.capCents = 520625 ∧ partDevalued.baseKg = 200 ∧
    partDevalued.capCents = 208250 ∧ base.custodyLiable.established ∧ base.cap.established ∧
    base.exempt.established = false ∧ unavoidableCase.exempt.established ∧ unavoidableCase.custodyLiable.established = false ∧
    unavoidableCase.cap.established = false ∧ qualified.capLifted.established ∧ qualified.cap.established = false ∧
    base.compensation = 520625 ∧ partDevalued.compensation = 208250 ∧ qualified.compensation = 800000 ∧
    unavoidableCase.compensation = 0 ∧ contributedCase.apportioned.established ∧ contributedCase.shareOfDamage = 280000 ∧
    contributedCase.compensation = 280000 ∧ base.apportioned.established = false ∧
    ({ base with szrCents := 0 } : Order).capCents = 0 := by
  decide +kernel

theorem other_damage_staff_helpers_the_pledge_and_the_successor_follow_the_facts :
    outsideCustody.notCustodyDamage.established ∧ base.notCustodyDamage.established = false ∧
    outsideCustody.breachLiable.established ∧ base.breachLiable.established = false ∧
    outsideCareful.breachLiable.established = false ∧ outsideCareful.released.established ∧
    outsideCustody.compensation = 800000 ∧ outsideCareful.compensation = 0 ∧ outsideCustody.custodyLiable.established = false ∧
    base.staff.established ∧ staffOutside.staff.established = false ∧ auxiliaryCase.auxiliaryPerson.established ∧
    strangerCase.auxiliaryPerson.established = false ∧ strangerCase.staff.established = false ∧
    base.pledgeContract.established ∧ base.pledgeOther.established = false ∧ otherUndisputed.pledgeOther.established ∧
    otherUndisputed.pledgeContract.established = false ∧ otherDisputed.pledge.established = false ∧
    thirdConsent.pledgeContract.established ∧ thirdNoConsent.pledge.established = false ∧
    thirdOtherUndisputed.pledge.established = false ∧ pledgeSued.pledge.established ∧ pledgeSued.pledgeEnded.established = false ∧
    pledgeLost.pledge.established = false ∧ pledgeLost.pledgeEnded.established ∧ base.papers.established ∧
    base.threatToRecipient.established ∧ pledgeSued.threatToShipper.established ∧ pledgeSued.threatToRecipient.established = false ∧
    base.successor.established ∧ base.transfer.established ∧ notDelivering.successor.established = false ∧
    notDelivering.transfer.established = false := by
  decide +kernel

theorem deviations_need_negotiation_standard_terms_are_bounded_and_consumers_are_protected :
    base.deviationNeedsNegotiation.established ∧ base.deviationVoid.established = false ∧ base.deviationEffective.established ∧
    unnegotiated.deviationVoid.established ∧ unnegotiated.deviationEffective.established = false ∧
    letterDeviation.deviationNeedsNegotiation.established = false ∧ letterDeviation.deviationEffective.established ∧
    consumerDeviation.consumerBar.established ∧ consumerDeviation.deviationEffective.established = false ∧
    base.consumerBar.established = false ∧ standardCap5.inRange = true ∧ standardCap5.standardCap.established ∧
    standardCapNoNotice.standardCap.established = false ∧ standardCapNoNotice.standardCapInvalid.established ∧
    standardCapHigher.standardCap.established ∧ standardCapConsumer.standardCap.established = false ∧
    standardCapConsumer.standardCapInvalid.established ∧ base.standardCap.established = false ∧
    shipperLimited.shipperLimit.established ∧ base.shipperLimit.established = false ∧ base.carrierDeviationValid.established ∧
    freightLawForbids.carrierDeviationInvalid.established ∧ freightLawForbids.carrierDeviationValid.established = false ∧
    foreignDomestic.foreignLawStillApplies.established ∧ foreignAbroad.foreignLawStillApplies.established = false ∧
    base.foreignLawStillApplies.established = false := by
  decide +kernel

private def fwCase (id description : String) (a : Order) : PackageCase :=
  ⟨"hgb-forwarding-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Beträge sind Cent, Gewichte ganze Kilogramm, die Rechnungseinheit ist als Cent je Sonderziehungsrecht eingegeben. Gewerblichkeit, Vertrag, Obhut, Vorsatz, Zustimmung und Aushandeln werden als Belege eingegeben."]⟩

def cases : List PackageCase := [
  fwCase "regular" "Ein gewerblicher Spediteur besorgt eine Versendung; Selbsteintritt, feste Kosten, Sammelladung und Obhutsschaden liegen vor." base,
  fwCase "not-commercial" "Die Besorgung gehört nicht zu einem gewerblichen Unternehmen." notCommercial,
  fwCase "small-business" "Das Unternehmen ist kaufmännisch eingerichtet und im Handelsregister; ergänzende Vorschriften scheiden aus." merchantSetup,
  fwCase "contract-only" "Der Spediteur schuldet nach der Vereinbarung nur den Abschluss der Verträge über die Versicherung." contractOnlyCase,
  fwCase "shipper-name" "Der bevollmächtigte Spediteur schließt im Namen des Versenders." inShipperName,
  fwCase "shipper-name-unauthorised" "Der Spediteur tritt im Namen des Versenders auf, ohne bevollmächtigt zu sein." unauthorisedShipperName,
  fwCase "instruction-followed" "Der Spediteur befolgt die Weisung des Versenders." instructionFollowed,
  fwCase "consumer-no-fault" "Ein Verbraucher versendet ohne Verschulden; der Schaden beruht auf ungenügender Verpackung." consumerNoFault,
  fwCase "consumer-fault" "Ein Verbraucher versendet mit Verschulden." consumerFault,
  fwCase "no-cause" "Verpackung, Gefahrmitteilung und Urkunden sind in Ordnung." noCause,
  fwCase "forwarder-share" "Der Spediteur hat zu einem Viertel zum Schaden beigetragen." forwarderShare,
  fwCase "claims-assigned" "Die Forderung ist abgetreten; das Gut ist noch nicht an den Frachtführer übergeben." assignedNotDue,
  fwCase "plain-forwarder" "Der Spediteur besorgt nur und befördert weder selbst noch für feste Kosten noch in Sammelladung." plainForwarder,
  fwCase "fixed-not-customary" "Fester Betrag mit Beförderung; Aufwendungsersatz ist nicht üblich." fixedNotCustomary,
  fwCase "fixed-without-transport" "Fester Betrag, der die Beförderung nicht einschließt." fixedWithoutTransport,
  fwCase "consolidation-below-freight" "Die angemessene Sammelladungsvergütung liegt unter der gewöhnlichen Fracht." consolidationBelow,
  fwCase "outside-custody" "Der Spediteur verletzt eine Pflicht aus § 454; das Gut ist nicht in seiner Obhut beschädigt worden." outsideCustody,
  fwCase "outside-custody-careful" "Der Schaden war auch bei der Sorgfalt eines ordentlichen Kaufmanns nicht abzuwenden." outsideCareful,
  fwCase "unavoidable" "Der Schaden in der Obhut beruht auf unvermeidbaren Umständen." unavoidableCase,
  fwCase "qualified-fault" "Der Schaden beruht auf bewusst leichtfertigem Verhalten des Spediteurs." qualified,
  fwCase "part-devalued" "Nur ein Teil der Sendung ist entwertet." partDevalued,
  fwCase "shipper-contribution" "Der Versender hat zu 30 Prozent zum Schaden beigetragen." contributedCase,
  fwCase "staff-outside-duties" "Ein Mitarbeiter handelt außerhalb seiner Verrichtungen." staffOutside,
  fwCase "auxiliary" "Der Spediteur bedient sich einer anderen Person zur Besorgung." auxiliaryCase,
  fwCase "stranger" "Ein Unbeteiligter handelt." strangerCase,
  fwCase "pledge-sued" "Das Gut ist abgeliefert, der Spediteur hat binnen drei Tagen geklagt, der Empfänger hat das Gut noch." pledgeSued,
  fwCase "pledge-lost" "Das Gut ist abgeliefert und nicht rechtzeitig eingeklagt." pledgeLost,
  fwCase "pledge-third-consent" "Das Gut gehört einem zustimmenden Dritten." thirdConsent,
  fwCase "pledge-third-no-consent" "Das Gut gehört einem nicht zustimmenden Dritten." thirdNoConsent,
  fwCase "pledge-other-undisputed" "Eine unbestrittene Forderung aus einem anderen Speditionsvertrag mit dem Versender." otherUndisputed,
  fwCase "pledge-other-disputed" "Eine bestrittene Forderung aus einem anderen Vertrag." otherDisputed,
  fwCase "pledge-third-other-claim" "Forderung aus anderem Vertrag, Gut gehört einem Dritten." thirdOtherUndisputed,
  fwCase "successor-absent" "Der Spediteur liefert nicht ab und befriedigt niemanden." notDelivering,
  fwCase "deviation-unnegotiated" "Eine Haftungsabrede ist nicht im Einzelnen ausgehandelt." unnegotiated,
  fwCase "consumer-deviation" "Eine ausgehandelte Abrede belastet den Verbraucher." consumerDeviation,
  fwCase "letters" "Der Vertrag betrifft Briefe." letterDeviation,
  fwCase "standard-cap-5" "Allgemeine Bedingungen setzen 5 Rechnungseinheiten je Kilogramm an; ein Hinweis liegt vor." standardCap5,
  fwCase "standard-cap-no-notice" "Wie zuvor, aber ohne Hinweis." standardCapNoNotice,
  fwCase "standard-cap-higher" "Allgemeine Bedingungen setzen 10 Rechnungseinheiten je Kilogramm an." standardCapHigher,
  fwCase "standard-cap-consumer" "Allgemeine Bedingungen gegenüber einem Verbraucher mit 5 Rechnungseinheiten." standardCapConsumer,
  fwCase "shipper-limited" "Allgemeine Bedingungen beschränken die Entschädigung des Versenders." shipperLimited,
  fwCase "freight-law-forbids" "Die Abweichung von der Frachtführerstellung lassen die Frachtvorschriften nicht zu." freightLawForbids,
  fwCase "foreign-law-domestic" "Ausländisches Recht, Übernahme und Ablieferung im Inland." foreignDomestic,
  fwCase "foreign-law-abroad" "Ausländisches Recht, Ablieferung im Ausland." foreignAbroad
]


end Examples


def package : Package :=
  ⟨"freight-forwarding", "Speditionsgeschäft nach §§ 453–466 HGB", Examples.cases⟩

end GermanLegalLean.HGB.FreightForwarding
