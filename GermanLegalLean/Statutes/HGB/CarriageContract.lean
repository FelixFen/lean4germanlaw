import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.CarriageContract

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 407
abbrev carrierSource := "hgb.407.1.1.carrier-carries-and-delivers"
abbrev freightSource := "hgb.407.2.1.sender-pays-agreed-freight"
abbrev appliesSource := "hgb.407.3.1.subsection-applies-to-commercial-carriage"
abbrev supplementSource := "hgb.407.3.2.first-section-applies-to-small-carriers"
-- § 408
abbrev waybillDemandSource := "hgb.408.1.1.carrier-may-demand-waybill-with-details"
abbrev originalsSource := "hgb.408.2.1.three-originals-signed-by-sender"
abbrev carrierSignSource := "hgb.408.2.2.sender-may-demand-carrier-signature"
abbrev facsimileSource := "hgb.408.2.3.printed-or-stamped-signature-suffices"
abbrev electronicSource := "hgb.408.3.1.electronic-waybill-equals-waybill"
-- § 409
abbrev proofSource := "hgb.409.1.1.signed-waybill-proves-contract-and-takeover"
abbrev conditionSource := "hgb.409.2.1.signed-waybill-presumes-good-condition-and-count"
abbrev reservationSource := "hgb.409.2.2.reasoned-reservation-removes-presumption"
abbrev weightSource := "hgb.409.3.1.checked-weight-or-content-is-presumed-correct"
abbrev checkDutySource := "hgb.409.3.2.carrier-must-check-on-demand"
abbrev checkCostSource := "hgb.409.3.3.carrier-recovers-cost-of-checking"
-- § 410
abbrev dangerNoticeSource := "hgb.410.1.1.sender-notifies-danger-in-text-form"
abbrev dangerMeasureSource := "hgb.410.2.nr1.carrier-may-unload-store-return-or-destroy"
abbrev dangerCostSource := "hgb.410.2.nr2.carrier-recovers-necessary-expenses"
-- § 411
abbrev packSource := "hgb.411.1.1.sender-packs-goods-protectively"
abbrev stowSource := "hgb.411.1.2.sender-stows-securely-in-load-unit"
abbrev markSource := "hgb.411.1.3.sender-marks-goods"
-- § 412
abbrev loadDutySource := "hgb.412.1.1.sender-loads-stows-secures-and-unloads"
abbrev safeLoadSource := "hgb.412.1.2.carrier-ensures-operationally-safe-loading"
abbrev noExtraPaySource := "hgb.412.2.1.no-extra-pay-for-loading-time"
abbrev standingSource := "hgb.412.3.1.demurrage-for-waiting-beyond-loading-time"
-- § 413
abbrev papersSource := "hgb.413.1.1.sender-provides-documents-and-information"
abbrev papersLiableSource := "hgb.413.2.1.carrier-responsible-for-documents"
abbrev papersCapSource := "hgb.413.2.2.document-liability-capped-at-goods-value"
-- § 414
abbrev strictSource := "hgb.414.1.1.sender-liable-without-fault"
abbrev contributionSource := "hgb.414.2.1.carrier-contribution-reduces-liability"
abbrev consumerSource := "hgb.414.3.1.consumer-liable-only-with-fault"
-- § 415
abbrev terminateSource := "hgb.415.1.1.sender-may-terminate-at-any-time"
abbrev actualSource := "hgb.415.2.1.nr1.freight-demurrage-expenses-less-savings"
abbrev fautSource := "hgb.415.2.1.nr2.one-third-dead-freight"
abbrev fautBarredSource := "hgb.415.2.2.1.no-dead-freight-if-carrier-risk"
abbrev actualBarredSource := "hgb.415.2.2.2.no-claim-if-carriage-is-of-no-interest"
abbrev loadedSource := "hgb.415.3.1.carrier-may-secure-or-demand-unloading"
abbrev tolerateSource := "hgb.415.3.2.unloading-tolerated-only-without-disadvantage"
abbrev carrierUnloadsSource := "hgb.415.3.3.carrier-unloads-at-own-cost-if-carrier-risk"
-- § 416
abbrev partStartSource := "hgb.416.1.1.sender-may-demand-start-with-loaded-part"
abbrev partFreightSource := "hgb.416.1.2.full-freight-less-substitute-freight"
abbrev partSecuritySource := "hgb.416.1.3.carrier-may-demand-security"
abbrev partRiskSource := "hgb.416.1.4.carrier-risk-limits-claim-to-carried-goods"
-- § 417
abbrev graceSource := "hgb.417.1.1.carrier-sets-grace-period"
abbrev graceTerminateSource := "hgb.417.2.1.carrier-terminates-after-grace-period"
abbrev gracePartialSource := "hgb.417.3.1.carrier-starts-with-loaded-part"
abbrev refusalSource := "hgb.417.4.1.rights-without-grace-period-on-refusal"
abbrev unreasonableSource := "hgb.417.4.2.termination-without-grace-period-if-unreasonable"
abbrev graceRiskSource := "hgb.417.5.1.no-rights-if-carrier-risk"
-- § 418
abbrev disposalSource := "hgb.418.1.1.sender-may-dispose-of-goods"
abbrev instructionKindSource := "hgb.418.1.2.stop-redirect-or-other-receiver"
abbrev followSource := "hgb.418.1.3.carrier-must-follow-only-without-disadvantage"
abbrev instructionCostSource := "hgb.418.1.4.expenses-remuneration-and-advance"
abbrev disposalEndsSource := "hgb.418.2.1.sender-right-ends-on-arrival"
abbrev receiverDisposalSource := "hgb.418.2.2.receiver-disposes-after-arrival"
abbrev receiverCostSource := "hgb.418.2.3.receiver-pays-extra-expenses"
abbrev thirdPartySource := "hgb.418.3.1.third-party-cannot-redesignate"
abbrev presentationSource := "hgb.418.4.1.dispose-only-against-sender-copy"
abbrev noticeSource := "hgb.418.5.1.carrier-notifies-refusal"
abbrev instructionLiabilitySource := "hgb.418.6.1.carrier-liable-for-execution-without-waybill"
-- § 419
abbrev seekSource := "hgb.419.1.1.carrier-seeks-instructions"
abbrev senderHolderSource := "hgb.419.1.2.sender-entitled-if-receiver-absent-or-refuses"
abbrev hindranceClaimSource := "hgb.419.1.3.claims-if-hindrance-outside-carrier-risk"
abbrev receiverThirdSource := "hgb.419.2.1.receiver-takes-senders-place"
abbrev bestMeasureSource := "hgb.419.3.1.carrier-takes-best-measures"
abbrev thirdKeepSource := "hgb.419.3.2.liable-only-for-careful-selection"
abbrev saleSource := "hgb.419.3.3.sale-of-perishable-or-uneconomic-goods"
abbrev destroySource := "hgb.419.3.4.unusable-goods-may-be-destroyed"
abbrev endsSource := "hgb.419.3.5.carriage-ends-on-unloading"
abbrev measureCostSource := "hgb.419.4.1.expenses-and-remuneration-unless-carrier-risk"
-- § 420
abbrev dueSource := "hgb.420.1.1.freight-due-on-delivery"
abbrev expensesSource := "hgb.420.1.2.necessary-expenses-on-top"
abbrev impossibleSource := "hgb.420.2.1.freight-lapses-if-carriage-impossible"
abbrev proportionalSource := "hgb.420.2.2.proportional-freight-on-premature-end"
abbrev retainedSource := "hgb.420.3.1.freight-kept-if-impossibility-in-sender-risk"
abbrev savingsSource := "hgb.420.3.2.savings-are-credited"
abbrev delaySource := "hgb.420.4.1.reasonable-remuneration-for-delay"
abbrev quantitySource := "hgb.420.5.1.waybill-quantity-presumed-correct"
abbrev quantityReservedSource := "hgb.420.5.2.presumption-despite-reservation-for-lack-of-means"
-- § 421
abbrev receiverRightSource := "hgb.421.1.1.receiver-demands-delivery"
abbrev receiverSuesSource := "hgb.421.1.2.receiver-sues-in-own-name"
abbrev receiverPaysSource := "hgb.421.2.1.receiver-pays-freight-shown-in-waybill"
abbrev receiverAgreedSource := "hgb.421.2.2.receiver-pays-agreed-freight-otherwise"
abbrev receiverStandingSource := "hgb.421.3.1.receiver-pays-demurrage-or-delay-remuneration"
abbrev receiverNoticeSource := "hgb.421.3.2.loading-demurrage-and-delay-need-notice"
abbrev senderStaysSource := "hgb.421.4.1.sender-stays-liable"
-- § 422
abbrev codFormSource := "hgb.422.1.1.cash-on-delivery-in-cash-or-equivalent"
abbrev codTransferSource := "hgb.422.2.1.proceeds-deemed-transferred-to-sender"
abbrev codLiabilitySource := "hgb.422.3.1.carrier-liable-if-delivered-without-collection"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

private def covers (xs ns : List Nat) : Bool := ns.all xs.contains

private def allDetails : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-! ### § 407: Frachtvertrag -/

inductive Transport where
  | land | inlandWater | air | sea
  deriving BEq, DecidableEq, Repr

structure Contract where
  subject : String
  atTime : Moment
  transport : Transport := .land
  carriesAndDelivers : Evidence := .unknown
  senderPays : Evidence := .unknown
  /-- Die Beförderung gehört zum Betrieb eines gewerblichen Unternehmens. -/
  commercialOperation : Evidence := .unknown
  /-- Das Unternehmen erfordert nach Art oder Umfang einen kaufmännisch eingerichteten Geschäftsbetrieb. -/
  merchantSetupRequired : Evidence := .unknown
  registeredUnderSection2 : Evidence := .unknown
  /-- Nummer der Vorschrift des Ersten Abschnitts des Vierten Buches, deren ergänzende Anwendung geprüft wird. -/
  firstSectionNorm : Nat := 346
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Contract.carrier (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierSource,
  .fact "Der Frachtführer hat sich verpflichtet, das Gut zum Bestimmungsort zu befördern und dort an den Empfänger abzuliefern" a.carriesAndDelivers [carrierSource]]

def Contract.freight (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies freightSource,
  .fact "Der Absender hat sich zur Zahlung der vereinbarten Fracht verpflichtet" a.senderPays [freightSource]]

def Contract.landAirWater (a : Contract) : Bool := a.transport != Transport.sea

def Contract.applies (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies appliesSource,
  .check "Das Gut wird zu Lande, auf Binnengewässern oder mit Luftfahrzeugen befördert" a.landAirWater,
  .fact "Die Beförderung gehört zum Betrieb eines gewerblichen Unternehmens" a.commercialOperation [appliesSource]]

/-- Die §§ 348 bis 350 sind ausgenommen. -/
def Contract.supplement (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies supplementSource,
  .check "Das Gut wird zu Lande, auf Binnengewässern oder mit Luftfahrzeugen befördert" a.landAirWater,
  .fact "Die Beförderung gehört zum Betrieb eines gewerblichen Unternehmens" a.commercialOperation [supplementSource],
  .deny (.fact "Das Unternehmen erfordert nach Art oder Umfang einen kaufmännisch eingerichteten Geschäftsbetrieb" a.merchantSetupRequired [supplementSource]),
  .deny (.fact "Die Firma ist nach § 2 in das Handelsregister eingetragen" a.registeredUnderSection2 [supplementSource]),
  .check "Die geprüfte Vorschrift liegt nicht in den §§ 348 bis 350" (a.firstSectionNorm < 348 || 350 < a.firstSectionNorm)]

def Contract.findings (a : Contract) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "carrier" [carrierSource] "Der Frachtführer schuldet Beförderung und Ablieferung" a.carrier,
   b "freight" [freightSource] "Der Absender schuldet die vereinbarte Fracht" a.freight,
   b "applies" [appliesSource] "Die Vorschriften des Frachtgeschäfts gelten" a.applies,
   b "supplement" [supplementSource] "Die Vorschriften des Ersten Abschnitts gelten ergänzend" a.supplement]

/-! ### § 408: Frachtbrief -/

inductive SignatureForm where
  | handwritten | printed | stamp | missing
  deriving BEq, DecidableEq, Repr

structure Waybill where
  subject : String
  atTime : Moment
  demanded : Evidence := .unknown
  /-- Nummern der Angaben aus Absatz 1 Satz 1, die der Frachtbrief enthält. -/
  details : List Nat := []
  originals : Nat := 3
  signedBySender : Evidence := .unknown
  signature : SignatureForm := .handwritten
  senderDemandsCarrierSignature : Evidence := .unknown
  electronic : Evidence := .unknown
  sameFunctions : Evidence := .unknown
  authentic : Evidence := .unknown
  integral : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Waybill.demand (a : Waybill) : Guard := .all [
  sc a.subject a.pinnedVersionApplies waybillDemandSource,
  .fact "Der Frachtführer verlangt die Ausstellung eines Frachtbriefs" a.demanded [waybillDemandSource],
  .check "Der Frachtbrief enthält die Angaben der Nummern 1 bis 12" (covers a.details allDetails)]

def Waybill.originalsSigned (a : Waybill) : Guard := .all [
  sc a.subject a.pinnedVersionApplies originalsSource,
  .check "Der Frachtbrief wird in drei Originalausfertigungen ausgestellt" (a.originals == 3),
  .fact "Der Absender hat die Ausfertigungen unterzeichnet" a.signedBySender [originalsSource],
  .check "Die Unterschrift liegt in einer zulässigen Form vor" (a.signature != SignatureForm.missing)]

def Waybill.carrierSign (a : Waybill) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierSignSource,
  .fact "Der Absender verlangt die Unterzeichnung auch durch den Frachtführer" a.senderDemandsCarrierSignature [carrierSignSource]]

def Waybill.facsimile (a : Waybill) : Guard := .all [
  sc a.subject a.pinnedVersionApplies facsimileSource,
  .fact "Der Absender hat die Ausfertigungen unterzeichnet" a.signedBySender [facsimileSource],
  .check "Die Unterschrift ist durch Druck oder Stempel nachgebildet" (a.signature == SignatureForm.printed || a.signature == SignatureForm.stamp)]

def Waybill.electronicBill (a : Waybill) : Guard := .all [
  sc a.subject a.pinnedVersionApplies electronicSource,
  .fact "Es liegt eine elektronische Aufzeichnung vor" a.electronic [electronicSource],
  .fact "Sie erfüllt dieselben Funktionen wie der Frachtbrief" a.sameFunctions [electronicSource],
  .fact "Die Authentizität ist gewahrt" a.authentic [electronicSource],
  .fact "Die Integrität ist gewahrt" a.integral [electronicSource]]

def Waybill.findings (a : Waybill) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "demand" [waybillDemandSource] "Der Frachtführer kann den Frachtbrief mit allen zwölf Angaben verlangen" a.demand,
   b "originals" [originalsSource] "Der Frachtbrief ist in drei unterzeichneten Originalausfertigungen ausgestellt" a.originalsSigned,
   b "carrier-sign" [carrierSignSource] "Der Frachtführer muss den Frachtbrief ebenfalls unterzeichnen" a.carrierSign,
   b "facsimile" [facsimileSource] "Die Nachbildung der Unterschrift durch Druck oder Stempel genügt" a.facsimile,
   b "electronic" [electronicSource] "Der elektronische Frachtbrief ist dem Frachtbrief gleichgestellt" a.electronicBill]

/-! ### § 409: Beweiskraft -/

structure Proof where
  subject : String
  atTime : Moment
  signedByBoth : Evidence := .unknown
  counterProof : Evidence := .unknown
  /-- Der Frachtführer hat einen begründeten Vorbehalt eingetragen. -/
  reservation : Evidence := .unknown
  weightChecked : Evidence := .unknown
  checkEntered : Evidence := .unknown
  senderDemandsCheck : Evidence := .unknown
  meansAvailable : Evidence := .unknown
  expenses : Nat := 0
  claimedExpenses : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Proof.proof (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies proofSource,
  .fact "Beide Parteien haben den Frachtbrief unterzeichnet" a.signedByBoth [proofSource],
  .check "Das Gegenteil ist nicht bewiesen" (a.counterProof != Evidence.yes)]

def Proof.condition (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies conditionSource,
  .fact "Beide Parteien haben den Frachtbrief unterzeichnet" a.signedByBoth [conditionSource],
  .check "Der Frachtführer hat keinen begründeten Vorbehalt eingetragen" (a.reservation != Evidence.yes)]

def Proof.reserved (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies reservationSource,
  .fact "Beide Parteien haben den Frachtbrief unterzeichnet" a.signedByBoth [reservationSource],
  .fact "Der Frachtführer hat einen begründeten Vorbehalt eingetragen" a.reservation [reservationSource]]

def Proof.weight (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies weightSource,
  .fact "Beide Parteien haben den Frachtbrief unterzeichnet" a.signedByBoth [weightSource],
  .fact "Der Frachtführer hat Gewicht, Menge oder Inhalt überprüft" a.weightChecked [weightSource],
  .fact "Das Ergebnis ist in den Frachtbrief eingetragen" a.checkEntered [weightSource]]

def Proof.checkDuty (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies checkDutySource,
  .fact "Der Absender verlangt die Überprüfung" a.senderDemandsCheck [checkDutySource],
  .fact "Dem Frachtführer stehen angemessene Mittel zur Überprüfung zur Verfügung" a.meansAvailable [checkDutySource]]

def Proof.checkCost (a : Proof) : Guard := .all [
  sc a.subject a.pinnedVersionApplies checkCostSource,
  .fact "Der Absender verlangt die Überprüfung" a.senderDemandsCheck [checkCostSource],
  .fact "Dem Frachtführer stehen angemessene Mittel zur Überprüfung zur Verfügung" a.meansAvailable [checkCostSource],
  .check "Der Frachtführer verlangt seine Aufwendungen für die Überprüfung" (a.claimedExpenses == a.expenses)]

def Proof.findings (a : Proof) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "proof" [proofSource] "Der Frachtbrief dient bis zum Beweis des Gegenteils als Nachweis" a.proof,
   b "condition" [conditionSource] "Es wird vermutet, dass Gut und Verpackung äußerlich gut und die Frachtstücke zutreffend angegeben waren" a.condition,
   b "reserved" [reservationSource] "Der Vorbehalt beseitigt die Vermutung" a.reserved,
   b "weight" [weightSource] "Es wird vermutet, dass Gewicht, Menge oder Inhalt stimmen" a.weight,
   b "check-duty" [checkDutySource] "Der Frachtführer muss Gewicht, Menge oder Inhalt überprüfen" a.checkDuty,
   b "check-cost" [checkCostSource] "Der Frachtführer erhält seine Aufwendungen für die Überprüfung ersetzt" a.checkCost]

/-! ### § 410: Gefährliches Gut -/

structure Danger where
  subject : String
  atTime : Moment
  dangerous : Evidence := .unknown
  textForm : Evidence := .unknown
  timely : Evidence := .unknown
  /-- Dem Frachtführer war die Art der Gefahr bei Übernahme bekannt oder wurde mitgeteilt. -/
  carrierKnew : Evidence := .unknown
  measureTaken : Evidence := .unknown
  expenses : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Danger.noticeGiven (a : Danger) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dangerNoticeSource,
  .fact "Es soll gefährliches Gut befördert werden" a.dangerous [dangerNoticeSource],
  .fact "Die genaue Art der Gefahr ist in Textform mitgeteilt" a.textForm [dangerNoticeSource],
  .fact "Die Mitteilung erfolgte rechtzeitig" a.timely [dangerNoticeSource]]

def Danger.noticeMissing (a : Danger) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dangerNoticeSource,
  .fact "Es soll gefährliches Gut befördert werden" a.dangerous [dangerNoticeSource],
  .any [.deny (.fact "Die genaue Art der Gefahr ist in Textform mitgeteilt" a.textForm [dangerNoticeSource]),
        .deny (.fact "Die Mitteilung erfolgte rechtzeitig" a.timely [dangerNoticeSource])]]

def Danger.measure (a : Danger) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dangerMeasureSource,
  .fact "Es handelt sich um gefährliches Gut" a.dangerous [dangerMeasureSource],
  .deny (.fact "Dem Frachtführer war die Art der Gefahr bei Übernahme bekannt oder mitgeteilt" a.carrierKnew [dangerMeasureSource]),
  .fact "Der Frachtführer hat das Gut ausgeladen, eingelagert, zurückbefördert oder vernichtet" a.measureTaken [dangerMeasureSource]]

def Danger.cost (a : Danger) : Guard := .all [
  a.measure,
  .check "Der Frachtführer verlangt die erforderlichen Aufwendungen" (a.claimed == a.expenses)]

def Danger.findings (a : Danger) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "notice" [dangerNoticeSource] "Der Absender hat die Gefahr rechtzeitig in Textform mitgeteilt" a.noticeGiven,
   b "notice-missing" [dangerNoticeSource] "Der Absender hat die Mitteilungspflicht verletzt" a.noticeMissing,
   b "measure" [dangerMeasureSource] "Der Frachtführer darf ohne Ersatzpflicht ausladen, einlagern, zurückbefördern oder vernichten" a.measure,
   b "cost" [dangerCostSource] "Der Absender ersetzt die erforderlichen Aufwendungen" a.cost]

/-! ### § 411: Verpackung, Kennzeichnung -/

structure Packing where
  subject : String
  atTime : Moment
  natureRequiresPacking : Evidence := .unknown
  packedProtectively : Evidence := .unknown
  /-- Das Gut wird in einem Container, auf einer Palette oder einem sonstigen Lademittel übergeben. -/
  loadUnit : Bool := false
  stowedSecurely : Evidence := .unknown
  markingRequired : Evidence := .unknown
  marked : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Packing.packed (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies packSource,
  .fact "Die Natur des Gutes erfordert eine Verpackung" a.natureRequiresPacking [packSource],
  .fact "Das Gut ist so verpackt, dass es und der Frachtführer geschützt sind" a.packedProtectively [packSource]]

def Packing.packBreach (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies packSource,
  .fact "Die Natur des Gutes erfordert eine Verpackung" a.natureRequiresPacking [packSource],
  .deny (.fact "Das Gut ist so verpackt, dass es und der Frachtführer geschützt sind" a.packedProtectively [packSource])]

def Packing.stowed (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies stowSource,
  .check "Das Gut wird in oder auf einem Lademittel übergeben" a.loadUnit,
  .fact "Das Gut ist im Lademittel beförderungssicher gestaut und gesichert" a.stowedSecurely [stowSource]]

def Packing.stowBreach (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies stowSource,
  .check "Das Gut wird in oder auf einem Lademittel übergeben" a.loadUnit,
  .deny (.fact "Das Gut ist im Lademittel beförderungssicher gestaut und gesichert" a.stowedSecurely [stowSource])]

def Packing.markedGoods (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies markSource,
  .fact "Die vertragsgemäße Behandlung erfordert eine Kennzeichnung" a.markingRequired [markSource],
  .fact "Das Gut ist gekennzeichnet" a.marked [markSource]]

def Packing.markBreach (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies markSource,
  .fact "Die vertragsgemäße Behandlung erfordert eine Kennzeichnung" a.markingRequired [markSource],
  .deny (.fact "Das Gut ist gekennzeichnet" a.marked [markSource])]

def Packing.findings (a : Packing) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "packed" [packSource] "Der Absender hat die Verpackungspflicht erfüllt" a.packed,
   b "pack-breach" [packSource] "Der Absender hat die Verpackungspflicht verletzt" a.packBreach,
   b "stowed" [stowSource] "Der Absender hat das Gut im Lademittel beförderungssicher gestaut" a.stowed,
   b "stow-breach" [stowSource] "Der Absender hat die Stau- und Sicherungspflicht verletzt" a.stowBreach,
   b "marked" [markSource] "Der Absender hat das Gut gekennzeichnet" a.markedGoods,
   b "mark-breach" [markSource] "Der Absender hat die Kennzeichnungspflicht verletzt" a.markBreach]

/-! ### § 412: Verladen und Entladen -/

structure Loading where
  subject : String
  atTime : Moment
  /-- Aus den Umständen oder der Verkehrssitte ergibt sich etwas anderes. -/
  otherwise : Evidence := .unknown
  carrierEnsuresSafeLoading : Evidence := .unknown
  loadingHours : Nat := 2
  waitedHours : Nat := 0
  waitByAgreement : Evidence := .unknown
  waitOutsideCarrierRisk : Evidence := .unknown
  /-- Angemessene Vergütung je Stunde in Euro. -/
  hourlyRate : Nat := 0
  claimedExtra : Nat := 0
  claimedStanding : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Standgeld; shortcut: angemessene Vergütung als Stundensatz, volle Stunden. -/
def Loading.standing (a : Loading) : Nat := (a.waitedHours - a.loadingHours) * a.hourlyRate

def Loading.senderLoads (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadDutySource,
  .check "Aus den Umständen oder der Verkehrssitte ergibt sich nichts anderes" (a.otherwise != Evidence.yes)]

def Loading.carrierSafe (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies safeLoadSource,
  .fact "Der Frachtführer sorgt für die betriebssichere Verladung" a.carrierEnsuresSafeLoading [safeLoadSource]]

def Loading.noExtra (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noExtraPaySource,
  .check "Der Frachtführer wartet nicht über die Lade- oder Entladezeit hinaus" (a.waitedHours ≤ a.loadingHours),
  .check "Für die Lade- und Entladezeit wird keine besondere Vergütung verlangt" (a.claimedExtra == 0)]

def Loading.demurrage (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies standingSource,
  .check "Der Frachtführer wartet über die Lade- oder Entladezeit hinaus" (a.loadingHours < a.waitedHours),
  .any [.fact "Das Warten beruht auf vertraglicher Vereinbarung" a.waitByAgreement [standingSource],
        .fact "Das Warten beruht auf Gründen außerhalb des Risikobereichs des Frachtführers" a.waitOutsideCarrierRisk [standingSource]],
  .check "Das verlangte Standgeld entspricht der angemessenen Vergütung" (a.claimedStanding == a.standing)]

def Loading.findings (a : Loading) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "sender-loads" [loadDutySource] "Der Absender muss das Gut beförderungssicher verladen und entladen" a.senderLoads,
   b "carrier-safe" [safeLoadSource] "Der Frachtführer sorgt für die betriebssichere Verladung" a.carrierSafe,
   b "no-extra" [noExtraPaySource] "Für die Lade- und Entladezeit kann keine besondere Vergütung verlangt werden" a.noExtra,
   b "standing" [standingSource] "Der Frachtführer hat Anspruch auf Standgeld" a.demurrage]

/-! ### § 413: Begleitpapiere -/

structure Papers where
  subject : String
  atTime : Moment
  neededForOfficialTreatment : Evidence := .unknown
  senderProvided : Evidence := .unknown
  carrierLostOrMisused : Evidence := .unknown
  unavoidable : Evidence := .unknown
  damage : Nat := 0
  goodsLossAmount : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Papers.provided (a : Papers) : Guard := .all [
  sc a.subject a.pinnedVersionApplies papersSource,
  .fact "Urkunden und Auskünfte sind für die amtliche Behandlung vor der Ablieferung erforderlich" a.neededForOfficialTreatment [papersSource],
  .fact "Der Absender hat die Urkunden und Auskünfte zur Verfügung gestellt" a.senderProvided [papersSource]]

def Papers.missing (a : Papers) : Guard := .all [
  sc a.subject a.pinnedVersionApplies papersSource,
  .fact "Urkunden und Auskünfte sind für die amtliche Behandlung vor der Ablieferung erforderlich" a.neededForOfficialTreatment [papersSource],
  .deny (.fact "Der Absender hat die Urkunden und Auskünfte zur Verfügung gestellt" a.senderProvided [papersSource])]

def Papers.responsible (a : Papers) : Guard := .all [
  sc a.subject a.pinnedVersionApplies papersLiableSource,
  .fact "Urkunden gingen verloren, wurden beschädigt oder unrichtig verwendet" a.carrierLostOrMisused [papersLiableSource],
  .check "Das Ereignis war für den Frachtführer nicht unvermeidbar" (a.unavoidable != Evidence.yes)]

def Papers.excused (a : Papers) : Guard := .all [
  sc a.subject a.pinnedVersionApplies papersLiableSource,
  .fact "Urkunden gingen verloren, wurden beschädigt oder unrichtig verwendet" a.carrierLostOrMisused [papersLiableSource],
  .fact "Der Frachtführer konnte das Ereignis und seine Folgen nicht vermeiden oder abwenden" a.unavoidable [papersLiableSource]]

/-- Haftungshöchstbetrag: der Betrag, der bei Verlust des Gutes zu zahlen wäre. -/
def Papers.capped (a : Papers) : Nat := if a.damage < a.goodsLossAmount then a.damage else a.goodsLossAmount

def Papers.cap (a : Papers) : Guard := .all [
  sc a.subject a.pinnedVersionApplies papersCapSource,
  a.responsible,
  .check "Der Ersatz ist auf den Betrag bei Verlust des Gutes begrenzt" (a.claimed == a.capped)]

def Papers.findings (a : Papers) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "provided" [papersSource] "Der Absender hat Urkunden und Auskünfte zur Verfügung gestellt" a.provided,
   b "missing" [papersSource] "Der Absender hat die Urkunden und Auskünfte nicht zur Verfügung gestellt" a.missing,
   b "responsible" [papersLiableSource] "Der Frachtführer ist für den Schaden verantwortlich" a.responsible,
   b "excused" [papersLiableSource] "Der Frachtführer ist nicht verantwortlich, weil er das Ereignis nicht vermeiden konnte" a.excused,
   b "cap" [papersCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.cap]

/-! ### § 414: Verschuldensunabhängige Haftung des Absenders -/

structure SenderLiability where
  subject : String
  atTime : Moment
  insufficientPacking : Evidence := .unknown
  wrongWaybillDetails : Evidence := .unknown
  noDangerNotice : Evidence := .unknown
  wrongPapers : Evidence := .unknown
  caused : Evidence := .unknown
  senderAtFault : Evidence := .unknown
  carrierContributed : Evidence := .unknown
  /-- Anteil des Frachtführers an der Verursachung in Prozent. -/
  carrierShare : Nat := 0
  consumer : Evidence := .unknown
  damage : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def SenderLiability.cause (a : SenderLiability) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Schaden oder die Aufwendung ist verursacht worden" a.caused [source],
  .any [.fact "Die Verpackung oder Kennzeichnung war ungenügend" a.insufficientPacking [source],
        .fact "Die Angaben im Frachtbrief waren unrichtig oder unvollständig" a.wrongWaybillDetails [source],
        .fact "Die Mitteilung über die Gefährlichkeit unterblieb" a.noDangerNotice [source],
        .fact "Urkunden oder Auskünfte nach § 413 Absatz 1 fehlten oder waren unrichtig" a.wrongPapers [source]]]

/-- Ersatz nach Abzug des Verursachungsanteils; shortcut: Prozentsatz, abgerundet. -/
def SenderLiability.reduced (a : SenderLiability) : Nat := a.damage * (100 - a.carrierShare) / 100

def SenderLiability.strict (a : SenderLiability) : Guard := .all [
  a.cause strictSource,
  .fact "Der Absender ist kein Verbraucher" (if a.consumer == Evidence.no then .yes else .unknown) [strictSource],
  .check "Der Frachtführer hat nicht mitgewirkt" (a.carrierContributed != Evidence.yes),
  .check "Der Absender ersetzt den vollen Schaden" (a.claimed == a.damage)]

def SenderLiability.contribution (a : SenderLiability) : Guard := .all [
  a.cause contributionSource,
  .fact "Ein Verhalten des Frachtführers hat mitgewirkt" a.carrierContributed [contributionSource],
  .check "Der Ersatz richtet sich nach dem Verursachungsbeitrag" (a.claimed == a.reduced)]

def SenderLiability.consumerFault (a : SenderLiability) : Guard := .all [
  a.cause consumerSource,
  .fact "Der Absender ist Verbraucher" a.consumer [consumerSource],
  .fact "Den Absender trifft ein Verschulden" a.senderAtFault [consumerSource]]

def SenderLiability.consumerNoFault (a : SenderLiability) : Guard := .all [
  a.cause consumerSource,
  .fact "Der Absender ist Verbraucher" a.consumer [consumerSource],
  .deny (.fact "Den Absender trifft ein Verschulden" a.senderAtFault [consumerSource])]

def SenderLiability.findings (a : SenderLiability) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "strict" [strictSource] "Der Absender ersetzt Schäden und Aufwendungen ohne Verschulden" a.strict,
   b "contribution" [contributionSource] "Der Ersatz richtet sich nach dem Beitrag des Frachtführers" a.contribution,
   b "consumer-fault" [consumerSource] "Der Verbraucher ersetzt, weil ihn ein Verschulden trifft" a.consumerFault,
   b "consumer-no-fault" [consumerSource] "Der Verbraucher ersetzt nichts, weil ihn kein Verschulden trifft" a.consumerNoFault]

/-! ### §§ 415, 416: Kündigung und Teilbeförderung -/

inductive Election where
  | actual | deadFreight
  deriving BEq, DecidableEq, Repr

structure Termination where
  subject : String
  atTime : Moment
  terminated : Evidence := .unknown
  freight : Nat := 0
  standing : Nat := 0
  expenses : Nat := 0
  /-- Ersparte Aufwendungen, anderweitiger oder böswillig unterlassener Erwerb. -/
  saved : Nat := 0
  election : Election := .actual
  carrierRisk : Evidence := .unknown
  interest : Evidence := .unknown
  claimed : Nat := 0
  goodsLoaded : Evidence := .unknown
  unloadWithoutDisadvantage : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Nr. 1; shortcut: ganze Euro, die Anrechnung kann den Anspruch nicht unter null senken. -/
def Termination.actual (a : Termination) : Nat := a.freight + a.standing + a.expenses - a.saved

/-- Nr. 2: Fautfracht, abgerundet. -/
def Termination.dead (a : Termination) : Nat := a.freight / 3

def Termination.right (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies terminateSource,
  .fact "Der Absender kündigt den Frachtvertrag" a.terminated [terminateSource]]

def Termination.nr1 (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies actualSource,
  .fact "Der Absender hat gekündigt" a.terminated [actualSource],
  .check "Der Frachtführer wählt die Berechnung nach Nr. 1" (a.election == Election.actual),
  .check "Der Anspruch ist nicht nach Satz 2 entfallen" (!(a.carrierRisk == Evidence.yes && a.interest != Evidence.yes)),
  .check "Der Anspruch entspricht Fracht, Standgeld und Aufwendungen abzüglich Ersparnis" (a.claimed == a.actual)]

def Termination.nr2 (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies fautSource,
  .fact "Der Absender hat gekündigt" a.terminated [fautSource],
  .check "Der Frachtführer wählt die Fautfracht" (a.election == Election.deadFreight),
  .check "Die Kündigung beruht nicht auf Gründen aus dem Risikobereich des Frachtführers" (a.carrierRisk != Evidence.yes),
  .check "Der Anspruch beträgt ein Drittel der vereinbarten Fracht" (a.claimed == a.dead)]

def Termination.deadBarred (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies fautBarredSource,
  .fact "Der Absender hat gekündigt" a.terminated [fautBarredSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Frachtführers" a.carrierRisk [fautBarredSource]]

def Termination.actualBarred (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies actualBarredSource,
  .fact "Der Absender hat gekündigt" a.terminated [actualBarredSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Frachtführers" a.carrierRisk [actualBarredSource],
  .deny (.fact "Die Beförderung ist für den Absender von Interesse" a.interest [actualBarredSource])]

def Termination.loaded (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadedSource,
  .fact "Der Absender hat gekündigt" a.terminated [loadedSource],
  .fact "Vor der Kündigung wurde bereits Gut verladen" a.goodsLoaded [loadedSource],
  .check "Die Kündigung beruht nicht auf Gründen aus dem Risikobereich des Frachtführers" (a.carrierRisk != Evidence.yes)]

def Termination.tolerate (a : Termination) : Guard := .all [
  a.loaded,
  sc a.subject a.pinnedVersionApplies tolerateSource,
  .fact "Das Entladen ist ohne Nachteile für den Betrieb und andere Sendungen möglich" a.unloadWithoutDisadvantage [tolerateSource]]

def Termination.carrierUnloads (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierUnloadsSource,
  .fact "Der Absender hat gekündigt" a.terminated [carrierUnloadsSource],
  .fact "Vor der Kündigung wurde bereits Gut verladen" a.goodsLoaded [carrierUnloadsSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Frachtführers" a.carrierRisk [carrierUnloadsSource]]

def Termination.findings (a : Termination) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "right" [terminateSource] "Der Absender hat den Frachtvertrag wirksam gekündigt" a.right,
   b "nr1" [actualSource] "Der Frachtführer erhält Fracht, Standgeld und Aufwendungen abzüglich der Ersparnis" a.nr1,
   b "nr2" [fautSource] "Der Frachtführer erhält ein Drittel der Fracht als Fautfracht" a.nr2,
   b "dead-barred" [fautBarredSource] "Der Anspruch auf Fautfracht entfällt" a.deadBarred,
   b "actual-barred" [actualBarredSource] "Der Anspruch nach Nr. 1 entfällt, weil die Beförderung ohne Interesse ist" a.actualBarred,
   b "loaded" [loadedSource] "Der Frachtführer kann Maßnahmen auf Kosten des Absenders ergreifen oder Entladen verlangen" a.loaded,
   b "tolerate" [tolerateSource] "Der Frachtführer muss das Entladen dulden" a.tolerate,
   b "carrier-unloads" [carrierUnloadsSource] "Der Frachtführer muss das Gut unverzüglich auf eigene Kosten entladen" a.carrierUnloads]

structure PartialLoad where
  subject : String
  atTime : Moment
  partlyLoaded : Evidence := .unknown
  senderDemandsStart : Evidence := .unknown
  freight : Nat := 0
  standing : Nat := 0
  expenses : Nat := 0
  /-- Fracht für das Gut, das mit demselben Beförderungsmittel anstelle des nicht verladenen befördert wird. -/
  substitute : Nat := 0
  /-- Fracht für das tatsächlich beförderte Gut. -/
  carried : Nat := 0
  carrierRisk : Evidence := .unknown
  securityLost : Evidence := .unknown
  securityDemanded : Evidence := .unknown
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def PartialLoad.full (a : PartialLoad) : Nat := (a.freight - a.substitute) + a.standing + a.expenses

def PartialLoad.start (a : PartialLoad) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partStartSource,
  .fact "Das Gut wird nur teilweise verladen" a.partlyLoaded [partStartSource],
  .fact "Der Absender verlangt den Beginn der Beförderung des verladenen Teils" a.senderDemandsStart [partStartSource]]

def PartialLoad.claim (a : PartialLoad) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partFreightSource,
  .fact "Das Gut wird nur teilweise verladen" a.partlyLoaded [partFreightSource],
  .check "Die Unvollständigkeit beruht nicht auf Gründen aus dem Risikobereich des Frachtführers" (a.carrierRisk != Evidence.yes),
  .check "Der Anspruch ist die volle Fracht abzüglich Ersatzfracht zuzüglich Standgeld und Aufwendungen" (a.claimed == a.full)]

def PartialLoad.security (a : PartialLoad) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partSecuritySource,
  .fact "Das Gut wird nur teilweise verladen" a.partlyLoaded [partSecuritySource],
  .check "Die Unvollständigkeit beruht nicht auf Gründen aus dem Risikobereich des Frachtführers" (a.carrierRisk != Evidence.yes),
  .fact "Dem Frachtführer entgeht die Sicherheit für die volle Fracht" a.securityLost [partSecuritySource],
  .fact "Der Frachtführer fordert eine anderweitige Sicherheit" a.securityDemanded [partSecuritySource]]

def PartialLoad.risk (a : PartialLoad) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partRiskSource,
  .fact "Das Gut wird nur teilweise verladen" a.partlyLoaded [partRiskSource],
  .fact "Die Unvollständigkeit beruht auf Gründen aus dem Risikobereich des Frachtführers" a.carrierRisk [partRiskSource],
  .check "Der Anspruch besteht nur für das tatsächlich beförderte Gut" (a.claimed == a.carried)]

def PartialLoad.findings (a : PartialLoad) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "start" [partStartSource] "Der Frachtführer muss mit der Beförderung des verladenen Teils beginnen" a.start,
   b "claim" [partFreightSource] "Dem Frachtführer gebührt die volle Fracht abzüglich der Ersatzfracht" a.claim,
   b "security" [partSecuritySource] "Der Frachtführer kann eine anderweitige Sicherheit fordern" a.security,
   b "risk" [partRiskSource] "Der Anspruch besteht nur für tatsächlich befördertes Gut" a.risk]

/-! ### § 417: Nichteinhaltung der Ladezeit -/

structure Deadline where
  subject : String
  atTime : Moment
  loadTimeMissed : Evidence := .unknown
  graceSet : Evidence := .unknown
  graceExpired : Evidence := .unknown
  nothingLoaded : Evidence := .unknown
  obviouslyNone : Evidence := .unknown
  partlyLoaded : Evidence := .unknown
  refusal : Evidence := .unknown
  unreasonable : Evidence := .unknown
  carrierRisk : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Deadline.missed (a : Deadline) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Absender verlädt oder stellt das Gut nicht innerhalb der Ladezeit zur Verfügung" a.loadTimeMissed [source]]

def Deadline.free (a : Deadline) (source : String) : Guard :=
  .check "Die Nichteinhaltung beruht nicht auf Gründen aus dem Risikobereich des Frachtführers" (a.carrierRisk != Evidence.yes)

def Deadline.setGrace (a : Deadline) : Guard := a.missed graceSource

def Deadline.terminate (a : Deadline) : Guard := .all [
  a.missed graceTerminateSource, a.free graceTerminateSource,
  .any [.all [.fact "Der Frachtführer hat eine angemessene Frist gesetzt" a.graceSet [graceTerminateSource],
              .fact "Die Frist ist abgelaufen" a.graceExpired [graceTerminateSource],
              .fact "Innerhalb der Frist wurde kein Gut verladen" a.nothingLoaded [graceTerminateSource]],
        .all [.fact "Der Frachtführer hat eine angemessene Frist gesetzt" a.graceSet [graceTerminateSource],
              .fact "Es ist offensichtlich, dass innerhalb der Frist kein Gut verladen wird" a.obviouslyNone [graceTerminateSource]]]]

def Deadline.partialStart (a : Deadline) : Guard := .all [
  a.missed gracePartialSource, a.free gracePartialSource,
  .fact "Der Frachtführer hat eine angemessene Frist gesetzt" a.graceSet [gracePartialSource],
  .fact "Die Frist ist abgelaufen" a.graceExpired [gracePartialSource],
  .fact "Das Gut wurde nur teilweise verladen" a.partlyLoaded [gracePartialSource]]

def Deadline.refused (a : Deadline) : Guard := .all [
  a.missed refusalSource, a.free refusalSource,
  .fact "Der Absender weigert sich ernsthaft und endgültig" a.refusal [refusalSource],
  .any [.fact "Es wurde kein Gut verladen" a.nothingLoaded [refusalSource],
        .fact "Das Gut wurde nur teilweise verladen" a.partlyLoaded [refusalSource]]]

def Deadline.unzumutbar (a : Deadline) : Guard := .all [
  a.missed unreasonableSource, a.free unreasonableSource,
  .fact "Besondere Umstände machen die Fortsetzung unzumutbar" a.unreasonable [unreasonableSource]]

def Deadline.barred (a : Deadline) : Guard := .all [
  a.missed graceRiskSource,
  .fact "Die Nichteinhaltung beruht auf Gründen aus dem Risikobereich des Frachtführers" a.carrierRisk [graceRiskSource]]

def Deadline.findings (a : Deadline) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "grace" [graceSource] "Der Frachtführer kann eine angemessene Frist setzen" a.setGrace,
   b "terminate" [graceTerminateSource] "Der Frachtführer kann kündigen und die Ansprüche nach § 415 Absatz 2 geltend machen" a.terminate,
   b "partial" [gracePartialSource] "Der Frachtführer kann mit dem verladenen Teil beginnen und die Ansprüche nach § 416 geltend machen" a.partialStart,
   b "refusal" [refusalSource] "Der Frachtführer übt seine Rechte auch ohne Fristsetzung aus" a.refused,
   b "unreasonable" [unreasonableSource] "Der Frachtführer kündigt ohne Fristsetzung" a.unzumutbar,
   b "barred" [graceRiskSource] "Dem Frachtführer stehen die Rechte nicht zu" a.barred]

/-! ### § 418: Nachträgliche Weisungen -/

inductive Holder where
  | sender | receiver
  deriving BEq, DecidableEq, Repr

inductive InstructionKind where
  | stop | otherPlace | otherReceiver | other
  deriving BEq, DecidableEq, Repr

structure Disposal where
  subject : String
  atTime : Moment
  by_ : Holder := .sender
  kind : InstructionKind := .stop
  arrived : Evidence := .unknown
  disadvantage : Evidence := .unknown
  executed : Evidence := .unknown
  expenses : Nat := 0
  remuneration : Nat := 0
  claimed : Nat := 0
  advanceDemanded : Evidence := .unknown
  receiverOrderedThirdParty : Evidence := .unknown
  thirdPartyRedesignates : Evidence := .unknown
  waybillSigned : Evidence := .unknown
  presentationPrescribed : Evidence := .unknown
  presented : Evidence := .unknown
  carrierRefuses : Evidence := .unknown
  notified : Evidence := .unknown
  executedWithoutPresentation : Evidence := .unknown
  damage : Nat := 0
  goodsLossAmount : Nat := 0
  claimedLiability : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Disposal.senderRight (a : Disposal) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .check "Die Weisung stammt vom Absender" (a.by_ == Holder.sender),
  .check "Das Gut ist noch nicht an der Ablieferungsstelle angekommen" (a.arrived != Evidence.yes)]

def Disposal.receiverRight (a : Disposal) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Das Gut ist an der Ablieferungsstelle angekommen" a.arrived [source],
  .check "Die Weisung stammt vom Empfänger" (a.by_ == Holder.receiver)]

def Disposal.dispose (a : Disposal) : Guard := a.senderRight disposalSource

def Disposal.specific (a : Disposal) : Guard := .all [
  a.senderRight instructionKindSource,
  .check "Der Absender verlangt Nichtweiterbeförderung, anderen Ort oder anderen Empfänger" (a.kind != InstructionKind.other)]

def Disposal.follow (a : Disposal) : Guard := .all [
  a.senderRight followSource,
  .deny (.fact "Die Ausführung droht Nachteile für den Betrieb oder Schäden für andere Sendungen mit sich zu bringen" a.disadvantage [followSource])]

def Disposal.mayRefuse (a : Disposal) : Guard := .all [
  a.senderRight followSource,
  .fact "Die Ausführung droht Nachteile für den Betrieb oder Schäden für andere Sendungen mit sich zu bringen" a.disadvantage [followSource]]

def Disposal.costs (a : Disposal) : Guard := .all [
  a.senderRight instructionCostSource,
  .fact "Der Frachtführer hat die Weisung ausgeführt" a.executed [instructionCostSource],
  .check "Verlangt werden Aufwendungen und angemessene Vergütung" (a.claimed == a.expenses + a.remuneration)]

def Disposal.advance (a : Disposal) : Guard := .all [
  a.senderRight instructionCostSource,
  .fact "Der Frachtführer macht die Befolgung von einem Vorschuss abhängig" a.advanceDemanded [instructionCostSource]]

def Disposal.ends (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies disposalEndsSource,
  .fact "Das Gut ist an der Ablieferungsstelle angekommen" a.arrived [disposalEndsSource],
  .check "Die Weisung stammt vom Absender" (a.by_ == Holder.sender)]

def Disposal.receiverDispose (a : Disposal) : Guard := a.receiverRight receiverDisposalSource

def Disposal.receiverCosts (a : Disposal) : Guard := .all [
  a.receiverRight receiverCostSource,
  .fact "Der Frachtführer hat die Weisung ausgeführt" a.executed [receiverCostSource],
  .check "Verlangt werden Mehraufwendungen und angemessene Vergütung" (a.claimed == a.expenses + a.remuneration)]

def Disposal.third (a : Disposal) : Guard := .all [
  a.receiverRight thirdPartySource,
  .fact "Der Empfänger hat die Ablieferung an einen Dritten angeordnet" a.receiverOrderedThirdParty [thirdPartySource],
  .fact "Der Dritte will einen anderen Empfänger bestimmen" a.thirdPartyRedesignates [thirdPartySource]]

def Disposal.presentation (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies presentationSource,
  .fact "Der Frachtbrief ist ausgestellt und von beiden Parteien unterzeichnet" a.waybillSigned [presentationSource],
  .fact "Die Vorlage der Absenderausfertigung ist im Frachtbrief vorgeschrieben" a.presentationPrescribed [presentationSource],
  .fact "Der Absender legt die Absenderausfertigung vor" a.presented [presentationSource]]

def Disposal.presentationMissing (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies presentationSource,
  .fact "Der Frachtbrief ist ausgestellt und von beiden Parteien unterzeichnet" a.waybillSigned [presentationSource],
  .fact "Die Vorlage der Absenderausfertigung ist im Frachtbrief vorgeschrieben" a.presentationPrescribed [presentationSource],
  .deny (.fact "Der Absender legt die Absenderausfertigung vor" a.presented [presentationSource])]

def Disposal.notice (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeSource,
  .fact "Der Frachtführer beabsichtigt, die Weisung nicht zu befolgen" a.carrierRefuses [noticeSource],
  .fact "Er hat den Weisenden unverzüglich benachrichtigt" a.notified [noticeSource]]

def Disposal.noticeMissing (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeSource,
  .fact "Der Frachtführer beabsichtigt, die Weisung nicht zu befolgen" a.carrierRefuses [noticeSource],
  .deny (.fact "Er hat den Weisenden unverzüglich benachrichtigt" a.notified [noticeSource])]

def Disposal.capped (a : Disposal) : Nat := if a.damage < a.goodsLossAmount then a.damage else a.goodsLossAmount

def Disposal.liability (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies instructionLiabilitySource,
  .fact "Die Vorlage des Frachtbriefs war vorgeschrieben" a.presentationPrescribed [instructionLiabilitySource],
  .fact "Der Frachtführer hat die Weisung ohne Vorlage der Absenderausfertigung ausgeführt" a.executedWithoutPresentation [instructionLiabilitySource],
  .check "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" (a.claimedLiability == a.capped)]

def Disposal.findings (a : Disposal) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "dispose" [disposalSource] "Der Absender ist zur Verfügung über das Gut berechtigt" a.dispose,
   b "specific" [instructionKindSource] "Der Absender kann Nichtweiterbeförderung oder anderen Ort oder Empfänger verlangen" a.specific,
   b "follow" [followSource] "Der Frachtführer muss die Weisung befolgen" a.follow,
   b "may-refuse" [followSource] "Der Frachtführer muss die Weisung nicht befolgen" a.mayRefuse,
   b "costs" [instructionCostSource] "Der Frachtführer erhält Aufwendungen und angemessene Vergütung" a.costs,
   b "advance" [instructionCostSource] "Der Frachtführer kann einen Vorschuss verlangen" a.advance,
   b "ends" [disposalEndsSource] "Das Verfügungsrecht des Absenders ist erloschen" a.ends,
   b "receiver" [receiverDisposalSource] "Das Verfügungsrecht steht dem Empfänger zu" a.receiverDispose,
   b "receiver-costs" [receiverCostSource] "Der Empfänger ersetzt Mehraufwendungen und zahlt Vergütung" a.receiverCosts,
   b "third" [thirdPartySource] "Der Dritte darf keinen anderen Empfänger bestimmen" a.third,
   b "presentation" [presentationSource] "Der Absender übt sein Verfügungsrecht gegen Vorlage der Absenderausfertigung aus" a.presentation,
   b "presentation-missing" [presentationSource] "Der Absender kann sein Verfügungsrecht ohne Vorlage nicht ausüben" a.presentationMissing,
   b "notice" [noticeSource] "Der Frachtführer hat den Weisenden unverzüglich benachrichtigt" a.notice,
   b "notice-missing" [noticeSource] "Der Frachtführer hat die Benachrichtigungspflicht verletzt" a.noticeMissing,
   b "liability" [instructionLiabilitySource] "Der Frachtführer haftet für den Schaden, höchstens in Höhe des Verlustbetrags" a.liability]

/-! ### § 419: Beförderungs- und Ablieferungshindernisse -/

inductive Measure where
  | none | unloadAndStore | thirdParty | returnGoods | sell | destroy
  deriving BEq, DecidableEq, Repr

structure Hindrance where
  subject : String
  atTime : Moment
  recognisable : Evidence := .unknown
  instructionsSought : Evidence := .unknown
  receiverEntitled : Evidence := .unknown
  receiverAbsentOrRefuses : Evidence := .unknown
  loadingBillIssued : Evidence := .unknown
  instructionsGiven : Evidence := .unknown
  carrierRisk : Evidence := .unknown
  receiverOrderedThirdParty : Evidence := .unknown
  instructionsInTime : Evidence := .unknown
  measure : Measure := .none
  selectionCareful : Evidence := .unknown
  perishable : Evidence := .unknown
  conditionJustifiesSale : Evidence := .unknown
  costsDisproportionate : Evidence := .unknown
  unusable : Evidence := .unknown
  unloaded : Evidence := .unknown
  expenses : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Hindrance.base (a : Hindrance) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Nach Übernahme wird erkennbar, dass Beförderung oder Ablieferung nicht vertragsgemäß möglich ist" a.recognisable [source]]

def Hindrance.seek (a : Hindrance) : Guard := .all [
  a.base seekSource,
  .fact "Der Frachtführer hat Weisungen eingeholt" a.instructionsSought [seekSource]]

def Hindrance.senderHolder (a : Hindrance) : Guard := .all [
  a.base senderHolderSource,
  .fact "Der Empfänger ist verfügungsberechtigt" a.receiverEntitled [senderHolderSource],
  .fact "Der Empfänger ist nicht zu ermitteln oder verweigert die Annahme" a.receiverAbsentOrRefuses [senderHolderSource],
  .deny (.fact "Ein Ladeschein ist ausgestellt" a.loadingBillIssued [senderHolderSource])]

def Hindrance.claims (a : Hindrance) : Guard := .all [
  a.base hindranceClaimSource,
  .fact "Dem Frachtführer wurden Weisungen erteilt" a.instructionsGiven [hindranceClaimSource],
  .deny (.fact "Das Hindernis ist dem Risikobereich des Frachtführers zuzurechnen" a.carrierRisk [hindranceClaimSource])]

def Hindrance.receiverThird (a : Hindrance) : Guard := .all [
  a.base receiverThirdSource,
  .fact "Der Empfänger hat die Ablieferung an einen Dritten angeordnet" a.receiverOrderedThirdParty [receiverThirdSource]]

def Hindrance.best (a : Hindrance) (source : String) : Guard := .all [
  a.base source,
  .deny (.fact "Der Frachtführer erlangt Weisungen innerhalb angemessener Zeit" a.instructionsInTime [source]),
  .check "Der Frachtführer ergreift eine Maßnahme" (a.measure != Measure.none)]

def Hindrance.bestMeasure (a : Hindrance) : Guard := a.best bestMeasureSource

def Hindrance.careful (a : Hindrance) : Guard := .all [
  a.best thirdKeepSource,
  .check "Der Frachtführer vertraut das Gut einem Dritten an" (a.measure == Measure.thirdParty),
  .fact "Der Frachtführer hat den Dritten sorgfältig ausgewählt" a.selectionCareful [thirdKeepSource]]

def Hindrance.carelessSelection (a : Hindrance) : Guard := .all [
  a.best thirdKeepSource,
  .check "Der Frachtführer vertraut das Gut einem Dritten an" (a.measure == Measure.thirdParty),
  .deny (.fact "Der Frachtführer hat den Dritten sorgfältig ausgewählt" a.selectionCareful [thirdKeepSource])]

def Hindrance.sale (a : Hindrance) : Guard := .all [
  a.best saleSource,
  .check "Der Frachtführer lässt das Gut verkaufen" (a.measure == Measure.sell),
  .any [.fact "Das Gut ist verderblich" a.perishable [saleSource],
        .fact "Der Zustand des Gutes rechtfertigt den Verkauf" a.conditionJustifiesSale [saleSource],
        .fact "Die Kosten stünden in keinem angemessenen Verhältnis zum Wert des Gutes" a.costsDisproportionate [saleSource]]]

def Hindrance.destroy (a : Hindrance) : Guard := .all [
  a.best destroySource,
  .check "Der Frachtführer vernichtet das Gut" (a.measure == Measure.destroy),
  .fact "Das Gut ist unverwertbar" a.unusable [destroySource]]

def Hindrance.ends (a : Hindrance) : Guard := .all [
  a.base endsSource,
  .fact "Das Gut ist entladen" a.unloaded [endsSource]]

def Hindrance.costs (a : Hindrance) : Guard := .all [
  a.best measureCostSource,
  .deny (.fact "Das Hindernis ist dem Risikobereich des Frachtführers zuzurechnen" a.carrierRisk [measureCostSource]),
  .check "Verlangt werden die erforderlichen Aufwendungen" (a.claimed == a.expenses)]

def Hindrance.findings (a : Hindrance) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "seek" [seekSource] "Der Frachtführer hat Weisungen eingeholt" a.seek,
   b "sender-holder" [senderHolderSource] "Verfügungsberechtigt ist der Absender, ohne Vorlage des Frachtbriefs" a.senderHolder,
   b "claims" [hindranceClaimSource] "Der Frachtführer kann Aufwendungen und Vergütung nach § 418 geltend machen" a.claims,
   b "receiver-third" [receiverThirdSource] "Der Empfänger nimmt die Stelle des Absenders ein" a.receiverThird,
   b "best" [bestMeasureSource] "Der Frachtführer muss die im Interesse des Berechtigten besten Maßnahmen ergreifen" a.bestMeasure,
   b "careful" [thirdKeepSource] "Der Frachtführer haftet beim Dritten nur für die Auswahl und hat sorgfältig gewählt" a.careful,
   b "careless" [thirdKeepSource] "Der Frachtführer haftet für die Auswahl des Dritten" a.carelessSelection,
   b "sale" [saleSource] "Der Frachtführer darf das Gut verkaufen lassen" a.sale,
   b "destroy" [destroySource] "Der Frachtführer darf das unverwertbare Gut vernichten" a.destroy,
   b "ends" [endsSource] "Die Beförderung gilt als beendet" a.ends,
   b "costs" [measureCostSource] "Der Frachtführer erhält Aufwendungen und angemessene Vergütung" a.costs]

/-! ### § 420: Zahlung, Frachtberechnung -/

structure Payment where
  subject : String
  atTime : Moment
  delivered : Evidence := .unknown
  freight : Nat := 0
  expensesForGoods : Evidence := .unknown
  mayConsiderNecessary : Evidence := .unknown
  expenses : Nat := 0
  claimedExpenses : Nat := 0
  impossible : Evidence := .unknown
  senderRisk : Evidence := .unknown
  acceptanceDefault : Evidence := .unknown
  endedEarly : Evidence := .unknown
  interest : Evidence := .unknown
  distanceDone : Nat := 0
  distanceTotal : Nat := 1
  saved : Nat := 0
  delayInTransport : Evidence := .unknown
  delaySenderRisk : Evidence := .unknown
  quantityAgreed : Evidence := .unknown
  inWaybill : Evidence := .unknown
  reservedForLackOfMeans : Evidence := .unknown
  statedQuantity : Nat := 0
  unitPrice : Nat := 0
  claimedFreight : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Anteilige Fracht; shortcut: nach Strecke berechnet, abgerundet. -/
def Payment.share (a : Payment) : Nat := a.freight * a.distanceDone / a.distanceTotal

def Payment.due (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dueSource,
  .fact "Das Gut ist abgeliefert" a.delivered [dueSource]]

def Payment.expensesClaim (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies expensesSource,
  .fact "Die Aufwendungen wurden für das Gut gemacht" a.expensesForGoods [expensesSource],
  .fact "Der Frachtführer durfte sie den Umständen nach für erforderlich halten" a.mayConsiderNecessary [expensesSource],
  .check "Verlangt werden die Aufwendungen" (a.claimedExpenses == a.expenses)]

def Payment.lapses (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies impossibleSource,
  .fact "Die Beförderung ist unmöglich" a.impossible [impossibleSource],
  .check "Die Unmöglichkeit liegt nicht im Risikobereich des Absenders und beruht nicht auf Annahmeverzug" (a.senderRisk != Evidence.yes && a.acceptanceDefault != Evidence.yes),
  .check "Die Fracht entfällt" (a.claimedFreight == 0)]

def Payment.proportional (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies proportionalSource,
  .fact "Die Beförderung endet vorzeitig wegen eines Hindernisses" a.endedEarly [proportionalSource],
  .fact "Die Beförderung ist für den Absender von Interesse" a.interest [proportionalSource],
  .check "Die Strecke ist bestimmt" (0 < a.distanceTotal),
  .check "Der Anspruch ist die anteilige Fracht für die zurückgelegte Strecke" (a.claimedFreight == a.share)]

def Payment.retained (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies retainedSource,
  .fact "Die Beförderung ist unmöglich" a.impossible [retainedSource],
  .any [.fact "Die Unmöglichkeit liegt im Risikobereich des Absenders" a.senderRisk [retainedSource],
        .fact "Die Unmöglichkeit tritt im Annahmeverzug des Absenders ein" a.acceptanceDefault [retainedSource]]]

def Payment.credited (a : Payment) : Guard := .all [
  a.retained,
  sc a.subject a.pinnedVersionApplies savingsSource,
  .check "Der Anspruch beträgt die Fracht abzüglich Ersparnis" (a.claimedFreight == a.freight - a.saved)]

def Payment.delayPay (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delaySource,
  .fact "Nach Beginn der Beförderung und vor Ankunft tritt eine Verzögerung ein" a.delayInTransport [delaySource],
  .fact "Die Verzögerung beruht auf Gründen aus dem Risikobereich des Absenders" a.delaySenderRisk [delaySource]]

def Payment.quantity (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies quantitySource,
  .fact "Die Fracht ist nach Zahl, Gewicht oder Menge vereinbart" a.quantityAgreed [quantitySource],
  .fact "Die Menge ist im Frachtbrief oder Ladeschein angegeben" a.inWaybill [quantitySource],
  .check "Die Fracht wird nach der angegebenen Menge berechnet" (a.claimedFreight == a.statedQuantity * a.unitPrice)]

def Payment.quantityReserved (a : Payment) : Guard := .all [
  a.quantity,
  sc a.subject a.pinnedVersionApplies quantityReservedSource,
  .fact "Ein Vorbehalt ist mit fehlenden Prüfmitteln begründet" a.reservedForLackOfMeans [quantityReservedSource]]

def Payment.findings (a : Payment) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "due" [dueSource] "Die Fracht ist bei Ablieferung zu zahlen" a.due,
   b "expenses" [expensesSource] "Der Frachtführer erhält erforderliche Aufwendungen zusätzlich" a.expensesClaim,
   b "lapses" [impossibleSource] "Der Anspruch auf die Fracht entfällt" a.lapses,
   b "proportional" [proportionalSource] "Dem Frachtführer gebührt die anteilige Fracht" a.proportional,
   b "retained" [retainedSource] "Der Frachtführer behält den Anspruch auf die Fracht" a.retained,
   b "credited" [savingsSource] "Der Frachtführer muss sich Ersparnisse anrechnen lassen" a.credited,
   b "delay" [delaySource] "Dem Frachtführer gebührt neben der Fracht eine angemessene Vergütung" a.delayPay,
   b "quantity" [quantitySource] "Die Angaben im Frachtbrief gelten für die Berechnung als zutreffend" a.quantity,
   b "quantity-reserved" [quantityReservedSource] "Die Vermutung gilt trotz des Vorbehalts mangels Prüfmitteln" a.quantityReserved]

/-! ### § 421: Rechte des Empfängers -/

inductive Charge where
  | loadTimeStanding | otherStanding | delayRemuneration
  deriving BEq, DecidableEq, Repr

structure Receiver where
  subject : String
  atTime : Moment
  arrived : Evidence := .unknown
  demandsDelivery : Evidence := .unknown
  offersPerformance : Evidence := .unknown
  damagedLateOrLost : Evidence := .unknown
  suesInOwnName : Evidence := .unknown
  senderStillAuthorised : Evidence := .unknown
  waybillIssued : Evidence := .unknown
  waybillPresented : Evidence := .unknown
  waybillShowsFreight : Evidence := .unknown
  waybillAmount : Nat := 0
  outstanding : Nat := 0
  agreedFreight : Nat := 0
  agreedFreightUnreasonable : Evidence := .unknown
  charge : Charge := .otherStanding
  chargeAmount : Nat := 0
  claimedCharge : Nat := 0
  notifiedAtDelivery : Evidence := .unknown
  claimed : Nat := 0
  receiverPaid : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Receiver.capShown (a : Receiver) : Nat := if a.outstanding < a.waybillAmount then a.outstanding else a.waybillAmount

def Receiver.demand (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverRightSource,
  .fact "Das Gut ist an der Ablieferungsstelle angekommen" a.arrived [receiverRightSource],
  .fact "Der Empfänger verlangt die Ablieferung" a.demandsDelivery [receiverRightSource],
  .fact "Der Empfänger bietet die Erfüllung der Verpflichtungen aus dem Frachtvertrag an" a.offersPerformance [receiverRightSource]]

def Receiver.sues (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverSuesSource,
  .fact "Das Gut ist beschädigt, verspätet oder verloren" a.damagedLateOrLost [receiverSuesSource],
  .fact "Der Empfänger macht die Ansprüche im eigenen Namen geltend" a.suesInOwnName [receiverSuesSource],
  .fact "Der Absender bleibt zur Geltendmachung befugt" a.senderStillAuthorised [receiverSuesSource]]

def Receiver.waybillFreight (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverPaysSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [receiverPaysSource],
  .fact "Ein Frachtbrief ist ausgestellt" a.waybillIssued [receiverPaysSource],
  .fact "Der Frachtbrief wurde dem Empfänger vorgelegt" a.waybillPresented [receiverPaysSource],
  .fact "Aus dem Frachtbrief ergibt sich die Höhe der Fracht" a.waybillShowsFreight [receiverPaysSource],
  .check "Der Empfänger zahlt die noch geschuldete Fracht bis zum Frachtbriefbetrag" (a.claimed == a.capShown)]

def Receiver.agreed (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverAgreedSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [receiverAgreedSource],
  .check "Der Frachtbrief fehlt, wurde nicht vorgelegt oder nennt die Fracht nicht"
    (!(a.waybillIssued == Evidence.yes && a.waybillPresented == Evidence.yes && a.waybillShowsFreight == Evidence.yes)),
  .check "Die vereinbarte Fracht ist nicht unangemessen" (a.agreedFreightUnreasonable != Evidence.yes),
  .check "Der Empfänger zahlt die mit dem Absender vereinbarte Fracht" (a.claimed == a.agreedFreight)]

/-- Auf Standgeld wegen Überschreitung der Ladezeit und die Vergütung nach § 420 Absatz 4 kommt es auf die Mitteilung an. -/
def Receiver.needsNotice (a : Receiver) : Bool := a.charge != Charge.otherStanding

def Receiver.standing (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverStandingSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [receiverStandingSource],
  .check "Die Mitteilung bei Ablieferung liegt vor, soweit sie erforderlich ist" (!a.needsNotice || a.notifiedAtDelivery == Evidence.yes),
  .check "Der Empfänger zahlt den geschuldeten Betrag" (a.claimedCharge == a.chargeAmount)]

def Receiver.noticeLacking (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies receiverNoticeSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [receiverNoticeSource],
  .check "Es geht um Standgeld wegen Überschreitung der Ladezeit oder um die Vergütung nach § 420 Absatz 4" a.needsNotice,
  .deny (.fact "Der Betrag wurde bei Ablieferung mitgeteilt" a.notifiedAtDelivery [receiverNoticeSource])]

def Receiver.senderStays (a : Receiver) : Guard := .all [
  sc a.subject a.pinnedVersionApplies senderStaysSource,
  .check "Es besteht eine nach dem Vertrag geschuldete Forderung" (0 < a.outstanding),
  .check "Die Forderung ist nicht erloschen" (a.receiverPaid != Evidence.yes)]

def Receiver.findings (a : Receiver) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "demand" [receiverRightSource] "Der Empfänger kann die Ablieferung gegen Erfüllung der Verpflichtungen verlangen" a.demand,
   b "sues" [receiverSuesSource] "Der Empfänger macht die Ansprüche im eigenen Namen geltend; der Absender bleibt befugt" a.sues,
   b "waybill-freight" [receiverPaysSource] "Der Empfänger zahlt die Fracht bis zum Frachtbriefbetrag" a.waybillFreight,
   b "agreed-freight" [receiverAgreedSource] "Der Empfänger zahlt die mit dem Absender vereinbarte Fracht" a.agreed,
   b "standing" [receiverStandingSource] "Der Empfänger zahlt Standgeld oder die Vergütung nach § 420 Absatz 4" a.standing,
   b "notice-lacking" [receiverNoticeSource] "Der Empfänger schuldet den Betrag mangels Mitteilung nicht" a.noticeLacking,
   b "sender-stays" [senderStaysSource] "Der Absender bleibt zur Zahlung verpflichtet" a.senderStays]

/-! ### § 422: Nachnahme -/

inductive Tender where
  | cash | equivalent | other
  deriving BEq, DecidableEq, Repr

structure CashOnDelivery where
  subject : String
  atTime : Moment
  agreed : Evidence := .unknown
  /-- Die Parteien haben eine andere Form der Einziehung vereinbart. -/
  otherFormAgreed : Evidence := .unknown
  tender : Tender := .cash
  collected : Evidence := .unknown
  deliveredWithoutCollection : Evidence := .unknown
  codAmount : Nat := 0
  damage : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def CashOnDelivery.form (a : CashOnDelivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies codFormSource,
  .fact "Die Parteien haben eine Nachnahme vereinbart" a.agreed [codFormSource],
  .check "Die Parteien haben keine andere Form der Einziehung vereinbart" (a.otherFormAgreed != Evidence.yes),
  .check "Der Betrag wird in bar oder in Form eines gleichwertigen Zahlungsmittels eingezogen" (a.tender != Tender.other)]

def CashOnDelivery.transfer (a : CashOnDelivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies codTransferSource,
  .fact "Die Parteien haben eine Nachnahme vereinbart" a.agreed [codTransferSource],
  .fact "Der Frachtführer hat die Nachnahme eingezogen" a.collected [codTransferSource]]

def CashOnDelivery.capped (a : CashOnDelivery) : Nat := if a.damage < a.codAmount then a.damage else a.codAmount

def CashOnDelivery.liability (a : CashOnDelivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies codLiabilitySource,
  .fact "Die Parteien haben eine Nachnahme vereinbart" a.agreed [codLiabilitySource],
  .fact "Das Gut wurde ohne Einziehung der Nachnahme abgeliefert" a.deliveredWithoutCollection [codLiabilitySource],
  .check "Der Ersatz ist auf den Betrag der Nachnahme begrenzt" (a.claimed == a.capped)]

def CashOnDelivery.findings (a : CashOnDelivery) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "form" [codFormSource] "Der Betrag ist in bar oder gleichwertig einzuziehen" a.form,
   b "transfer" [codTransferSource] "Das Eingezogene gilt gegenüber den Gläubigern des Frachtführers als auf den Absender übertragen" a.transfer,
   b "liability" [codLiabilitySource] "Der Frachtführer haftet verschuldensunabhängig bis zur Höhe der Nachnahme" a.liability]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def contract : Contract :=
  { subject := "Straßentransport von Maschinenteilen", atTime := evaluation, carriesAndDelivers := .yes, senderPays := .yes,
    commercialOperation := .yes, merchantSetupRequired := .no, registeredUnderSection2 := .no, pinnedVersionApplies := .yes }

def waybill : Waybill :=
  { subject := "Frachtbrief für Maschinenteile", atTime := evaluation, demanded := .yes, details := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    signedBySender := .yes, senderDemandsCarrierSignature := .yes, electronic := .yes, sameFunctions := .yes, authentic := .yes,
    integral := .yes, signature := .stamp, pinnedVersionApplies := .yes }

def proof : Proof :=
  { subject := "Beweiskraft des Frachtbriefs", atTime := evaluation, signedByBoth := .yes, counterProof := .no, reservation := .no,
    weightChecked := .yes, checkEntered := .yes, senderDemandsCheck := .yes, meansAvailable := .yes, expenses := 40, claimedExpenses := 40,
    pinnedVersionApplies := .yes }

def danger : Danger :=
  { subject := "Beförderung von Lösungsmitteln", atTime := evaluation, dangerous := .yes, textForm := .yes, timely := .yes,
    carrierKnew := .no, measureTaken := .yes, expenses := 300, claimed := 300, pinnedVersionApplies := .yes }

def packing : Packing :=
  { subject := "Maschinenteile auf Paletten", atTime := evaluation, natureRequiresPacking := .yes, packedProtectively := .yes,
    loadUnit := true, stowedSecurely := .yes, markingRequired := .yes, marked := .yes, pinnedVersionApplies := .yes }

def loading : Loading :=
  { subject := "Warten am Ladeplatz", atTime := evaluation, otherwise := .no, carrierEnsuresSafeLoading := .yes, loadingHours := 2,
    waitedHours := 5, waitByAgreement := .yes, hourlyRate := 40, claimedStanding := 120, pinnedVersionApplies := .yes }

def papers : Papers :=
  { subject := "Zollpapiere gehen verloren", atTime := evaluation, neededForOfficialTreatment := .yes, senderProvided := .yes,
    carrierLostOrMisused := .yes, unavoidable := .no, damage := 9000, goodsLossAmount := 5000, claimed := 5000, pinnedVersionApplies := .yes }

def liability : SenderLiability :=
  { subject := "Beschädigung durch ungenügende Verpackung", atTime := evaluation, caused := .yes, insufficientPacking := .yes,
    consumer := .no, carrierContributed := .no, damage := 2000, claimed := 2000, pinnedVersionApplies := .yes }

def termination : Termination :=
  { subject := "Kündigung vor Beginn der Beförderung", atTime := evaluation, terminated := .yes, freight := 900, standing := 60, expenses := 40,
    saved := 100, election := .actual, carrierRisk := .no, interest := .yes, claimed := 900, goodsLoaded := .yes,
    unloadWithoutDisadvantage := .yes, pinnedVersionApplies := .yes }

def partialLoad : PartialLoad :=
  { subject := "Teilbeladung eines Lastzugs", atTime := evaluation, partlyLoaded := .yes, senderDemandsStart := .yes, freight := 1000,
    standing := 50, expenses := 30, substitute := 200, carried := 600, carrierRisk := .no, securityLost := .yes, securityDemanded := .yes,
    claimed := 880, pinnedVersionApplies := .yes }

def deadline : Deadline :=
  { subject := "Ladezeit überschritten", atTime := evaluation, loadTimeMissed := .yes, graceSet := .yes, graceExpired := .yes,
    nothingLoaded := .yes, carrierRisk := .no, pinnedVersionApplies := .yes }

def disposal : Disposal :=
  { subject := "Weisung auf Umleitung", atTime := evaluation, by_ := .sender, kind := .otherPlace, arrived := .no, disadvantage := .no,
    executed := .yes, expenses := 120, remuneration := 80, claimed := 200, advanceDemanded := .yes, waybillSigned := .yes,
    presentationPrescribed := .yes, presented := .yes, carrierRefuses := .yes, notified := .yes, executedWithoutPresentation := .yes,
    damage := 4000, goodsLossAmount := 2500, claimedLiability := 2500, pinnedVersionApplies := .yes }

def receiverDisposal : Disposal :=
  { disposal with
    subject := "Weisung des Empfängers nach Ankunft", by_ := .receiver, arrived := .yes,
    receiverOrderedThirdParty := .yes, thirdPartyRedesignates := .yes }

def hindrance : Hindrance :=
  { subject := "Empfänger nicht auffindbar", atTime := evaluation, recognisable := .yes, instructionsSought := .yes, receiverEntitled := .yes,
    receiverAbsentOrRefuses := .yes, loadingBillIssued := .no, instructionsGiven := .yes, carrierRisk := .no, receiverOrderedThirdParty := .yes,
    instructionsInTime := .no, measure := .sell, selectionCareful := .yes, perishable := .yes, unusable := .yes, unloaded := .yes,
    expenses := 150, claimed := 150, pinnedVersionApplies := .yes }

def payment : Payment :=
  { subject := "Fracht und Aufwendungen", atTime := evaluation, delivered := .yes, freight := 1200, expensesForGoods := .yes,
    mayConsiderNecessary := .yes, expenses := 70, claimedExpenses := 70, impossible := .yes, senderRisk := .yes, acceptanceDefault := .no,
    saved := 200, claimedFreight := 1000, endedEarly := .yes, interest := .yes, distanceDone := 300, distanceTotal := 500,
    delayInTransport := .yes, delaySenderRisk := .yes, quantityAgreed := .yes, inWaybill := .yes, reservedForLackOfMeans := .yes,
    statedQuantity := 20, unitPrice := 50, pinnedVersionApplies := .yes }

def receiver : Receiver :=
  { subject := "Ablieferung an den Empfänger", atTime := evaluation, arrived := .yes, demandsDelivery := .yes, offersPerformance := .yes,
    damagedLateOrLost := .yes, suesInOwnName := .yes, senderStillAuthorised := .yes, waybillIssued := .yes, waybillPresented := .yes,
    waybillShowsFreight := .yes, waybillAmount := 800, outstanding := 1000, agreedFreight := 1000, charge := .loadTimeStanding,
    chargeAmount := 90, claimedCharge := 90, notifiedAtDelivery := .yes, claimed := 800, receiverPaid := .no, pinnedVersionApplies := .yes }

def cod : CashOnDelivery :=
  { subject := "Nachnahme über 2.000 Euro", atTime := evaluation, agreed := .yes, otherFormAgreed := .no, tender := .cash,
    collected := .yes, deliveredWithoutCollection := .yes, codAmount := 2000, damage := 3000, claimed := 2000, pinnedVersionApplies := .yes }

theorem scope_applies_only_to_land_air_water_carriage_of_a_commercial_business :
    contract.applies.established ∧ contract.supplement.established ∧
    !({ contract with transport := .sea } : Contract).applies.established ∧
    !({ contract with commercialOperation := .no } : Contract).applies.established ∧
    !({ contract with merchantSetupRequired := .yes } : Contract).supplement.established ∧
    !({ contract with firstSectionNorm := 349 } : Contract).supplement.established ∧
    ({ contract with firstSectionNorm := 351 } : Contract).supplement.established := by
  decide +kernel

theorem the_waybill_needs_all_details_three_originals_and_a_valid_signature :
    waybill.demand.established ∧ waybill.originalsSigned.established ∧ waybill.facsimile.established ∧ waybill.electronicBill.established ∧
    !({ waybill with details := [1, 2, 3] } : Waybill).demand.established ∧
    !({ waybill with originals := 2 } : Waybill).originalsSigned.established ∧
    !({ waybill with signature := .missing } : Waybill).originalsSigned.established ∧
    !({ waybill with signature := .handwritten } : Waybill).facsimile.established ∧
    !({ waybill with integral := .no } : Waybill).electronicBill.established := by
  decide +kernel

theorem a_reasoned_reservation_removes_the_presumption_but_not_the_proof :
    proof.proof.established ∧ proof.condition.established ∧ !proof.reserved.established ∧
    ({ proof with reservation := .yes } : Proof).reserved.established ∧
    !({ proof with reservation := .yes } : Proof).condition.established ∧
    ({ proof with reservation := .yes } : Proof).proof.established ∧
    !({ proof with counterProof := .yes } : Proof).proof.established ∧
    proof.checkCost.established ∧ !({ proof with claimedExpenses := 50 } : Proof).checkCost.established := by
  decide +kernel

theorem dead_freight_is_a_third_and_the_actual_claim_nets_out_savings :
    termination.actual = 900 ∧ termination.dead = 300 ∧
    termination.nr1.established ∧ !termination.nr2.established ∧
    ({ termination with election := .deadFreight, claimed := 300 } : Termination).nr2.established ∧
    !({ termination with election := .deadFreight, claimed := 300, carrierRisk := .yes } : Termination).nr2.established ∧
    ({ termination with election := .deadFreight, claimed := 300, carrierRisk := .yes } : Termination).deadBarred.established ∧
    ({ termination with carrierRisk := .yes, interest := .no } : Termination).actualBarred.established ∧
    !({ termination with carrierRisk := .yes, interest := .no } : Termination).nr1.established ∧
    termination.loaded.established ∧ termination.tolerate.established ∧
    ({ termination with carrierRisk := .yes } : Termination).carrierUnloads.established ∧
    !({ termination with carrierRisk := .yes } : Termination).loaded.established := by
  decide +kernel

theorem partial_carriage_and_loading_deadlines_follow_the_statute :
    partialLoad.full = 880 ∧ partialLoad.claim.established ∧ partialLoad.security.established ∧
    !({ partialLoad with claimed := 1080 } : PartialLoad).claim.established ∧
    ({ partialLoad with carrierRisk := .yes, claimed := 600 } : PartialLoad).risk.established ∧
    !({ partialLoad with carrierRisk := .yes, claimed := 600 } : PartialLoad).claim.established ∧
    deadline.terminate.established ∧ !deadline.partialStart.established ∧
    !({ deadline with graceExpired := .no } : Deadline).terminate.established ∧
    ({ deadline with carrierRisk := .yes } : Deadline).barred.established ∧
    !({ deadline with carrierRisk := .yes } : Deadline).terminate.established ∧
    ({ deadline with graceSet := .no, refusal := .yes } : Deadline).refused.established := by
  decide +kernel

theorem freight_is_prorated_kept_with_savings_or_lost_with_the_impossibility :
    payment.share = 720 ∧ payment.retained.established ∧ payment.credited.established ∧ !payment.lapses.established ∧
    ({ payment with senderRisk := .no, claimedFreight := 0 } : Payment).lapses.established ∧
    !({ payment with senderRisk := .no, claimedFreight := 0 } : Payment).retained.established ∧
    ({ payment with claimedFreight := 720 } : Payment).proportional.established ∧
    !({ payment with claimedFreight := 600 } : Payment).proportional.established ∧
    ({ payment with claimedFreight := 1000 } : Payment).quantity.established ∧
    !({ payment with claimedFreight := 900 } : Payment).quantity.established := by
  decide +kernel

theorem liability_caps_apply_to_papers_instructions_and_cash_on_delivery :
    papers.capped = 5000 ∧ papers.cap.established ∧ !({ papers with claimed := 9000 } : Papers).cap.established ∧
    !({ papers with unavoidable := .yes } : Papers).responsible.established ∧
    disposal.liability.established ∧ !({ disposal with claimedLiability := 4000 } : Disposal).liability.established ∧
    cod.capped = 2000 ∧ cod.liability.established ∧ !({ cod with claimed := 3000 } : CashOnDelivery).liability.established ∧
    ({ cod with damage := 1500, claimed := 1500 } : CashOnDelivery).liability.established := by
  decide +kernel

theorem the_receiver_pays_up_to_the_waybill_and_needs_a_notice_for_demurrage :
    receiver.capShown = 800 ∧ receiver.waybillFreight.established ∧ !receiver.agreed.established ∧
    ({ receiver with waybillPresented := .no, claimed := 1000 } : Receiver).agreed.established ∧
    !({ receiver with waybillPresented := .no, claimed := 1000, agreedFreightUnreasonable := .yes } : Receiver).agreed.established ∧
    receiver.standing.established ∧ !({ receiver with notifiedAtDelivery := .no } : Receiver).standing.established ∧
    ({ receiver with notifiedAtDelivery := .no } : Receiver).noticeLacking.established ∧
    ({ receiver with charge := .otherStanding, notifiedAtDelivery := .no } : Receiver).standing.established := by
  decide +kernel

theorem sender_duties_demurrage_and_strict_liability_follow_the_facts :
    danger.noticeGiven.established ∧ !danger.noticeMissing.established ∧
    ({ danger with timely := .no } : Danger).noticeMissing.established ∧
    danger.measure.established ∧ danger.cost.established ∧
    !({ danger with carrierKnew := .yes } : Danger).measure.established ∧
    packing.packed.established ∧ ({ packing with packedProtectively := .no } : Packing).packBreach.established ∧
    !({ packing with loadUnit := false } : Packing).stowed.established ∧
    loading.standing = 120 ∧ loading.demurrage.established ∧ !loading.noExtra.established ∧
    !({ loading with waitByAgreement := .no, waitOutsideCarrierRisk := .no } : Loading).demurrage.established ∧
    liability.strict.established ∧
    ({ liability with carrierContributed := .yes, carrierShare := 30, claimed := 1400 } : SenderLiability).contribution.established ∧
    !({ liability with consumer := .yes } : SenderLiability).strict.established ∧
    ({ liability with consumer := .yes, senderAtFault := .no } : SenderLiability).consumerNoFault.established ∧
    ({ liability with consumer := .yes, senderAtFault := .yes } : SenderLiability).consumerFault.established := by
  decide +kernel

theorem instructions_and_hindrances_follow_who_holds_the_right_of_disposal :
    disposal.dispose.established ∧ disposal.follow.established ∧ !disposal.mayRefuse.established ∧
    ({ disposal with disadvantage := .yes } : Disposal).mayRefuse.established ∧
    ({ disposal with arrived := .yes } : Disposal).ends.established ∧
    !({ disposal with arrived := .yes } : Disposal).dispose.established ∧
    receiverDisposal.receiverDispose.established ∧ receiverDisposal.third.established ∧
    disposal.costs.established ∧ !({ disposal with claimed := 100 } : Disposal).costs.established ∧
    hindrance.sale.established ∧ hindrance.costs.established ∧ hindrance.senderHolder.established ∧
    !({ hindrance with carrierRisk := .yes } : Hindrance).costs.established ∧
    ({ hindrance with measure := .destroy } : Hindrance).destroy.established ∧
    ({ hindrance with measure := .thirdParty } : Hindrance).careful.established ∧
    ({ hindrance with measure := .thirdParty, selectionCareful := .no } : Hindrance).carelessSelection.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-carriage-contract-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen und Verursachungsfragen werden als Belege oder Eingaben übernommen; Beträge sind ganze Euro, angemessene Vergütungen sind als Stundensatz oder Anteil eingegeben."]⟩

def cases : List PackageCase := [
  mk "contract" "Ein Frachtvertrag über eine Straßenbeförderung eines Gewerbetreibenden." evaluation contract.findings,
  mk "contract-sea" "Das Gut wird auf See befördert; das Frachtgeschäft nach den §§ 407 ff. gilt nicht."
    evaluation ({ contract with transport := .sea } : Contract).findings,
  mk "contract-small" "Ein Kleinunternehmer ohne kaufmännischen Betrieb: Der Erste Abschnitt gilt ergänzend, die §§ 348 bis 350 nicht."
    evaluation ({ contract with merchantSetupRequired := .no, firstSectionNorm := 349 } : Contract).findings,
  mk "waybill" "Ein vollständiger Frachtbrief mit gestempelter Unterschrift und ein gleichwertiger elektronischer Frachtbrief." evaluation waybill.findings,
  mk "waybill-incomplete" "Der Frachtbrief hat nur zwei Originale, fehlende Angaben und keine Unterschrift."
    evaluation ({ waybill with details := [1, 2], originals := 2, signature := .missing, electronic := .no } : Waybill).findings,
  mk "proof" "Der beiderseits unterzeichnete Frachtbrief beweist Vertrag und Übernahme; die Überprüfung des Gewichts wird ersetzt."
    evaluation proof.findings,
  mk "proof-reserved" "Der Frachtführer hat einen begründeten Vorbehalt eingetragen; die Vermutung entfällt, der Nachweis bleibt."
    evaluation ({ proof with reservation := .yes } : Proof).findings,
  mk "proof-rebutted" "Das Gegenteil ist bewiesen; der Frachtbrief beweist nichts mehr."
    evaluation ({ proof with counterProof := .yes } : Proof).findings,
  mk "danger" "Der Absender teilt die Gefahr rechtzeitig mit; der Frachtführer lädt das Gut dennoch aus und verlangt Ersatz."
    evaluation ({ danger with carrierKnew := .no } : Danger).findings,
  mk "danger-silent" "Der Absender teilt die Gefahr nicht mit; der Frachtführer darf das Gut ausladen und seine Aufwendungen verlangen."
    evaluation ({ danger with textForm := .no } : Danger).findings,
  mk "danger-known" "Dem Frachtführer war die Gefahr bei Übernahme bekannt; er darf nicht ersatzfrei ausladen."
    evaluation ({ danger with carrierKnew := .yes } : Danger).findings,
  mk "packing" "Der Absender verpackt, staut und kennzeichnet das Gut ordnungsgemäß." evaluation packing.findings,
  mk "packing-breach" "Das Gut ist unverpackt, ungesichert im Lademittel und nicht gekennzeichnet."
    evaluation ({ packing with packedProtectively := .no, stowedSecurely := .no, marked := .no } : Packing).findings,
  mk "loading" "Der Frachtführer wartet drei Stunden über die Ladezeit hinaus und verlangt Standgeld nach Stundensatz." evaluation loading.findings,
  mk "loading-extra" "Der Frachtführer verlangt eine Vergütung, obwohl er nicht über die Ladezeit hinaus gewartet hat."
    evaluation ({ loading with waitedHours := 2, claimedExtra := 50, claimedStanding := 0 } : Loading).findings,
  mk "loading-within" "Der Frachtführer wartet nicht über die Ladezeit hinaus und verlangt nichts."
    evaluation ({ loading with waitedHours := 2, claimedStanding := 0 } : Loading).findings,
  mk "papers" "Zollpapiere gehen verloren; der Frachtführer haftet nur bis zum Betrag bei Verlust des Gutes." evaluation papers.findings,
  mk "papers-missing" "Der Absender stellt die Zollpapiere nicht zur Verfügung; der Frachtführer ist entlastet."
    evaluation ({ papers with senderProvided := .no, carrierLostOrMisused := .yes, unavoidable := .yes } : Papers).findings,
  mk "liability" "Der Absender haftet ohne Verschulden für ungenügende Verpackung." evaluation liability.findings,
  mk "liability-contributory" "Der Frachtführer hat zu 30 Prozent zum Schaden beigetragen."
    evaluation ({ liability with carrierContributed := .yes, carrierShare := 30, claimed := 1400 } : SenderLiability).findings,
  mk "liability-consumer" "Ein Verbraucher haftet nur bei Verschulden; hier trifft ihn keines."
    evaluation ({ liability with consumer := .yes, senderAtFault := .no } : SenderLiability).findings,
  mk "liability-consumer-fault" "Ein Verbraucher verpackt schuldhaft ungenügend und haftet."
    evaluation ({ liability with consumer := .yes, senderAtFault := .yes } : SenderLiability).findings,
  mk "termination" "Der Absender kündigt; der Frachtführer rechnet seine Fracht nach Abzug der Ersparnis ab, das Gut ist bereits verladen."
    evaluation termination.findings,
  mk "termination-dead" "Der Frachtführer verlangt ein Drittel der Fracht als Fautfracht."
    evaluation ({ termination with election := .deadFreight, claimed := 300 } : Termination).findings,
  mk "termination-carrier-risk" "Die Kündigung beruht auf Gründen aus dem Risikobereich des Frachtführers; ohne Interesse am Transport entfällt jeder Anspruch."
    evaluation ({ termination with carrierRisk := .yes, interest := .no, claimed := 0 } : Termination).findings,
  mk "partial" "Das Gut wird nur teilweise verladen; der Frachtführer erhält die volle Fracht abzüglich der Ersatzfracht."
    evaluation partialLoad.findings,
  mk "partial-carrier-risk" "Die Teilverladung beruht auf dem Risikobereich des Frachtführers; er erhält nur die Fracht für das beförderte Gut."
    evaluation ({ partialLoad with carrierRisk := .yes, claimed := 600 } : PartialLoad).findings,
  mk "deadline" "Die Ladezeit läuft ab, die Frist verstreicht ohne Verladung; der Frachtführer kündigt." evaluation deadline.findings,
  mk "deadline-partial" "Nach Fristablauf ist das Gut nur teilweise verladen."
    evaluation ({ deadline with nothingLoaded := .no, partlyLoaded := .yes } : Deadline).findings,
  mk "deadline-refusal" "Der Absender weigert sich ernsthaft und endgültig; eine Fristsetzung ist entbehrlich."
    evaluation ({ deadline with graceSet := .no, graceExpired := .no, refusal := .yes } : Deadline).findings,
  mk "deadline-unreasonable" "Besondere Umstände machen die Fortsetzung unzumutbar."
    evaluation ({ deadline with graceSet := .no, graceExpired := .no, unreasonable := .yes } : Deadline).findings,
  mk "deadline-carrier-risk" "Die Ladezeit wurde wegen des Frachtführers nicht eingehalten; ihm stehen die Rechte nicht zu."
    evaluation ({ deadline with carrierRisk := .yes } : Deadline).findings,
  mk "disposal" "Der Absender weist die Umleitung an; der Frachtführer führt aus und verlangt Ersatz und Vorschuss." evaluation disposal.findings,
  mk "disposal-late" "Der Absender weist erst nach Ankunft des Gutes an; sein Verfügungsrecht ist erloschen."
    evaluation ({ disposal with arrived := .yes } : Disposal).findings,
  mk "disposal-refused" "Die Ausführung würde den Betrieb beeinträchtigen; der Frachtführer lehnt ab und benachrichtigt nicht."
    evaluation ({ disposal with disadvantage := .yes, notified := .no, presented := .no } : Disposal).findings,
  mk "disposal-receiver" "Nach Ankunft weist der Empfänger an; das Verfügungsrecht des Absenders ist erloschen."
    evaluation receiverDisposal.findings,
  mk "hindrance" "Der Empfänger ist nicht auffindbar; der Frachtführer erlangt keine Weisung und verkauft verderbliches Gut."
    evaluation hindrance.findings,
  mk "hindrance-third" "Der Frachtführer vertraut das Gut einem Dritten an, den er nicht sorgfältig ausgewählt hat."
    evaluation ({ hindrance with measure := .thirdParty, selectionCareful := .no, perishable := .no } : Hindrance).findings,
  mk "hindrance-destroy" "Das unverwertbare Gut wird vernichtet."
    evaluation ({ hindrance with measure := .destroy } : Hindrance).findings,
  mk "hindrance-third-careful" "Der Frachtführer wählt den Verwahrer sorgfältig aus."
    evaluation ({ hindrance with measure := .thirdParty } : Hindrance).findings,
  mk "hindrance-carrier-risk" "Das Hindernis liegt im Risikobereich des Frachtführers; er erhält keinen Ersatz."
    evaluation ({ hindrance with carrierRisk := .yes } : Hindrance).findings,
  mk "payment-sender-risk" "Die Beförderung wird aus Gründen im Risikobereich des Absenders unmöglich; der Frachtführer behält die Fracht."
    evaluation payment.findings,
  mk "payment-impossible" "Die Beförderung wird ohne Verantwortung des Absenders unmöglich; die Fracht entfällt."
    evaluation ({ payment with senderRisk := .no, claimedFreight := 0, delivered := .no } : Payment).findings,
  mk "payment-proportional" "Die Beförderung endet nach 300 von 500 Kilometern; gebührt ist die anteilige Fracht."
    evaluation ({ payment with claimedFreight := 720, impossible := .no } : Payment).findings,
  mk "receiver" "Der Empfänger zahlt die noch geschuldete Fracht bis zum Betrag im Frachtbrief und das mitgeteilte Standgeld."
    evaluation receiver.findings,
  mk "receiver-no-waybill" "Der Frachtbrief wird nicht vorgelegt; der Empfänger zahlt die vereinbarte Fracht."
    evaluation ({ receiver with waybillPresented := .no, claimed := 1000 } : Receiver).findings,
  mk "receiver-unnotified" "Das Standgeld wurde bei Ablieferung nicht mitgeteilt; der Empfänger schuldet es nicht."
    evaluation ({ receiver with notifiedAtDelivery := .no } : Receiver).findings,
  mk "cod" "Die Nachnahme wird in bar eingezogen; der Betrag gilt als dem Absender zugewandt." evaluation cod.findings,
  mk "cod-missed" "Der Frachtführer liefert ohne Einziehung ab und haftet bis zur Höhe der Nachnahme."
    evaluation { cod with collected := .no, tender := .other }.findings
]

end Examples

def package : Package :=
  ⟨"carriage-contract", "Frachtvertrag nach §§ 407–422 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CarriageContract
