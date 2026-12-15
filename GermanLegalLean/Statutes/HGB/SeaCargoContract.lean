import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.SeaCargoContract

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 481
abbrev carrierSource := "hgb.481.1.1.carrier-carries-by-sea-and-delivers"
abbrev freightSource := "hgb.481.2.1.shipper-pays-agreed-freight"
abbrev appliesSource := "hgb.481.3.1.title-applies-to-commercial-carriage"
abbrev supplementSource := "hgb.481.3.2.first-section-applies-to-small-carriers"
-- § 482
abbrev detailsSource := "hgb.482.1.1.shipper-gives-necessary-details-before-handover"
abbrev textFormSource := "hgb.482.1.2.measure-count-weight-marks-and-kind-in-text-form"
abbrev thirdDetailsSource := "hgb.482.2.1.carrier-demands-details-from-third-party-handing-over"
-- § 483
abbrev dangerNoticeSource := "hgb.483.1.1.shipper-and-third-notify-danger-in-text-form"
abbrev unwittingSource := "hgb.483.2.1.unwitting-carrier-may-unload-store-return-or-destroy"
abbrev knowingSource := "hgb.483.2.2.informed-carrier-acts-only-if-ship-or-cargo-endangered"
abbrev dangerExpensesSource := "hgb.483.3.1.carrier-recovers-necessary-expenses"
-- § 484
abbrev packSource := "hgb.484.1.1.shipper-packs-goods-protectively"
abbrev stowSource := "hgb.484.1.2.shipper-stows-securely-in-load-unit"
abbrev markSource := "hgb.484.1.3.shipper-marks-goods"
-- § 485
abbrev seaworthySource := "hgb.485.1.1.carrier-ensures-seaworthiness"
abbrev cargoworthySource := "hgb.485.1.2.carrier-ensures-cargo-worthiness"
-- § 486
abbrev timelySource := "hgb.486.1.1.shipper-delivers-within-agreed-time"
abbrev receiptSource := "hgb.486.1.2.carrier-issues-receipt-in-text-form-on-demand"
abbrev receiptBillSource := "hgb.486.1.3.receipt-may-be-in-bill-of-lading-or-sea-waybill"
abbrev loadSource := "hgb.486.2.1.carrier-loads-stows-secures-and-discharges"
abbrev transshipSource := "hgb.486.3.1.carrier-may-transship-container"
abbrev deckShipperSource := "hgb.486.4.1.deck-loading-needs-shippers-consent"
abbrev deckLoaderSource := "hgb.486.4.2.deck-loading-under-bill-needs-loaders-consent"
abbrev deckExceptionSource := "hgb.486.4.3.deck-fit-load-unit-needs-no-consent"
-- § 487
abbrev docsSource := "hgb.487.1.1.shipper-provides-documents-and-information"
abbrev docLiabilitySource := "hgb.487.2.1.carrier-answers-for-loss-or-misuse-of-documents"
abbrev docCapSource := "hgb.487.2.2.liability-capped-at-loss-of-goods"
abbrev docDeviationSource := "hgb.487.2.3.deviation-needs-individual-negotiation"
abbrev docBillSource := "hgb.487.2.4.bill-clause-ineffective-against-third-parties"
-- § 488
abbrev shipperCauseSource := "hgb.488.1.1.shipper-compensates-damage-from-listed-breaches"
abbrev shipperExemptSource := "hgb.488.1.2.shipper-exempt-if-not-responsible"
abbrev thirdCauseSource := "hgb.488.2.1.third-party-compensates-wrong-details-or-silence-on-danger"
abbrev thirdExemptSource := "hgb.488.2.2.third-party-exempt-if-not-responsible"
abbrev billStrictSource := "hgb.488.3.1.bill-issued-strict-liability-for-details-and-danger"
abbrev ownStatementsSource := "hgb.488.3.2.each-liable-only-for-own-statements"
abbrev contributionSource := "hgb.488.4.1.carriers-contribution-reduces-claim"
abbrev exclusionSource := "hgb.488.5.1.exclusion-needs-individual-negotiation"
abbrev limitSource := "hgb.488.5.2.amount-may-be-limited-by-standard-terms"
-- § 489
abbrev terminateSource := "hgb.489.1.1.shipper-may-terminate-at-any-time"
abbrev actualSource := "hgb.489.2.nr1.freight-and-expenses-less-savings"
abbrev deadFreightSource := "hgb.489.2.nr2.one-third-dead-freight"
abbrev deadBarredSource := "hgb.489.2.2.1.no-dead-freight-if-carrier-risk"
abbrev actualBarredSource := "hgb.489.2.2.2.no-claim-if-carrier-risk-and-no-interest"
abbrev loadedSource := "hgb.489.3.1.measures-for-loaded-goods-at-shippers-cost"
abbrev loadedCarrierSource := "hgb.489.3.2.carrier-bears-cost-if-carrier-risk"
-- § 490
abbrev graceSource := "hgb.490.1.1.carrier-sets-grace-period"
abbrev graceTerminateSource := "hgb.490.2.1.carrier-terminates-after-grace-period"
abbrev partialSource := "hgb.490.3.1.carrier-carries-loaded-part-for-full-freight"
abbrev substituteSource := "hgb.490.3.2.substitute-freight-is-deducted"
abbrev partialSecuritySource := "hgb.490.3.3.carrier-may-demand-other-security"
abbrev refusalSource := "hgb.490.4.1.rights-without-grace-period-on-refusal"
abbrev unreasonableSource := "hgb.490.4.2.termination-without-grace-period-if-unreasonable"
abbrev graceRiskSource := "hgb.490.5.1.no-rights-if-carrier-risk"
-- § 491
abbrev disposalSource := "hgb.491.1.1.shipper-may-dispose-of-goods"
abbrev kindSource := "hgb.491.1.2.stop-redirect-or-other-consignee"
abbrev followSource := "hgb.491.1.3.carrier-must-follow-only-without-disadvantage"
abbrev instructionCostSource := "hgb.491.1.4.expenses-remuneration-and-advance"
abbrev disposalEndsSource := "hgb.491.2.1.shippers-right-ends-on-arrival"
abbrev consigneeDisposalSource := "hgb.491.2.2.consignee-disposes-after-arrival"
abbrev consigneeCostSource := "hgb.491.2.3.consignee-pays-expenses-and-remuneration"
abbrev presentationSource := "hgb.491.3.1.dispose-only-against-sea-waybill-copy"
abbrev noticeSource := "hgb.491.4.1.carrier-notifies-refusal"
abbrev instructionLiabilitySource := "hgb.491.5.1.carrier-liable-for-execution-without-sea-waybill"
abbrev instructionCapSource := "hgb.491.5.2.liability-capped-at-loss-of-goods"
abbrev instructionDeviationSource := "hgb.491.5.3.deviation-needs-individual-negotiation"
-- § 492
abbrev seekSource := "hgb.492.1.1.carrier-seeks-instructions"
abbrev shipperHolderSource := "hgb.492.1.2.shipper-entitled-if-consignee-absent-or-refuses"
abbrev hindranceClaimSource := "hgb.492.1.3.claims-if-hindrance-outside-carrier-risk"
abbrev consigneeThirdSource := "hgb.492.2.1.consignee-takes-shippers-place"
abbrev bestMeasureSource := "hgb.492.3.1.carrier-takes-best-measures"
abbrev thirdKeepSource := "hgb.492.3.2.liable-only-for-careful-selection"
abbrev saleSource := "hgb.492.3.3.sale-of-perishable-or-uneconomic-goods"
abbrev destroySource := "hgb.492.3.4.unusable-goods-may-be-destroyed"
abbrev endsSource := "hgb.492.3.5.carriage-ends-on-discharge"
abbrev measureCostSource := "hgb.492.4.1.expenses-and-remuneration-unless-carrier-risk"
-- § 493
abbrev dueSource := "hgb.493.1.1.freight-due-on-delivery"
abbrev expensesSource := "hgb.493.1.2.necessary-expenses-on-top"
abbrev impossibleSource := "hgb.493.2.1.freight-lapses-if-carriage-impossible"
abbrev proportionalSource := "hgb.493.2.2.proportional-freight-on-premature-end"
abbrev retainedSource := "hgb.493.3.1.freight-kept-if-impossibility-in-shipper-risk"
abbrev savingsSource := "hgb.493.3.2.savings-are-credited"
abbrev delaySource := "hgb.493.4.1.reasonable-remuneration-for-delay"
abbrev quantitySource := "hgb.493.5.1.document-quantity-presumed-correct"
abbrev quantityReservedSource := "hgb.493.5.2.presumption-despite-reservation-for-lack-of-means"
-- § 494
abbrev consigneeRightSource := "hgb.494.1.1.consignee-demands-delivery"
abbrev consigneeSuesSource := "hgb.494.1.2.consignee-sues-in-own-name"
abbrev consigneePaysSource := "hgb.494.2.1.consignee-pays-freight-shown-in-document"
abbrev consigneeAgreedSource := "hgb.494.2.2.consignee-pays-agreed-freight-otherwise"
abbrev consigneeDelaySource := "hgb.494.3.1.consignee-pays-delay-remuneration-if-notified"
abbrev shipperStaysSource := "hgb.494.4.1.shipper-stays-liable"
-- § 495
abbrev lienSource := "hgb.495.1.1.lien-on-goods-for-claims-from-the-contract"
abbrev lienOtherSource := "hgb.495.1.2.lien-on-shippers-goods-for-undisputed-claims-from-other-contracts"
abbrev lienDocsSource := "hgb.495.1.3.lien-extends-to-accompanying-documents"
abbrev lienPossessionSource := "hgb.495.2.1.lien-lasts-while-carrier-has-possession"
abbrev lienAfterSource := "hgb.495.3.1.lien-survives-delivery-if-sued-within-ten-days"
abbrev lienThreatSource := "hgb.495.4.1.threat-of-sale-goes-to-entitled-consignee"
abbrev lienThreatShipperSource := "hgb.495.4.2.threat-of-sale-goes-to-shipper-if-consignee-absent"
-- § 496
abbrev succExerciseSource := "hgb.496.1.1.last-carrier-exercises-prior-carriers-rights"
abbrev succLienSource := "hgb.496.1.2.prior-lien-lasts-as-long-as-last-carriers"
abbrev succTransferSource := "hgb.496.2.1.claim-and-lien-pass-to-satisfying-successor"
abbrev succForwarderSource := "hgb.496.3.1.forwarder-has-the-same-rights"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

def lesser (a b : Nat) : Nat := if a < b then a else b

/-! ### § 481: Hauptpflichten, Anwendungsbereich -/

structure Contract where
  subject : String
  atTime : Moment
  /-- Das Gut wird mit einem Schiff über See befördert. -/
  bySea : Bool := true
  carriesAndDelivers : Evidence := .unknown
  shipperPays : Evidence := .unknown
  commercialOperation : Evidence := .unknown
  merchantSetupRequired : Evidence := .unknown
  registeredUnderSection2 : Evidence := .unknown
  /-- Nummer der Vorschrift des Ersten Abschnitts des Vierten Buches, deren ergänzende Anwendung geprüft wird. -/
  firstSectionNorm : Nat := 346
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Contract.carrier (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierSource,
  .check "Das Gut wird mit einem Schiff über See befördert" a.bySea,
  .fact "Der Verfrachter hat sich verpflichtet, das Gut zum Bestimmungsort zu befördern und dort dem Empfänger abzuliefern" a.carriesAndDelivers [carrierSource]]

def Contract.freight (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies freightSource,
  .fact "Der Befrachter hat sich zur Zahlung der vereinbarten Fracht verpflichtet" a.shipperPays [freightSource]]

def Contract.applies (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies appliesSource,
  .check "Das Gut wird mit einem Schiff über See befördert" a.bySea,
  .fact "Die Beförderung gehört zum Betrieb eines gewerblichen Unternehmens" a.commercialOperation [appliesSource]]

/-- Die §§ 348 bis 350 sind ausgenommen. -/
def Contract.supplement (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies supplementSource,
  .check "Das Gut wird mit einem Schiff über See befördert" a.bySea,
  .fact "Die Beförderung gehört zum Betrieb eines gewerblichen Unternehmens" a.commercialOperation [supplementSource],
  .deny (.fact "Das Unternehmen erfordert nach Art oder Umfang einen kaufmännisch eingerichteten Geschäftsbetrieb" a.merchantSetupRequired [supplementSource]),
  .deny (.fact "Die Firma ist nach § 2 in das Handelsregister eingetragen" a.registeredUnderSection2 [supplementSource]),
  .check "Die geprüfte Vorschrift liegt nicht in den §§ 348 bis 350" (a.firstSectionNorm < 348 || 350 < a.firstSectionNorm)]

def Contract.findings (a : Contract) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "carrier" [carrierSource] "Der Verfrachter schuldet Beförderung über See und Ablieferung" a.carrier,
   b "freight" [freightSource] "Der Befrachter schuldet die vereinbarte Fracht" a.freight,
   b "applies" [appliesSource] "Die Vorschriften über den Stückgutfrachtvertrag gelten" a.applies,
   b "supplement" [supplementSource] "Die Vorschriften des Ersten Abschnitts gelten ergänzend" a.supplement]

/-! ### §§ 482, 483: Angaben zum Gut, gefährliches Gut -/

inductive Party where
  | shipper | third
  deriving BEq, DecidableEq, Repr

structure Details where
  subject : String
  atTime : Moment
  obligor : Party := .shipper
  /-- Ein vom Befrachter benannter Dritter übergibt das Gut. -/
  thirdHandsOver : Evidence := .unknown
  detailsBeforeHandover : Evidence := .unknown
  textFormDetails : Evidence := .unknown
  carrierDemands : Evidence := .unknown
  dangerous : Evidence := .unknown
  dangerTextForm : Evidence := .unknown
  dangerTimely : Evidence := .unknown
  /-- Dem Verfrachter, dem Kapitän oder dem Schiffsagenten war die Art der Gefahr bei Übernahme bekannt oder mitgeteilt. -/
  carrierKnew : Evidence := .unknown
  /-- Der Verfrachter hat das Gut ausgeladen, eingelagert, zurückbefördert, vernichtet oder unschädlich gemacht. -/
  measureTaken : Evidence := .unknown
  endangersShipOrCargo : Evidence := .unknown
  dangerFromCarrierFault : Evidence := .unknown
  /-- Der Dritte hat bei der Abladung unrichtige oder unvollständige Angaben gemacht. -/
  detailsWrong : Evidence := .unknown
  expenses : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Details.necessary (a : Details) : Guard := .all [
  sc a.subject a.pinnedVersionApplies detailsSource,
  .check "Der Befrachter ist der Pflichtige" (a.obligor == Party.shipper),
  .fact "Die für die Durchführung erforderlichen Angaben liegen vor der Übergabe vor" a.detailsBeforeHandover [detailsSource]]

def Details.textForm (a : Details) : Guard := .all [
  sc a.subject a.pinnedVersionApplies textFormSource,
  .check "Der Befrachter ist der Pflichtige" (a.obligor == Party.shipper),
  .fact "Maß, Zahl oder Gewicht sowie Merkzeichen und Art des Gutes sind in Textform angegeben" a.textFormDetails [textFormSource]]

def Details.thirdDemand (a : Details) : Guard := .all [
  sc a.subject a.pinnedVersionApplies thirdDetailsSource,
  .fact "Ein vom Befrachter benannter Dritter übergibt das Gut" a.thirdHandsOver [thirdDetailsSource],
  .fact "Der Verfrachter verlangt die Angaben nach § 482 Absatz 1 Satz 2" a.carrierDemands [thirdDetailsSource]]

def Details.dutyBinds (a : Details) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Es soll gefährliches Gut befördert werden" a.dangerous [source],
  .any [.check "Der Befrachter ist der Pflichtige" (a.obligor == Party.shipper),
        .fact "Ein vom Befrachter benannter Dritter übergibt das Gut" a.thirdHandsOver [source]]]

def Details.dangerNoticeGiven (a : Details) : Guard := .all [
  a.dutyBinds dangerNoticeSource,
  .fact "Die genaue Art der Gefahr ist in Textform mitgeteilt" a.dangerTextForm [dangerNoticeSource],
  .fact "Die Mitteilung erfolgte rechtzeitig" a.dangerTimely [dangerNoticeSource]]

def Details.dangerNoticeMissing (a : Details) : Guard := .all [
  a.dutyBinds dangerNoticeSource,
  .any [.deny (.fact "Die genaue Art der Gefahr ist in Textform mitgeteilt" a.dangerTextForm [dangerNoticeSource]),
        .deny (.fact "Die Mitteilung erfolgte rechtzeitig" a.dangerTimely [dangerNoticeSource])]]

def Details.unwitting (a : Details) : Guard := .all [
  sc a.subject a.pinnedVersionApplies unwittingSource,
  .fact "Es handelt sich um gefährliches Gut" a.dangerous [unwittingSource],
  .deny (.fact "Dem Verfrachter, dem Kapitän oder dem Schiffsagenten war die Art der Gefahr bei Übernahme bekannt oder mitgeteilt" a.carrierKnew [unwittingSource]),
  .fact "Der Verfrachter hat das Gut ausgeladen, eingelagert, zurückbefördert, vernichtet oder unschädlich gemacht" a.measureTaken [unwittingSource]]

def Details.knowing (a : Details) : Guard := .all [
  sc a.subject a.pinnedVersionApplies knowingSource,
  .fact "Es handelt sich um gefährliches Gut" a.dangerous [knowingSource],
  .fact "Dem Verfrachter, dem Kapitän oder dem Schiffsagenten war die Art der Gefahr bei Übernahme bekannt oder mitgeteilt" a.carrierKnew [knowingSource],
  .fact "Das Gut gefährdet Schiff oder Ladung" a.endangersShipOrCargo [knowingSource],
  .deny (.fact "Die Gefahr ist durch ein Verschulden des Verfrachters herbeigeführt" a.dangerFromCarrierFault [knowingSource]),
  .fact "Der Verfrachter hat das Gut ausgeladen, eingelagert, zurückbefördert, vernichtet oder unschädlich gemacht" a.measureTaken [knowingSource]]

def Details.expensesClaim (a : Details) : Guard := .all [
  a.unwitting,
  sc a.subject a.pinnedVersionApplies dangerExpensesSource,
  .any [.check "Der Befrachter ist der Pflichtige" (a.obligor == Party.shipper),
        .all [.fact "Ein vom Befrachter benannter Dritter übergibt das Gut" a.thirdHandsOver [dangerExpensesSource],
              .fact "Der Dritte hat bei der Abladung unrichtige oder unvollständige Angaben gemacht" a.detailsWrong [dangerExpensesSource]]],
  .check "Der Verfrachter verlangt die erforderlichen Aufwendungen" (a.claimed == a.expenses)]

def Details.findings (a : Details) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "necessary" [detailsSource] "Der Befrachter hat die erforderlichen Angaben vor der Übergabe gemacht" a.necessary,
   b "text-form" [textFormSource] "Der Befrachter hat Maß, Zahl oder Gewicht, Merkzeichen und Art in Textform angegeben" a.textForm,
   b "third-demand" [thirdDetailsSource] "Der Verfrachter kann die Angaben auch vom übergebenden Dritten verlangen" a.thirdDemand,
   b "danger-notice" [dangerNoticeSource] "Die Gefahr ist rechtzeitig in Textform mitgeteilt" a.dangerNoticeGiven,
   b "danger-missing" [dangerNoticeSource] "Die Mitteilungspflicht über die Gefahr ist verletzt" a.dangerNoticeMissing,
   b "unwitting" [unwittingSource] "Der ahnungslose Verfrachter darf ersatzfrei ausladen, einlagern, zurückbefördern oder vernichten" a.unwitting,
   b "knowing" [knowingSource] "Der unterrichtete Verfrachter darf nur bei Gefährdung von Schiff oder Ladung ersatzfrei handeln" a.knowing,
   b "expenses" [dangerExpensesSource] "Der Verfrachter erhält die erforderlichen Aufwendungen ersetzt" a.expensesClaim]

/-! ### § 484: Verpackung, Kennzeichnung -/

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
  .fact "Das Gut ist so verpackt, dass es und der Verfrachter geschützt sind" a.packedProtectively [packSource]]

def Packing.packBreach (a : Packing) : Guard := .all [
  sc a.subject a.pinnedVersionApplies packSource,
  .fact "Die Natur des Gutes erfordert eine Verpackung" a.natureRequiresPacking [packSource],
  .deny (.fact "Das Gut ist so verpackt, dass es und der Verfrachter geschützt sind" a.packedProtectively [packSource])]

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
  [b "packed" [packSource] "Der Befrachter hat die Verpackungspflicht erfüllt" a.packed,
   b "pack-breach" [packSource] "Der Befrachter hat die Verpackungspflicht verletzt" a.packBreach,
   b "stowed" [stowSource] "Der Befrachter hat das Gut im Lademittel beförderungssicher gestaut" a.stowed,
   b "stow-breach" [stowSource] "Der Befrachter hat die Stau- und Sicherungspflicht verletzt" a.stowBreach,
   b "marked" [markSource] "Der Befrachter hat das Gut gekennzeichnet" a.markedGoods,
   b "mark-breach" [markSource] "Der Befrachter hat die Kennzeichnungspflicht verletzt" a.markBreach]

/-! ### § 485: See- und Ladungstüchtigkeit -/

structure Ship where
  subject : String
  atTime : Moment
  seaworthyCondition : Evidence := .unknown
  properlyEquipped : Evidence := .unknown
  manned : Evidence := .unknown
  suppliesSufficient : Evidence := .unknown
  holdsSuitable : Evidence := .unknown
  otherCargoPartsSuitable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Ship.seaworthy (a : Ship) : Guard := .all [
  sc a.subject a.pinnedVersionApplies seaworthySource,
  .fact "Das Schiff ist in seetüchtigem Stand" a.seaworthyCondition [seaworthySource],
  .fact "Das Schiff ist gehörig eingerichtet und ausgerüstet" a.properlyEquipped [seaworthySource],
  .fact "Das Schiff ist gehörig bemannt" a.manned [seaworthySource],
  .fact "Das Schiff ist mit genügenden Vorräten versehen" a.suppliesSufficient [seaworthySource]]

def Ship.unseaworthy (a : Ship) : Guard := .all [
  sc a.subject a.pinnedVersionApplies seaworthySource,
  .any [.deny (.fact "Das Schiff ist in seetüchtigem Stand" a.seaworthyCondition [seaworthySource]),
        .deny (.fact "Das Schiff ist gehörig eingerichtet und ausgerüstet" a.properlyEquipped [seaworthySource]),
        .deny (.fact "Das Schiff ist gehörig bemannt" a.manned [seaworthySource]),
        .deny (.fact "Das Schiff ist mit genügenden Vorräten versehen" a.suppliesSufficient [seaworthySource])]]

def Ship.cargoworthy (a : Ship) : Guard := .all [
  sc a.subject a.pinnedVersionApplies cargoworthySource,
  .fact "Die Laderäume einschließlich Kühl- und Gefrierräume sind im erforderlichen Zustand" a.holdsSuitable [cargoworthySource],
  .fact "Alle anderen Teile des Schiffs, in oder auf denen Güter verladen werden, sind im erforderlichen Zustand" a.otherCargoPartsSuitable [cargoworthySource]]

def Ship.uncargoworthy (a : Ship) : Guard := .all [
  sc a.subject a.pinnedVersionApplies cargoworthySource,
  .any [.deny (.fact "Die Laderäume einschließlich Kühl- und Gefrierräume sind im erforderlichen Zustand" a.holdsSuitable [cargoworthySource]),
        .deny (.fact "Alle anderen Teile des Schiffs, in oder auf denen Güter verladen werden, sind im erforderlichen Zustand" a.otherCargoPartsSuitable [cargoworthySource])]]

def Ship.findings (a : Ship) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "seaworthy" [seaworthySource] "Das Schiff ist seetüchtig" a.seaworthy,
   b "unseaworthy" [seaworthySource] "Die Pflicht zur Seetüchtigkeit ist verletzt" a.unseaworthy,
   b "cargoworthy" [cargoworthySource] "Das Schiff ist ladungstüchtig" a.cargoworthy,
   b "uncargoworthy" [cargoworthySource] "Die Pflicht zur Ladungstüchtigkeit ist verletzt" a.uncargoworthy]

/-! ### § 486: Abladen, Verladen, Umladen, Löschen -/

structure Loading where
  subject : String
  atTime : Moment
  deliveredInTime : Evidence := .unknown
  receiptDemanded : Evidence := .unknown
  receiptTextForm : Evidence := .unknown
  receiptInBillOrWaybill : Evidence := .unknown
  /-- Aus den Umständen oder der Verkehrssitte ergibt sich etwas anderes. -/
  otherwise : Evidence := .unknown
  carrierLoads : Evidence := .unknown
  inContainer : Bool := false
  carrierTransships : Evidence := .unknown
  deckLoading : Bool := false
  billIssued : Evidence := .unknown
  shipperConsents : Evidence := .unknown
  loaderConsents : Evidence := .unknown
  inLoadUnit : Bool := false
  unitFitForDeck : Evidence := .unknown
  deckEquipped : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Loading.timely (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies timelySource,
  .fact "Der Befrachter hat das Gut innerhalb der vereinbarten Zeit abgeladen" a.deliveredInTime [timelySource]]

def Loading.receipt (a : Loading) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Ablader verlangt ein Empfangsbekenntnis" a.receiptDemanded [source],
  .fact "Der Verfrachter erteilt das Empfangsbekenntnis in Textform" a.receiptTextForm [source]]

def Loading.receiptInBill (a : Loading) : Guard := .all [
  a.receipt receiptBillSource,
  .fact "Das Empfangsbekenntnis steht in einem Konnossement oder Seefrachtbrief" a.receiptInBillOrWaybill [receiptBillSource]]

def Loading.carrierDuty (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadSource,
  .deny (.fact "Aus den Umständen oder der Verkehrssitte ergibt sich etwas anderes" a.otherwise [loadSource]),
  .fact "Der Verfrachter lädt, staut und sichert das Gut und löscht es" a.carrierLoads [loadSource]]

def Loading.transship (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies transshipSource,
  .check "Das Gut befindet sich in einem Container" a.inContainer,
  .fact "Der Verfrachter lädt den Container um" a.carrierTransships [transshipSource]]

def Loading.deckByShipper (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deckShipperSource,
  .check "Das Gut wird auf Deck verladen" a.deckLoading,
  .deny (.fact "Ein Konnossement ist ausgestellt" a.billIssued [deckShipperSource]),
  .fact "Der Befrachter hat zugestimmt" a.shipperConsents [deckShipperSource]]

def Loading.deckByLoader (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deckLoaderSource,
  .check "Das Gut wird auf Deck verladen" a.deckLoading,
  .fact "Ein Konnossement ist ausgestellt" a.billIssued [deckLoaderSource],
  .fact "Der Ablader hat zugestimmt" a.loaderConsents [deckLoaderSource]]

def Loading.deckException (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deckExceptionSource,
  .check "Das Gut wird auf Deck verladen" a.deckLoading,
  .check "Das Gut befindet sich in oder auf einem Lademittel" a.inLoadUnit,
  .fact "Das Lademittel ist für die Beförderung auf Deck tauglich" a.unitFitForDeck [deckExceptionSource],
  .fact "Das Deck ist für die Beförderung eines solchen Lademittels ausgerüstet" a.deckEquipped [deckExceptionSource]]

/-- Unzulässige Deckverladung: keine Zustimmung der danach maßgebenden Person und keine Ausnahme. -/
def Loading.deckUnlawful (a : Loading) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deckShipperSource,
  .check "Das Gut wird auf Deck verladen" a.deckLoading,
  .check "Die nach Konnossementslage erforderliche Zustimmung fehlt"
    (if a.billIssued == Evidence.yes then a.loaderConsents != Evidence.yes else a.shipperConsents != Evidence.yes),
  .check "Die Ausnahme für deckstaugliche Lademittel greift nicht"
    (!(a.inLoadUnit && a.unitFitForDeck == Evidence.yes && a.deckEquipped == Evidence.yes))]

def Loading.findings (a : Loading) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "timely" [timelySource] "Der Befrachter hat rechtzeitig abgeladen" a.timely,
   b "receipt" [receiptSource] "Der Verfrachter hat das Empfangsbekenntnis in Textform erteilt" (a.receipt receiptSource),
   b "receipt-bill" [receiptBillSource] "Das Empfangsbekenntnis steht im Konnossement oder Seefrachtbrief" a.receiptInBill,
   b "carrier-duty" [loadSource] "Der Verfrachter hat das Gut zu laden, zu stauen, zu sichern und zu löschen" a.carrierDuty,
   b "transship" [transshipSource] "Der Verfrachter darf den Container umladen" a.transship,
   b "deck-shipper" [deckShipperSource] "Die Deckverladung ist mit Zustimmung des Befrachters zulässig" a.deckByShipper,
   b "deck-loader" [deckLoaderSource] "Die Deckverladung ist mit Zustimmung des Abladers zulässig" a.deckByLoader,
   b "deck-exception" [deckExceptionSource] "Die Deckverladung ist ohne Zustimmung zulässig" a.deckException,
   b "deck-unlawful" [deckShipperSource, deckLoaderSource] "Die Deckverladung ist ohne Zustimmung unzulässig" a.deckUnlawful]

/-! ### § 487: Begleitpapiere -/

inductive Deviation where
  | none | extended | reduced
  deriving BEq, DecidableEq, Repr

structure Documents where
  subject : String
  atTime : Moment
  neededForOfficialTreatment : Evidence := .unknown
  shipperProvided : Evidence := .unknown
  carrierLostOrMisused : Evidence := .unknown
  /-- Der Schaden hätte durch die Sorgfalt eines ordentlichen Verfrachters nicht abgewendet werden können. -/
  unavoidable : Evidence := .unknown
  damage : Nat := 0
  goodsLossAmount : Nat := 0
  claimed : Nat := 0
  deviation : Deviation := .none
  negotiated : Evidence := .unknown
  /-- Die Haftungsminderung steht im Konnossement. -/
  inBill : Evidence := .unknown
  claimantIsThird : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Documents.duty (a : Documents) : Guard := .all [
  sc a.subject a.pinnedVersionApplies docsSource,
  .fact "Die Urkunden und Auskünfte sind für eine amtliche Behandlung vor der Ablieferung erforderlich" a.neededForOfficialTreatment [docsSource],
  .fact "Der Befrachter hat die Urkunden zur Verfügung gestellt und die Auskünfte erteilt" a.shipperProvided [docsSource]]

def Documents.responsible (a : Documents) : Guard := .all [
  sc a.subject a.pinnedVersionApplies docLiabilitySource,
  .fact "Die Urkunden gingen verloren oder wurden unrichtig verwendet" a.carrierLostOrMisused [docLiabilitySource],
  .deny (.fact "Die Sorgfalt eines ordentlichen Verfrachters hätte den Schaden nicht abgewendet" a.unavoidable [docLiabilitySource])]

def Documents.capped (a : Documents) : Nat := lesser a.damage a.goodsLossAmount

def Documents.cap (a : Documents) : Guard := .all [
  a.responsible,
  sc a.subject a.pinnedVersionApplies docCapSource,
  .check "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" (a.claimed == a.capped)]

def Documents.effectiveDeviation (a : Documents) : Guard := .all [
  sc a.subject a.pinnedVersionApplies docDeviationSource,
  .check "Die Haftung wird erweitert oder weiter verringert" (a.deviation != Deviation.none),
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [docDeviationSource]]

def Documents.ineffectiveDeviation (a : Documents) : Guard := .all [
  sc a.subject a.pinnedVersionApplies docDeviationSource,
  .check "Die Haftung wird erweitert oder weiter verringert" (a.deviation != Deviation.none),
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [docDeviationSource])]

def Documents.billClauseVoid (a : Documents) : Guard := .all [
  sc a.subject a.pinnedVersionApplies docBillSource,
  .check "Die Haftung wird weiter verringert" (a.deviation == Deviation.reduced),
  .fact "Die Bestimmung steht im Konnossement" a.inBill [docBillSource],
  .fact "Der Anspruchsteller ist ein Dritter" a.claimantIsThird [docBillSource]]

def Documents.findings (a : Documents) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "duty" [docsSource] "Der Befrachter hat die Urkunden und Auskünfte bereitgestellt" a.duty,
   b "responsible" [docLiabilitySource] "Der Verfrachter ist für den Schaden an den Urkunden verantwortlich" a.responsible,
   b "cap" [docCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.cap,
   b "deviation" [docDeviationSource] "Die abweichende Haftungsvereinbarung ist wirksam" a.effectiveDeviation,
   b "deviation-void" [docDeviationSource] "Die abweichende Haftungsvereinbarung ist unwirksam" a.ineffectiveDeviation,
   b "bill-clause" [docBillSource] "Die Minderung im Konnossement ist Dritten gegenüber unwirksam" a.billClauseVoid]

/-! ### § 488: Haftung des Befrachters und Dritter -/

inductive Cause where
  | details | dangerSilence | packing | papers | other
  deriving BEq, DecidableEq, Repr

inductive Liable where
  | shipper | third | loader
  deriving BEq, DecidableEq, Repr

structure ShipperLiability where
  subject : String
  atTime : Moment
  who : Liable := .shipper
  cause : Cause := .details
  caused : Evidence := .unknown
  /-- Die Pflichtverletzung ist nicht zu vertreten. -/
  notRepresented : Evidence := .unknown
  billIssued : Evidence := .unknown
  /-- Die Angaben zu Maß, Zahl, Gewicht oder Merkzeichen stehen im Konnossement (§ 515 Absatz 1 Nummer 8). -/
  inBill : Evidence := .unknown
  ownStatement : Evidence := .unknown
  carrierContributed : Evidence := .unknown
  /-- Mitwirkungsanteil des Verfrachters in Prozent. -/
  carrierShare : Nat := 0
  damage : Nat := 0
  claimed : Nat := 0
  exclusionAgreed : Evidence := .unknown
  negotiated : Evidence := .unknown
  standardTermLimit : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def ShipperLiability.listed (a : ShipperLiability) : Bool :=
  a.cause != Cause.other

def ShipperLiability.shipperLiable (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies shipperCauseSource,
  .check "Der Befrachter ist in Anspruch genommen" (a.who == Liable.shipper),
  .check "Die Ursache ist Angaben, Gefahrmitteilung, Verpackung, Kennzeichnung oder Urkunden" a.listed,
  .fact "Die Pflichtverletzung hat Schäden oder Aufwendungen verursacht" a.caused [shipperCauseSource],
  .check "Der Befrachter hat die Pflichtverletzung zu vertreten" (a.notRepresented != Evidence.yes)]

def ShipperLiability.shipperExempt (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies shipperExemptSource,
  .check "Der Befrachter ist in Anspruch genommen" (a.who == Liable.shipper),
  .check "Die Ursache ist Angaben, Gefahrmitteilung, Verpackung, Kennzeichnung oder Urkunden" a.listed,
  .fact "Der Befrachter hat die Pflichtverletzung nicht zu vertreten" a.notRepresented [shipperExemptSource]]

def ShipperLiability.thirdScope (a : ShipperLiability) : Bool :=
  a.who == Liable.third && (a.cause == Cause.details || a.cause == Cause.dangerSilence)

def ShipperLiability.thirdLiable (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies thirdCauseSource,
  .check "Der in § 482 Absatz 2 genannte Dritte macht unrichtige Angaben oder schweigt zur Gefahr" a.thirdScope,
  .fact "Die Pflichtverletzung hat Schäden oder Aufwendungen verursacht" a.caused [thirdCauseSource],
  .check "Der Dritte hat die Pflichtverletzung zu vertreten" (a.notRepresented != Evidence.yes)]

def ShipperLiability.thirdExempt (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies thirdExemptSource,
  .check "Der in § 482 Absatz 2 genannte Dritte macht unrichtige Angaben oder schweigt zur Gefahr" a.thirdScope,
  .fact "Der Dritte hat die Pflichtverletzung nicht zu vertreten" a.notRepresented [thirdExemptSource]]

def ShipperLiability.strictScope (a : ShipperLiability) : Bool :=
  (a.who == Liable.shipper || a.who == Liable.loader) && (a.cause == Cause.details || a.cause == Cause.dangerSilence)

def ShipperLiability.billStrict (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies billStrictSource,
  .fact "Ein Konnossement ist ausgestellt" a.billIssued [billStrictSource],
  .check "Befrachter oder Ablader haftet für Angaben oder Gefahrmitteilung" a.strictScope,
  .any [.check "Die Ursache ist die Gefahrmitteilung" (a.cause == Cause.dangerSilence),
        .fact "Die Angaben stehen im Konnossement" a.inBill [billStrictSource]],
  .fact "Die Unrichtigkeit hat Schäden oder Aufwendungen verursacht" a.caused [billStrictSource]]

/-- Ersatz nach Abzug des Mitwirkungsanteils; shortcut: ganze Euro, abgerundet. -/
def ShipperLiability.reduced (a : ShipperLiability) : Nat := a.damage * (100 - a.carrierShare) / 100

def ShipperLiability.ownOnly (a : ShipperLiability) : Guard := .all [
  a.billStrict,
  sc a.subject a.pinnedVersionApplies ownStatementsSource,
  .fact "Der Schaden entsteht aus den eigenen Angaben dieses Haftenden" a.ownStatement [ownStatementsSource]]

def ShipperLiability.notOwn (a : ShipperLiability) : Guard := .all [
  a.billStrict,
  sc a.subject a.pinnedVersionApplies ownStatementsSource,
  .deny (.fact "Der Schaden entsteht aus den eigenen Angaben dieses Haftenden" a.ownStatement [ownStatementsSource])]

def ShipperLiability.contribution (a : ShipperLiability) : Guard := .all [
  a.billStrict,
  sc a.subject a.pinnedVersionApplies contributionSource,
  .fact "Ein Verhalten des Verfrachters hat zu den Schäden beigetragen" a.carrierContributed [contributionSource],
  .check "Der Ersatz ist um den Anteil des Verfrachters gekürzt" (a.claimed == a.reduced)]

def ShipperLiability.exclusionValid (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies exclusionSource,
  .fact "Die Haftung ist durch Vereinbarung ausgeschlossen" a.exclusionAgreed [exclusionSource],
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [exclusionSource]]

def ShipperLiability.exclusionVoid (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies exclusionSource,
  .fact "Die Haftung ist durch Vereinbarung ausgeschlossen" a.exclusionAgreed [exclusionSource],
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [exclusionSource])]

def ShipperLiability.limitValid (a : ShipperLiability) : Guard := .all [
  sc a.subject a.pinnedVersionApplies limitSource,
  .fact "Die Entschädigung ist der Höhe nach durch vorformulierte Bedingungen beschränkt" a.standardTermLimit [limitSource],
  .deny (.fact "Die Haftung ist durch Vereinbarung ausgeschlossen" a.exclusionAgreed [limitSource])]

def ShipperLiability.findings (a : ShipperLiability) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "shipper" [shipperCauseSource] "Der Befrachter ersetzt Schäden und Aufwendungen" a.shipperLiable,
   b "shipper-exempt" [shipperExemptSource] "Der Befrachter ist mangels Vertretenmüssens befreit" a.shipperExempt,
   b "third" [thirdCauseSource] "Der Dritte ersetzt Schäden und Aufwendungen" a.thirdLiable,
   b "third-exempt" [thirdExemptSource] "Der Dritte ist mangels Vertretenmüssens befreit" a.thirdExempt,
   b "bill-strict" [billStrictSource] "Befrachter und Ablader haften auch ohne Verschulden" a.billStrict,
   b "own" [ownStatementsSource] "Der Haftende ersetzt den Schaden aus seinen eigenen Angaben" a.ownOnly,
   b "not-own" [ownStatementsSource] "Der Haftende ersetzt den Schaden aus fremden Angaben nicht" a.notOwn,
   b "contribution" [contributionSource] "Der Ersatz ist um den Anteil des Verfrachters gekürzt" a.contribution,
   b "exclusion" [exclusionSource] "Der Haftungsausschluss ist wirksam" a.exclusionValid,
   b "exclusion-void" [exclusionSource] "Der Haftungsausschluss ist unwirksam" a.exclusionVoid,
   b "limit" [limitSource] "Die Entschädigung darf durch vorformulierte Bedingungen der Höhe nach beschränkt werden" a.limitValid]

/-! ### §§ 489, 490: Kündigung durch den Befrachter, säumige Abladung -/

inductive Election where
  | actual | deadFreight
  deriving BEq, DecidableEq, Repr

structure Termination where
  subject : String
  atTime : Moment
  terminated : Evidence := .unknown
  freight : Nat := 0
  expenses : Nat := 0
  /-- Ersparte Aufwendungen, anderweitiger oder böswillig unterlassener Erwerb. -/
  saved : Nat := 0
  election : Election := .actual
  carrierRisk : Evidence := .unknown
  interest : Evidence := .unknown
  claimed : Nat := 0
  goodsLoaded : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Nr. 1; shortcut: ganze Euro, die Anrechnung kann den Anspruch nicht unter null senken. -/
def Termination.actual (a : Termination) : Nat := a.freight + a.expenses - a.saved

/-- Nr. 2: Fautfracht, abgerundet. -/
def Termination.dead (a : Termination) : Nat := a.freight / 3

def Termination.right (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies terminateSource,
  .fact "Der Befrachter kündigt den Stückgutfrachtvertrag" a.terminated [terminateSource]]

def Termination.nr1 (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies actualSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [actualSource],
  .check "Der Verfrachter wählt die Berechnung nach Nummer 1" (a.election == Election.actual),
  .check "Der Anspruch ist nicht nach Satz 2 entfallen" (!(a.carrierRisk == Evidence.yes && a.interest != Evidence.yes)),
  .check "Der Anspruch entspricht Fracht und Aufwendungen abzüglich Ersparnis" (a.claimed == a.actual)]

def Termination.nr2 (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deadFreightSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [deadFreightSource],
  .check "Der Verfrachter wählt die Fautfracht" (a.election == Election.deadFreight),
  .check "Die Kündigung beruht nicht auf Gründen aus dem Risikobereich des Verfrachters" (a.carrierRisk != Evidence.yes),
  .check "Der Anspruch beträgt ein Drittel der vereinbarten Fracht" (a.claimed == a.dead)]

def Termination.deadBarred (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deadBarredSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [deadBarredSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Verfrachters" a.carrierRisk [deadBarredSource]]

def Termination.actualBarred (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies actualBarredSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [actualBarredSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Verfrachters" a.carrierRisk [actualBarredSource],
  .deny (.fact "Die Beförderung ist für den Befrachter von Interesse" a.interest [actualBarredSource])]

def Termination.loaded (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadedSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [loadedSource],
  .fact "Vor der Kündigung wurde bereits Gut verladen" a.goodsLoaded [loadedSource],
  .check "Die Kündigung beruht nicht auf Gründen aus dem Risikobereich des Verfrachters" (a.carrierRisk != Evidence.yes)]

def Termination.carrierBears (a : Termination) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadedCarrierSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [loadedCarrierSource],
  .fact "Vor der Kündigung wurde bereits Gut verladen" a.goodsLoaded [loadedCarrierSource],
  .fact "Die Kündigung beruht auf Gründen aus dem Risikobereich des Verfrachters" a.carrierRisk [loadedCarrierSource]]

def Termination.findings (a : Termination) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "right" [terminateSource] "Der Befrachter hat den Vertrag wirksam gekündigt" a.right,
   b "nr1" [actualSource] "Der Verfrachter erhält Fracht und Aufwendungen abzüglich der Ersparnis" a.nr1,
   b "nr2" [deadFreightSource] "Der Verfrachter erhält ein Drittel der Fracht als Fautfracht" a.nr2,
   b "dead-barred" [deadBarredSource] "Der Anspruch auf Fautfracht entfällt" a.deadBarred,
   b "actual-barred" [actualBarredSource] "Der Anspruch nach Nummer 1 entfällt, weil die Beförderung ohne Interesse ist" a.actualBarred,
   b "loaded" [loadedSource] "Der Verfrachter kann Maßnahmen für das verladene Gut auf Kosten des Befrachters ergreifen" a.loaded,
   b "carrier-bears" [loadedCarrierSource] "Der Verfrachter trägt die Kosten der Maßnahmen" a.carrierBears]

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
  freight : Nat := 0
  expenses : Nat := 0
  /-- Fracht für das Gut, das mit demselben Schiff anstelle des nicht verladenen befördert wird. -/
  substitute : Nat := 0
  securityLost : Evidence := .unknown
  securityDemanded : Evidence := .unknown
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Deadline.missed (a : Deadline) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Befrachter bewirkt die Abladung nicht oder nicht vollständig innerhalb der vereinbarten Zeit" a.loadTimeMissed [source],
  .check "Die Säumnis beruht nicht auf Gründen aus dem Risikobereich des Verfrachters" (a.carrierRisk != Evidence.yes)]

def Deadline.setGrace (a : Deadline) : Guard := a.missed graceSource

def Deadline.terminate (a : Deadline) : Guard := .all [
  a.missed graceTerminateSource,
  .fact "Der Verfrachter hat eine angemessene Frist gesetzt" a.graceSet [graceTerminateSource],
  .any [.all [.fact "Die Frist ist abgelaufen" a.graceExpired [graceTerminateSource],
              .fact "Innerhalb der Frist wurde kein Gut abgeladen" a.nothingLoaded [graceTerminateSource]],
        .fact "Es ist offensichtlich, dass innerhalb der Frist nicht abgeladen wird" a.obviouslyNone [graceTerminateSource]]]

/-- Volle Fracht abzüglich Ersatzfracht zuzüglich Aufwendungen. -/
def Deadline.full (a : Deadline) : Nat := (a.freight - a.substitute) + a.expenses

def Deadline.partialBase (a : Deadline) (source : String) : Guard := .all [
  a.missed source,
  .fact "Der Verfrachter hat eine angemessene Frist gesetzt" a.graceSet [source],
  .fact "Die Frist ist abgelaufen" a.graceExpired [source],
  .fact "Das Gut wurde nur teilweise abgeladen" a.partlyLoaded [source]]

def Deadline.partialClaim (a : Deadline) : Guard := .all [
  a.partialBase partialSource,
  .check "Der Anspruch ist die volle Fracht zuzüglich Aufwendungen für das Fehlen des Gutes" (a.claimed == a.freight + a.expenses)]

def Deadline.deduct (a : Deadline) : Guard := .all [
  a.partialBase substituteSource,
  .check "Es wird Gut anstelle des nicht verladenen mit demselben Schiff befördert" (0 < a.substitute),
  .check "Der Anspruch ist um die Ersatzfracht gekürzt" (a.claimed == a.full)]

def Deadline.security (a : Deadline) : Guard := .all [
  a.partialBase partialSecuritySource,
  .fact "Dem Verfrachter entgeht die Sicherheit für die volle Fracht" a.securityLost [partialSecuritySource],
  .fact "Der Verfrachter fordert eine anderweitige Sicherheit" a.securityDemanded [partialSecuritySource]]

def Deadline.refused (a : Deadline) : Guard := .all [
  a.missed refusalSource,
  .fact "Der Befrachter oder Dritte verweigert die Abladung ernsthaft und endgültig" a.refusal [refusalSource]]

def Deadline.unzumutbar (a : Deadline) : Guard := .all [
  a.missed unreasonableSource,
  .fact "Besondere Umstände machen die Fortsetzung unzumutbar" a.unreasonable [unreasonableSource]]

def Deadline.barred (a : Deadline) : Guard := .all [
  sc a.subject a.pinnedVersionApplies graceRiskSource,
  .fact "Das Gut wird aus Gründen im Risikobereich des Verfrachters nicht abgeladen" a.carrierRisk [graceRiskSource]]

def Deadline.findings (a : Deadline) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "grace" [graceSource] "Der Verfrachter kann eine angemessene Frist setzen" a.setGrace,
   b "terminate" [graceTerminateSource] "Der Verfrachter kann kündigen und die Ansprüche nach § 489 Absatz 2 geltend machen" a.terminate,
   b "partial" [partialSource] "Der Verfrachter kann den verladenen Teil befördern und die volle Fracht verlangen" a.partialClaim,
   b "deduct" [substituteSource] "Von der vollen Fracht ist die Ersatzfracht abzuziehen" a.deduct,
   b "security" [partialSecuritySource] "Der Verfrachter kann eine anderweitige Sicherheit verlangen" a.security,
   b "refusal" [refusalSource] "Der Verfrachter übt seine Rechte ohne Fristsetzung aus" a.refused,
   b "unreasonable" [unreasonableSource] "Der Verfrachter kündigt ohne Fristsetzung" a.unzumutbar,
   b "barred" [graceRiskSource] "Dem Verfrachter stehen die Rechte nicht zu" a.barred]

/-! ### § 491: Nachträgliche Weisungen -/

inductive Holder where
  | shipper | consignee
  deriving BEq, DecidableEq, Repr

inductive InstructionKind where
  | stop | otherPlace | otherConsignee | other
  deriving BEq, DecidableEq, Repr

structure Disposal where
  subject : String
  atTime : Moment
  by_ : Holder := .shipper
  kind : InstructionKind := .stop
  /-- Das Verfügungsrecht steht nach § 520 Absatz 1 dem Konnossementsinhaber zu. -/
  billHolderHasRight : Evidence := .unknown
  arrived : Evidence := .unknown
  disadvantage : Evidence := .unknown
  executed : Evidence := .unknown
  expenses : Nat := 0
  remuneration : Nat := 0
  claimed : Nat := 0
  advanceDemanded : Evidence := .unknown
  waybillIssued : Evidence := .unknown
  presentationPrescribed : Evidence := .unknown
  presented : Evidence := .unknown
  carrierRefuses : Evidence := .unknown
  notified : Evidence := .unknown
  executedWithoutPresentation : Evidence := .unknown
  damage : Nat := 0
  goodsLossAmount : Nat := 0
  claimedLiability : Nat := 0
  deviation : Deviation := .none
  negotiated : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Disposal.shipperRight (a : Disposal) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .check "Die Weisung stammt vom Befrachter" (a.by_ == Holder.shipper),
  .deny (.fact "Das Verfügungsrecht steht nach § 520 Absatz 1 dem Konnossementsinhaber zu" a.billHolderHasRight [source]),
  .check "Das Gut ist noch nicht am Löschplatz angekommen" (a.arrived != Evidence.yes)]

def Disposal.consigneeRight (a : Disposal) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Das Gut ist am Löschplatz angekommen" a.arrived [source],
  .check "Die Weisung stammt vom Empfänger" (a.by_ == Holder.consignee)]

def Disposal.dispose (a : Disposal) : Guard := a.shipperRight disposalSource

def Disposal.specific (a : Disposal) : Guard := .all [
  a.shipperRight kindSource,
  .check "Der Befrachter verlangt Nichtweiterbeförderung, anderen Löschplatz, Bestimmungsort oder Empfänger" (a.kind != InstructionKind.other)]

def Disposal.follow (a : Disposal) : Guard := .all [
  a.shipperRight followSource,
  .deny (.fact "Die Ausführung droht Nachteile für den Betrieb oder Schäden für andere Sendungen mit sich zu bringen" a.disadvantage [followSource])]

def Disposal.mayRefuse (a : Disposal) : Guard := .all [
  a.shipperRight followSource,
  .fact "Die Ausführung droht Nachteile für den Betrieb oder Schäden für andere Sendungen mit sich zu bringen" a.disadvantage [followSource]]

def Disposal.costs (a : Disposal) : Guard := .all [
  a.shipperRight instructionCostSource,
  .fact "Der Verfrachter hat die Weisung ausgeführt" a.executed [instructionCostSource],
  .check "Verlangt werden Aufwendungen und angemessene Vergütung" (a.claimed == a.expenses + a.remuneration)]

def Disposal.advance (a : Disposal) : Guard := .all [
  a.shipperRight instructionCostSource,
  .fact "Der Verfrachter macht die Befolgung von einem Vorschuss abhängig" a.advanceDemanded [instructionCostSource]]

def Disposal.ends (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies disposalEndsSource,
  .fact "Das Gut ist am Löschplatz angekommen" a.arrived [disposalEndsSource],
  .check "Die Weisung stammt vom Befrachter" (a.by_ == Holder.shipper)]

def Disposal.consigneeDispose (a : Disposal) : Guard := a.consigneeRight consigneeDisposalSource

def Disposal.consigneeCosts (a : Disposal) : Guard := .all [
  a.consigneeRight consigneeCostSource,
  .fact "Der Verfrachter hat die Weisung ausgeführt" a.executed [consigneeCostSource],
  .check "Verlangt werden Aufwendungen und angemessene Vergütung" (a.claimed == a.expenses + a.remuneration)]

def Disposal.presentation (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies presentationSource,
  .fact "Ein Seefrachtbrief ist ausgestellt" a.waybillIssued [presentationSource],
  .fact "Die Vorlage der Ausfertigung ist im Seefrachtbrief vorgeschrieben" a.presentationPrescribed [presentationSource],
  .fact "Der Befrachter legt die für ihn bestimmte Ausfertigung vor" a.presented [presentationSource]]

def Disposal.presentationMissing (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies presentationSource,
  .fact "Ein Seefrachtbrief ist ausgestellt" a.waybillIssued [presentationSource],
  .fact "Die Vorlage der Ausfertigung ist im Seefrachtbrief vorgeschrieben" a.presentationPrescribed [presentationSource],
  .deny (.fact "Der Befrachter legt die für ihn bestimmte Ausfertigung vor" a.presented [presentationSource])]

def Disposal.notice (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeSource,
  .fact "Der Verfrachter beabsichtigt, die Weisung nicht zu befolgen" a.carrierRefuses [noticeSource],
  .fact "Er hat den Weisenden unverzüglich benachrichtigt" a.notified [noticeSource]]

def Disposal.noticeMissing (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeSource,
  .fact "Der Verfrachter beabsichtigt, die Weisung nicht zu befolgen" a.carrierRefuses [noticeSource],
  .deny (.fact "Er hat den Weisenden unverzüglich benachrichtigt" a.notified [noticeSource])]

def Disposal.liable (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies instructionLiabilitySource,
  .fact "Die Ausübung des Verfügungsrechts ist von der Vorlage des Seefrachtbriefs abhängig gemacht" a.presentationPrescribed [instructionLiabilitySource],
  .fact "Der Verfrachter hat die Weisung ohne Vorlage der Ausfertigung ausgeführt" a.executedWithoutPresentation [instructionLiabilitySource]]

def Disposal.capped (a : Disposal) : Nat := lesser a.damage a.goodsLossAmount

def Disposal.cap (a : Disposal) : Guard := .all [
  a.liable,
  sc a.subject a.pinnedVersionApplies instructionCapSource,
  .check "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" (a.claimedLiability == a.capped)]

def Disposal.deviationValid (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies instructionDeviationSource,
  .check "Die Haftung wird erweitert oder weiter verringert" (a.deviation != Deviation.none),
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [instructionDeviationSource]]

def Disposal.deviationVoid (a : Disposal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies instructionDeviationSource,
  .check "Die Haftung wird erweitert oder weiter verringert" (a.deviation != Deviation.none),
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [instructionDeviationSource])]

def Disposal.findings (a : Disposal) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "dispose" [disposalSource] "Der Befrachter ist zur Verfügung über das Gut berechtigt" a.dispose,
   b "specific" [kindSource] "Der Befrachter kann Nichtweiterbeförderung oder anderen Ort oder Empfänger verlangen" a.specific,
   b "follow" [followSource] "Der Verfrachter muss die Weisung befolgen" a.follow,
   b "may-refuse" [followSource] "Der Verfrachter muss die Weisung nicht befolgen" a.mayRefuse,
   b "costs" [instructionCostSource] "Der Verfrachter erhält Aufwendungen und angemessene Vergütung" a.costs,
   b "advance" [instructionCostSource] "Der Verfrachter kann einen Vorschuss verlangen" a.advance,
   b "ends" [disposalEndsSource] "Das Verfügungsrecht des Befrachters ist erloschen" a.ends,
   b "consignee" [consigneeDisposalSource] "Das Verfügungsrecht steht dem Empfänger zu" a.consigneeDispose,
   b "consignee-costs" [consigneeCostSource] "Der Empfänger ersetzt Aufwendungen und zahlt Vergütung" a.consigneeCosts,
   b "presentation" [presentationSource] "Der Befrachter übt sein Verfügungsrecht gegen Vorlage der Ausfertigung aus" a.presentation,
   b "presentation-missing" [presentationSource] "Der Befrachter kann sein Verfügungsrecht ohne Vorlage nicht ausüben" a.presentationMissing,
   b "notice" [noticeSource] "Der Verfrachter hat den Weisenden unverzüglich benachrichtigt" a.notice,
   b "notice-missing" [noticeSource] "Der Verfrachter hat die Benachrichtigungspflicht verletzt" a.noticeMissing,
   b "liable" [instructionLiabilitySource] "Der Verfrachter haftet für die Ausführung ohne Vorlage" a.liable,
   b "cap" [instructionCapSource] "Die Haftung ist auf den Betrag bei Verlust des Gutes begrenzt" a.cap,
   b "deviation" [instructionDeviationSource] "Die abweichende Haftungsvereinbarung ist wirksam" a.deviationValid,
   b "deviation-void" [instructionDeviationSource] "Die abweichende Haftungsvereinbarung ist unwirksam" a.deviationVoid]

/-! ### § 492: Beförderungs- und Ablieferungshindernisse -/

inductive Measure where
  | none | unloadAndStore | thirdParty | returnGoods | sell | destroy
  deriving BEq, DecidableEq, Repr

structure Hindrance where
  subject : String
  atTime : Moment
  recognisable : Evidence := .unknown
  instructionsSought : Evidence := .unknown
  consigneeEntitled : Evidence := .unknown
  consigneeAbsentOrRefuses : Evidence := .unknown
  billIssued : Evidence := .unknown
  instructionsGiven : Evidence := .unknown
  carrierRisk : Evidence := .unknown
  consigneeOrderedThirdParty : Evidence := .unknown
  instructionsInTime : Evidence := .unknown
  measure : Measure := .none
  selectionCareful : Evidence := .unknown
  perishable : Evidence := .unknown
  conditionJustifiesSale : Evidence := .unknown
  costsDisproportionate : Evidence := .unknown
  unusable : Evidence := .unknown
  discharged : Evidence := .unknown
  expenses : Nat := 0
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Hindrance.base (a : Hindrance) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Nach Übernahme wird erkennbar, dass Beförderung oder Ablieferung nicht vertragsgemäß möglich ist" a.recognisable [source]]

def Hindrance.seek (a : Hindrance) : Guard := .all [
  a.base seekSource,
  .fact "Der Verfrachter hat Weisungen eingeholt" a.instructionsSought [seekSource]]

def Hindrance.shipperHolder (a : Hindrance) : Guard := .all [
  a.base shipperHolderSource,
  .fact "Der Empfänger ist verfügungsberechtigt" a.consigneeEntitled [shipperHolderSource],
  .fact "Der Empfänger ist nicht zu ermitteln oder verweigert die Annahme" a.consigneeAbsentOrRefuses [shipperHolderSource],
  .deny (.fact "Ein Konnossement ist ausgestellt" a.billIssued [shipperHolderSource])]

def Hindrance.claims (a : Hindrance) : Guard := .all [
  a.base hindranceClaimSource,
  .fact "Dem Verfrachter wurden Weisungen erteilt" a.instructionsGiven [hindranceClaimSource],
  .deny (.fact "Das Hindernis ist dem Risikobereich des Verfrachters zuzurechnen" a.carrierRisk [hindranceClaimSource])]

def Hindrance.consigneeThird (a : Hindrance) : Guard := .all [
  a.base consigneeThirdSource,
  .fact "Der Empfänger hat die Ablieferung an einen Dritten angeordnet" a.consigneeOrderedThirdParty [consigneeThirdSource]]

def Hindrance.best (a : Hindrance) (source : String) : Guard := .all [
  a.base source,
  .deny (.fact "Der Verfrachter erlangt Weisungen innerhalb angemessener Zeit" a.instructionsInTime [source]),
  .check "Der Verfrachter ergreift eine Maßnahme" (a.measure != Measure.none)]

def Hindrance.bestMeasure (a : Hindrance) : Guard := a.best bestMeasureSource

def Hindrance.careful (a : Hindrance) : Guard := .all [
  a.best thirdKeepSource,
  .check "Der Verfrachter vertraut das Gut einem Dritten an" (a.measure == Measure.thirdParty),
  .fact "Der Verfrachter hat den Dritten sorgfältig ausgewählt" a.selectionCareful [thirdKeepSource]]

def Hindrance.carelessSelection (a : Hindrance) : Guard := .all [
  a.best thirdKeepSource,
  .check "Der Verfrachter vertraut das Gut einem Dritten an" (a.measure == Measure.thirdParty),
  .deny (.fact "Der Verfrachter hat den Dritten sorgfältig ausgewählt" a.selectionCareful [thirdKeepSource])]

def Hindrance.sale (a : Hindrance) : Guard := .all [
  a.best saleSource,
  .check "Der Verfrachter lässt das Gut verkaufen" (a.measure == Measure.sell),
  .any [.fact "Das Gut ist verderblich" a.perishable [saleSource],
        .fact "Der Zustand des Gutes rechtfertigt den Verkauf" a.conditionJustifiesSale [saleSource],
        .fact "Die Kosten stünden in keinem angemessenen Verhältnis zum Wert des Gutes" a.costsDisproportionate [saleSource]]]

def Hindrance.destroy (a : Hindrance) : Guard := .all [
  a.best destroySource,
  .check "Der Verfrachter vernichtet das Gut" (a.measure == Measure.destroy),
  .fact "Das Gut ist unverwertbar" a.unusable [destroySource]]

def Hindrance.ends (a : Hindrance) : Guard := .all [
  a.base endsSource,
  .fact "Das Gut ist gelöscht" a.discharged [endsSource]]

def Hindrance.costs (a : Hindrance) : Guard := .all [
  a.best measureCostSource,
  .deny (.fact "Das Hindernis ist dem Risikobereich des Verfrachters zuzurechnen" a.carrierRisk [measureCostSource]),
  .check "Verlangt werden die erforderlichen Aufwendungen" (a.claimed == a.expenses)]

def Hindrance.findings (a : Hindrance) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "seek" [seekSource] "Der Verfrachter hat Weisungen eingeholt" a.seek,
   b "shipper-holder" [shipperHolderSource] "Verfügungsberechtigt ist der Befrachter, ohne Vorlage des Seefrachtbriefs" a.shipperHolder,
   b "claims" [hindranceClaimSource] "Der Verfrachter kann Aufwendungen und Vergütung nach § 491 Absatz 1 Satz 4 geltend machen" a.claims,
   b "consignee-third" [consigneeThirdSource] "Der Empfänger nimmt die Stelle des Befrachters ein" a.consigneeThird,
   b "best" [bestMeasureSource] "Der Verfrachter muss die im Interesse des Berechtigten besten Maßnahmen ergreifen" a.bestMeasure,
   b "careful" [thirdKeepSource] "Der Verfrachter haftet beim Dritten nur für die Auswahl und hat sorgfältig gewählt" a.careful,
   b "careless" [thirdKeepSource] "Der Verfrachter haftet für die Auswahl des Dritten" a.carelessSelection,
   b "sale" [saleSource] "Der Verfrachter darf das Gut verkaufen lassen" a.sale,
   b "destroy" [destroySource] "Der Verfrachter darf das unverwertbare Gut vernichten" a.destroy,
   b "ends" [endsSource] "Die Beförderung gilt als beendet" a.ends,
   b "costs" [measureCostSource] "Der Verfrachter erhält Aufwendungen und angemessene Vergütung" a.costs]

/-! ### § 493: Zahlung, Frachtberechnung -/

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
  shipperRisk : Evidence := .unknown
  acceptanceDefault : Evidence := .unknown
  endedEarly : Evidence := .unknown
  interest : Evidence := .unknown
  distanceDone : Nat := 0
  distanceTotal : Nat := 1
  saved : Nat := 0
  delayInTransport : Evidence := .unknown
  delayShipperRisk : Evidence := .unknown
  quantityAgreed : Evidence := .unknown
  inDocument : Evidence := .unknown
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
  .fact "Der Verfrachter durfte sie den Umständen nach für erforderlich halten" a.mayConsiderNecessary [expensesSource],
  .check "Verlangt werden die Aufwendungen" (a.claimedExpenses == a.expenses)]

def Payment.lapses (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies impossibleSource,
  .fact "Die Beförderung ist unmöglich" a.impossible [impossibleSource],
  .check "Die Unmöglichkeit liegt nicht im Risikobereich des Befrachters und beruht nicht auf Annahmeverzug" (a.shipperRisk != Evidence.yes && a.acceptanceDefault != Evidence.yes),
  .check "Die Fracht entfällt" (a.claimedFreight == 0)]

def Payment.proportional (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies proportionalSource,
  .fact "Die Beförderung endet vorzeitig wegen eines Hindernisses" a.endedEarly [proportionalSource],
  .fact "Die Beförderung ist für den Befrachter von Interesse" a.interest [proportionalSource],
  .check "Die Strecke ist bestimmt" (0 < a.distanceTotal),
  .check "Der Anspruch ist die anteilige Fracht für die zurückgelegte Strecke" (a.claimedFreight == a.share)]

def Payment.retained (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies retainedSource,
  .fact "Die Beförderung ist unmöglich" a.impossible [retainedSource],
  .any [.fact "Die Unmöglichkeit liegt im Risikobereich des Befrachters" a.shipperRisk [retainedSource],
        .fact "Die Unmöglichkeit tritt im Annahmeverzug des Befrachters ein" a.acceptanceDefault [retainedSource]]]

def Payment.credited (a : Payment) : Guard := .all [
  a.retained,
  sc a.subject a.pinnedVersionApplies savingsSource,
  .check "Der Anspruch beträgt die Fracht abzüglich Ersparnis" (a.claimedFreight == a.freight - a.saved)]

def Payment.delayPay (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delaySource,
  .fact "Nach Beginn der Beförderung und vor Ankunft am Löschplatz tritt eine Verzögerung ein" a.delayInTransport [delaySource],
  .fact "Die Verzögerung beruht auf Gründen aus dem Risikobereich des Befrachters" a.delayShipperRisk [delaySource]]

def Payment.quantity (a : Payment) : Guard := .all [
  sc a.subject a.pinnedVersionApplies quantitySource,
  .fact "Die Fracht ist nach Zahl, Gewicht oder Menge vereinbart" a.quantityAgreed [quantitySource],
  .fact "Die Menge ist im Seefrachtbrief oder Konnossement angegeben" a.inDocument [quantitySource],
  .check "Die Fracht wird nach der angegebenen Menge berechnet" (a.claimedFreight == a.statedQuantity * a.unitPrice)]

def Payment.quantityReserved (a : Payment) : Guard := .all [
  a.quantity,
  sc a.subject a.pinnedVersionApplies quantityReservedSource,
  .fact "Ein Vorbehalt ist mit fehlenden Prüfmitteln begründet" a.reservedForLackOfMeans [quantityReservedSource]]

def Payment.findings (a : Payment) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "due" [dueSource] "Die Fracht ist bei Ablieferung zu zahlen" a.due,
   b "expenses" [expensesSource] "Der Verfrachter erhält die erforderlichen Aufwendungen zusätzlich" a.expensesClaim,
   b "lapses" [impossibleSource] "Der Anspruch auf die Fracht entfällt" a.lapses,
   b "proportional" [proportionalSource] "Dem Verfrachter gebührt die anteilige Fracht" a.proportional,
   b "retained" [retainedSource] "Der Verfrachter behält den Anspruch auf die Fracht" a.retained,
   b "credited" [savingsSource] "Der Verfrachter muss sich Ersparnisse anrechnen lassen" a.credited,
   b "delay" [delaySource] "Dem Verfrachter gebührt eine angemessene Vergütung für die Verzögerung" a.delayPay,
   b "quantity" [quantitySource] "Die Angaben zur Menge werden als zutreffend vermutet" a.quantity,
   b "quantity-reserved" [quantityReservedSource] "Die Vermutung gilt trotz Vorbehalts mangels Prüfmitteln" a.quantityReserved]

/-! ### § 494: Rechte des Empfängers, Zahlungspflicht -/

structure Consignee where
  subject : String
  atTime : Moment
  arrived : Evidence := .unknown
  demandsDelivery : Evidence := .unknown
  offersPerformance : Evidence := .unknown
  damagedLateOrLost : Evidence := .unknown
  suesInOwnName : Evidence := .unknown
  shipperStillAuthorised : Evidence := .unknown
  documentIssued : Evidence := .unknown
  documentPresented : Evidence := .unknown
  documentShowsFreight : Evidence := .unknown
  documentAmount : Nat := 0
  outstanding : Nat := 0
  agreedFreight : Nat := 0
  agreedFreightUnreasonable : Evidence := .unknown
  delayRemuneration : Nat := 0
  notifiedAtDelivery : Evidence := .unknown
  claimed : Nat := 0
  claimedRemuneration : Nat := 0
  paid : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Consignee.demand (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneeRightSource,
  .fact "Das Gut ist am Löschplatz angekommen" a.arrived [consigneeRightSource],
  .fact "Der Empfänger verlangt die Ablieferung" a.demandsDelivery [consigneeRightSource],
  .fact "Der Empfänger bietet die Erfüllung der Verpflichtungen aus dem Stückgutfrachtvertrag an" a.offersPerformance [consigneeRightSource]]

def Consignee.sues (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneeSuesSource,
  .fact "Das Gut ist beschädigt, verspätet abgeliefert oder verloren" a.damagedLateOrLost [consigneeSuesSource],
  .fact "Der Empfänger macht die Ansprüche im eigenen Namen geltend" a.suesInOwnName [consigneeSuesSource],
  .fact "Der Befrachter bleibt zur Geltendmachung befugt" a.shipperStillAuthorised [consigneeSuesSource]]

/-- Der Betrag, bis zu dem der Empfänger nach dem Beförderungsdokument zahlt. -/
def Consignee.cap (a : Consignee) : Nat := lesser a.outstanding a.documentAmount

def Consignee.documentFreight (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneePaysSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [consigneePaysSource],
  .fact "Ein Beförderungsdokument ist ausgestellt" a.documentIssued [consigneePaysSource],
  .fact "Das Beförderungsdokument wurde dem Empfänger vorgelegt" a.documentPresented [consigneePaysSource],
  .fact "Aus dem Beförderungsdokument ergibt sich die Höhe der Fracht" a.documentShowsFreight [consigneePaysSource],
  .check "Der Empfänger zahlt die noch geschuldete Fracht bis zum Betrag aus dem Dokument" (a.claimed == a.cap)]

def Consignee.agreed (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneeAgreedSource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [consigneeAgreedSource],
  .check "Ein Beförderungsdokument fehlt, wurde nicht vorgelegt oder nennt die Fracht nicht"
    (!(a.documentIssued == Evidence.yes && a.documentPresented == Evidence.yes && a.documentShowsFreight == Evidence.yes)),
  .check "Die vereinbarte Fracht ist nicht unangemessen" (a.agreedFreightUnreasonable != Evidence.yes),
  .check "Der Empfänger zahlt die mit dem Befrachter vereinbarte Fracht" (a.claimed == a.agreedFreight)]

def Consignee.delay (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneeDelaySource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [consigneeDelaySource],
  .fact "Der geschuldete Betrag wurde bei Ablieferung mitgeteilt" a.notifiedAtDelivery [consigneeDelaySource],
  .check "Der Empfänger zahlt die Vergütung nach § 493 Absatz 4" (a.claimedRemuneration == a.delayRemuneration)]

def Consignee.delayUnnotified (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies consigneeDelaySource,
  .fact "Der Empfänger macht sein Recht auf Ablieferung geltend" a.demandsDelivery [consigneeDelaySource],
  .deny (.fact "Der geschuldete Betrag wurde bei Ablieferung mitgeteilt" a.notifiedAtDelivery [consigneeDelaySource])]

def Consignee.shipperStays (a : Consignee) : Guard := .all [
  sc a.subject a.pinnedVersionApplies shipperStaysSource,
  .check "Es besteht eine nach dem Vertrag geschuldete Forderung" (0 < a.outstanding),
  .check "Die Forderung ist nicht erloschen" (a.paid != Evidence.yes)]

def Consignee.findings (a : Consignee) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "demand" [consigneeRightSource] "Der Empfänger kann die Ablieferung gegen Erfüllung der Verpflichtungen verlangen" a.demand,
   b "sues" [consigneeSuesSource] "Der Empfänger macht die Ansprüche im eigenen Namen geltend; der Befrachter bleibt befugt" a.sues,
   b "document-freight" [consigneePaysSource] "Der Empfänger zahlt die Fracht bis zum Betrag aus dem Beförderungsdokument" a.documentFreight,
   b "agreed-freight" [consigneeAgreedSource] "Der Empfänger zahlt die mit dem Befrachter vereinbarte Fracht" a.agreed,
   b "delay" [consigneeDelaySource] "Der Empfänger zahlt die Vergütung für die Verzögerung" a.delay,
   b "delay-unnotified" [consigneeDelaySource] "Der Empfänger schuldet die Vergütung mangels Mitteilung nicht" a.delayUnnotified,
   b "shipper-stays" [shipperStaysSource] "Der Befrachter bleibt zur Zahlung verpflichtet" a.shipperStays]

/-! ### § 495: Pfandrecht des Verfrachters -/

inductive ClaimKind where
  | thisContract | otherContract | unrelated
  deriving BEq, DecidableEq, Repr

inductive Owner where
  | shipper | loader | consentingThird | otherThird
  deriving BEq, DecidableEq, Repr

inductive Addressee where
  | consignee | shipper
  deriving BEq, DecidableEq, Repr

structure Lien where
  subject : String
  atTime : Moment
  handedOver : Evidence := .unknown
  claim : ClaimKind := .thisContract
  undisputed : Evidence := .unknown
  owner : Owner := .shipper
  accompanyingDocuments : Evidence := .unknown
  inPossession : Evidence := .unknown
  /-- Der Verfrachter kann mittels Konnossements, Ladescheins oder Lagerscheins über das Gut verfügen. -/
  disposesByDocument : Evidence := .unknown
  delivered : Evidence := .unknown
  /-- Tage von der Ablieferung bis zur gerichtlichen Geltendmachung. -/
  daysUntilSuit : Nat := 0
  suedAtAll : Evidence := .unknown
  stillWithConsignee : Evidence := .unknown
  consigneeEntitled : Evidence := .unknown
  consigneeUntraceableOrRefuses : Evidence := .unknown
  threatTo : Addressee := .consignee
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Lien.ownedByCovered (a : Lien) : Bool :=
  a.owner == Owner.shipper || a.owner == Owner.loader || a.owner == Owner.consentingThird

def Lien.lien (a : Lien) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lienSource,
  .fact "Das Gut wurde dem Verfrachter zur Beförderung übergeben" a.handedOver [lienSource],
  .check "Die Forderung stammt aus dem Stückgutfrachtvertrag" (a.claim == ClaimKind.thisContract),
  .check "Das Gut gehört dem Befrachter, dem Ablader oder einem zustimmenden Dritten" a.ownedByCovered]

def Lien.otherLien (a : Lien) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lienOtherSource,
  .fact "Das Gut wurde dem Verfrachter zur Beförderung übergeben" a.handedOver [lienOtherSource],
  .check "Die Forderung stammt aus einem anderen Seefracht-, Fracht-, Speditions- oder Lagervertrag mit dem Befrachter" (a.claim == ClaimKind.otherContract),
  .fact "Die Forderung ist unbestritten" a.undisputed [lienOtherSource],
  .check "Das Gut gehört dem Befrachter" (a.owner == Owner.shipper)]

def Lien.docs (a : Lien) : Guard := .all [
  .any [a.lien, a.otherLien],
  sc a.subject a.pinnedVersionApplies lienDocsSource,
  .fact "Dem Verfrachter wurden Begleitpapiere übergeben" a.accompanyingDocuments [lienDocsSource]]

def Lien.possession (a : Lien) : Guard := .all [
  .any [a.lien, a.otherLien],
  sc a.subject a.pinnedVersionApplies lienPossessionSource,
  .any [.fact "Der Verfrachter hat das Gut in seinem Besitz" a.inPossession [lienPossessionSource],
        .fact "Der Verfrachter kann mittels Dokument über das Gut verfügen" a.disposesByDocument [lienPossessionSource]]]

def Lien.lost (a : Lien) : Guard := .all [
  .any [a.lien, a.otherLien],
  sc a.subject a.pinnedVersionApplies lienPossessionSource,
  .deny (.fact "Der Verfrachter hat das Gut in seinem Besitz" a.inPossession [lienPossessionSource]),
  .deny (.fact "Der Verfrachter kann mittels Dokument über das Gut verfügen" a.disposesByDocument [lienPossessionSource])]

def Lien.survives (a : Lien) : Guard := .all [
  .any [a.lien, a.otherLien],
  sc a.subject a.pinnedVersionApplies lienAfterSource,
  .fact "Das Gut ist abgeliefert" a.delivered [lienAfterSource],
  .fact "Der Verfrachter hat das Pfandrecht gerichtlich geltend gemacht" a.suedAtAll [lienAfterSource],
  .check "Die Geltendmachung erfolgte innerhalb von zehn Tagen nach der Ablieferung" (a.daysUntilSuit ≤ 10),
  .fact "Das Gut ist noch im Besitz des Empfängers" a.stillWithConsignee [lienAfterSource]]

def Lien.expired (a : Lien) : Guard := .all [
  .any [a.lien, a.otherLien],
  sc a.subject a.pinnedVersionApplies lienAfterSource,
  .fact "Das Gut ist abgeliefert" a.delivered [lienAfterSource],
  .any [.check "Die gerichtliche Geltendmachung erfolgte nach mehr als zehn Tagen" (10 < a.daysUntilSuit),
        .deny (.fact "Das Gut ist noch im Besitz des Empfängers" a.stillWithConsignee [lienAfterSource])]]

def Lien.threatToConsignee (a : Lien) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lienThreatSource,
  .fact "Der Empfänger ist nach § 491 oder § 520 verfügungsberechtigt" a.consigneeEntitled [lienThreatSource],
  .deny (.fact "Der Empfänger ist nicht zu ermitteln oder verweigert die Annahme" a.consigneeUntraceableOrRefuses [lienThreatSource]),
  .check "Androhung und Benachrichtigungen sind an den Empfänger gerichtet" (a.threatTo == Addressee.consignee)]

def Lien.threatToShipper (a : Lien) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lienThreatShipperSource,
  .fact "Der Empfänger ist nicht zu ermitteln oder verweigert die Annahme" a.consigneeUntraceableOrRefuses [lienThreatShipperSource],
  .check "Androhung und Benachrichtigungen sind an den Befrachter gerichtet" (a.threatTo == Addressee.shipper)]

def Lien.findings (a : Lien) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "lien" [lienSource] "Der Verfrachter hat ein Pfandrecht für die Forderungen aus dem Stückgutfrachtvertrag" a.lien,
   b "other-lien" [lienOtherSource] "Der Verfrachter hat ein Pfandrecht am Gut des Befrachters für unbestrittene Forderungen aus anderen Verträgen" a.otherLien,
   b "docs" [lienDocsSource] "Das Pfandrecht erstreckt sich auf die Begleitpapiere" a.docs,
   b "possession" [lienPossessionSource] "Das Pfandrecht besteht, solange der Verfrachter das Gut besitzt oder darüber verfügen kann" a.possession,
   b "lost" [lienPossessionSource] "Der Besitz fehlt; das Pfandrecht besteht nur nach Absatz 3 fort" a.lost,
   b "survives" [lienAfterSource] "Das Pfandrecht besteht nach der Ablieferung fort" a.survives,
   b "expired" [lienAfterSource] "Das Pfandrecht ist mit der Ablieferung erloschen" a.expired,
   b "threat-consignee" [lienThreatSource] "Die Androhung des Pfandverkaufs ist an den Empfänger zu richten" a.threatToConsignee,
   b "threat-shipper" [lienThreatShipperSource] "Die Androhung des Pfandverkaufs ist an den Befrachter zu richten" a.threatToShipper]

/-! ### § 496: Nachfolgender Verfrachter -/

structure Successor where
  subject : String
  atTime : Moment
  severalCarriers : Evidence := .unknown
  lastCollects : Evidence := .unknown
  lastExercises : Evidence := .unknown
  lastHasLien : Evidence := .unknown
  priorHasLien : Evidence := .unknown
  satisfiedBySuccessor : Evidence := .unknown
  forwarderParticipated : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Successor.exercise (a : Successor) : Guard := .all [
  sc a.subject a.pinnedVersionApplies succExerciseSource,
  .fact "Die Beförderung wird durch mehrere Verfrachter durchgeführt" a.severalCarriers [succExerciseSource],
  .fact "Der letzte Verfrachter hat bei der Ablieferung die Forderungen vorhergehender einzuziehen" a.lastCollects [succExerciseSource],
  .fact "Er übt die Rechte der vorhergehenden Verfrachter aus" a.lastExercises [succExerciseSource]]

def Successor.lienLasts (a : Successor) : Guard := .all [
  sc a.subject a.pinnedVersionApplies succLienSource,
  .fact "Die Beförderung wird durch mehrere Verfrachter durchgeführt" a.severalCarriers [succLienSource],
  .fact "Der letzte Verfrachter hat ein Pfandrecht" a.lastHasLien [succLienSource],
  .fact "Der vorhergehende Verfrachter hatte ein Pfandrecht" a.priorHasLien [succLienSource]]

def Successor.lienEnds (a : Successor) : Guard := .all [
  sc a.subject a.pinnedVersionApplies succLienSource,
  .fact "Die Beförderung wird durch mehrere Verfrachter durchgeführt" a.severalCarriers [succLienSource],
  .deny (.fact "Der letzte Verfrachter hat ein Pfandrecht" a.lastHasLien [succLienSource])]

def Successor.transfer (a : Successor) : Guard := .all [
  sc a.subject a.pinnedVersionApplies succTransferSource,
  .fact "Die Beförderung wird durch mehrere Verfrachter durchgeführt" a.severalCarriers [succTransferSource],
  .fact "Der vorhergehende Verfrachter wurde von einem nachfolgenden befriedigt" a.satisfiedBySuccessor [succTransferSource]]

def Successor.forwarder (a : Successor) : Guard := .all [
  sc a.subject a.pinnedVersionApplies succForwarderSource,
  .fact "Ein Spediteur hat an der Beförderung mitgewirkt" a.forwarderParticipated [succForwarderSource],
  .fact "Der letzte Verfrachter hat bei der Ablieferung die Forderungen einzuziehen" a.lastCollects [succForwarderSource],
  .fact "Er übt die Rechte aus" a.lastExercises [succForwarderSource]]

def Successor.findings (a : Successor) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "exercise" [succExerciseSource] "Der letzte Verfrachter übt die Rechte der vorhergehenden aus" a.exercise,
   b "lien-lasts" [succLienSource] "Das Pfandrecht des vorhergehenden Verfrachters besteht so lange wie das des letzten" a.lienLasts,
   b "lien-ends" [succLienSource] "Das Pfandrecht des vorhergehenden Verfrachters besteht nicht fort" a.lienEnds,
   b "transfer" [succTransferSource] "Forderung und Pfandrecht gehen auf den befriedigenden Nachfolger über" a.transfer,
   b "forwarder" [succForwarderSource] "Die Rechte des mitwirkenden Spediteurs werden ebenso ausgeübt" a.forwarder]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def contract : Contract :=
  { subject := "Stückgutbeförderung von Maschinenteilen nach Singapur", atTime := evaluation, carriesAndDelivers := .yes, shipperPays := .yes,
    commercialOperation := .yes, merchantSetupRequired := .no, registeredUnderSection2 := .no, pinnedVersionApplies := .yes }

def details : Details :=
  { subject := "Lösungsmittel und Maschinenteile im Stückgut", atTime := evaluation, thirdHandsOver := .yes, detailsBeforeHandover := .yes,
    textFormDetails := .yes, carrierDemands := .yes, dangerous := .yes, dangerTextForm := .yes, dangerTimely := .yes, carrierKnew := .no,
    measureTaken := .yes, endangersShipOrCargo := .yes, dangerFromCarrierFault := .no, detailsWrong := .no, expenses := 300, claimed := 300,
    pinnedVersionApplies := .yes }

def packing : Packing :=
  { subject := "Maschinenteile auf Paletten", atTime := evaluation, natureRequiresPacking := .yes, packedProtectively := .yes,
    loadUnit := true, stowedSecurely := .yes, markingRequired := .yes, marked := .yes, pinnedVersionApplies := .yes }

def ship : Ship :=
  { subject := "Containerschiff auf der Reise", atTime := evaluation, seaworthyCondition := .yes, properlyEquipped := .yes, manned := .yes,
    suppliesSufficient := .yes, holdsSuitable := .yes, otherCargoPartsSuitable := .yes, pinnedVersionApplies := .yes }

def loading : Loading :=
  { subject := "Abladung und Verladung im Hafen", atTime := evaluation, deliveredInTime := .yes, receiptDemanded := .yes, receiptTextForm := .yes,
    receiptInBillOrWaybill := .yes, otherwise := .no, carrierLoads := .yes, inContainer := true, carrierTransships := .yes, deckLoading := true,
    billIssued := .no, shipperConsents := .yes, loaderConsents := .no, inLoadUnit := true, unitFitForDeck := .yes, deckEquipped := .yes,
    pinnedVersionApplies := .yes }

def documents : Documents :=
  { subject := "Zollpapiere gehen verloren", atTime := evaluation, neededForOfficialTreatment := .yes, shipperProvided := .yes,
    carrierLostOrMisused := .yes, unavoidable := .no, damage := 9000, goodsLossAmount := 5000, claimed := 5000, deviation := .reduced,
    negotiated := .no, inBill := .yes, claimantIsThird := .yes, pinnedVersionApplies := .yes }

def liability : ShipperLiability :=
  { subject := "Falsche Gewichtsangabe im Konnossement", atTime := evaluation, who := .shipper, cause := .details, caused := .yes,
    notRepresented := .no, billIssued := .yes, inBill := .yes, ownStatement := .yes, carrierContributed := .yes, carrierShare := 30,
    damage := 2000, claimed := 1400, exclusionAgreed := .yes, negotiated := .no, standardTermLimit := .yes, pinnedVersionApplies := .yes }

def termination : Termination :=
  { subject := "Kündigung vor Beginn der Reise", atTime := evaluation, terminated := .yes, freight := 900, expenses := 40, saved := 100,
    election := .actual, carrierRisk := .no, interest := .yes, claimed := 840, goodsLoaded := .yes, pinnedVersionApplies := .yes }

def deadline : Deadline :=
  { subject := "Abladung bleibt aus", atTime := evaluation, loadTimeMissed := .yes, graceSet := .yes, graceExpired := .yes, nothingLoaded := .yes,
    obviouslyNone := .no, partlyLoaded := .no, refusal := .no, unreasonable := .no, carrierRisk := .no, freight := 1000, expenses := 30,
    substitute := 0, securityLost := .yes, securityDemanded := .yes, claimed := 1030, pinnedVersionApplies := .yes }

def disposal : Disposal :=
  { subject := "Weisung auf anderen Löschplatz", atTime := evaluation, by_ := .shipper, kind := .otherPlace, billHolderHasRight := .no,
    arrived := .no, disadvantage := .no, executed := .yes, expenses := 120, remuneration := 80, claimed := 200, advanceDemanded := .yes,
    waybillIssued := .yes, presentationPrescribed := .yes, presented := .yes, carrierRefuses := .yes, notified := .yes,
    executedWithoutPresentation := .yes, damage := 4000, goodsLossAmount := 2500, claimedLiability := 2500, deviation := .reduced,
    negotiated := .no, pinnedVersionApplies := .yes }

def hindrance : Hindrance :=
  { subject := "Empfänger im Löschhafen nicht auffindbar", atTime := evaluation, recognisable := .yes, instructionsSought := .yes,
    consigneeEntitled := .yes, consigneeAbsentOrRefuses := .yes, billIssued := .no, instructionsGiven := .yes, carrierRisk := .no,
    consigneeOrderedThirdParty := .yes, instructionsInTime := .no, measure := .sell, selectionCareful := .yes, perishable := .yes,
    unusable := .yes, discharged := .yes, expenses := 150, claimed := 150, pinnedVersionApplies := .yes }

def payment : Payment :=
  { subject := "Fracht und Aufwendungen", atTime := evaluation, delivered := .yes, freight := 1200, expensesForGoods := .yes,
    mayConsiderNecessary := .yes, expenses := 70, claimedExpenses := 70, impossible := .yes, shipperRisk := .yes, acceptanceDefault := .no,
    saved := 200, claimedFreight := 1000, endedEarly := .yes, interest := .yes, distanceDone := 3000, distanceTotal := 5000,
    delayInTransport := .yes, delayShipperRisk := .yes, quantityAgreed := .yes, inDocument := .yes, reservedForLackOfMeans := .yes,
    statedQuantity := 20, unitPrice := 50, pinnedVersionApplies := .yes }

def consignee : Consignee :=
  { subject := "Ablieferung an den Empfänger im Löschhafen", atTime := evaluation, arrived := .yes, demandsDelivery := .yes, offersPerformance := .yes,
    damagedLateOrLost := .yes, suesInOwnName := .yes, shipperStillAuthorised := .yes, documentIssued := .yes, documentPresented := .yes,
    documentShowsFreight := .yes, documentAmount := 800, outstanding := 1000, agreedFreight := 1000, delayRemuneration := 90,
    notifiedAtDelivery := .yes, claimed := 800, claimedRemuneration := 90, paid := .no, pinnedVersionApplies := .yes }

def lien : Lien :=
  { subject := "Pfandrecht am Gut im Laderaum", atTime := evaluation, handedOver := .yes, claim := .thisContract, undisputed := .yes,
    owner := .shipper, accompanyingDocuments := .yes, inPossession := .yes, disposesByDocument := .no, delivered := .no, daysUntilSuit := 0,
    suedAtAll := .no, stillWithConsignee := .no, consigneeEntitled := .yes, consigneeUntraceableOrRefuses := .no, threatTo := .consignee,
    pinnedVersionApplies := .yes }

def successor : Successor :=
  { subject := "Beförderung durch zwei Verfrachter", atTime := evaluation, severalCarriers := .yes, lastCollects := .yes, lastExercises := .yes,
    lastHasLien := .yes, priorHasLien := .yes, satisfiedBySuccessor := .yes, forwarderParticipated := .yes, pinnedVersionApplies := .yes }

theorem scope_applies_only_to_commercial_carriage_by_sea_and_the_supplement_skips_sections_348_to_350 :
    contract.carrier.established ∧ contract.applies.established ∧ contract.supplement.established ∧
    !({ contract with bySea := false } : Contract).applies.established ∧
    !({ contract with bySea := false } : Contract).carrier.established ∧
    !({ contract with commercialOperation := .no } : Contract).applies.established ∧
    !({ contract with merchantSetupRequired := .yes } : Contract).supplement.established ∧
    !({ contract with firstSectionNorm := 349 } : Contract).supplement.established ∧
    ({ contract with firstSectionNorm := 351 } : Contract).supplement.established := by
  decide +kernel

theorem danger_notice_binds_the_third_party_and_the_carrier_acts_freely_only_if_unwitting_or_endangered :
    details.necessary.established ∧ details.thirdDemand.established ∧ details.dangerNoticeGiven.established ∧
    details.unwitting.established ∧ details.expensesClaim.established ∧ !details.knowing.established ∧
    !({ details with dangerTimely := .no } : Details).dangerNoticeGiven.established ∧
    ({ details with dangerTimely := .no } : Details).dangerNoticeMissing.established ∧
    !({ details with obligor := .third, thirdHandsOver := .no } : Details).dangerNoticeGiven.established ∧
    ({ details with carrierKnew := .yes } : Details).knowing.established ∧
    !({ details with carrierKnew := .yes } : Details).unwitting.established ∧
    !({ details with carrierKnew := .yes, endangersShipOrCargo := .no } : Details).knowing.established ∧
    !({ details with carrierKnew := .yes, dangerFromCarrierFault := .yes } : Details).knowing.established ∧
    !({ details with obligor := .third, detailsWrong := .no } : Details).expensesClaim.established ∧
    ({ details with obligor := .third, detailsWrong := .yes } : Details).expensesClaim.established ∧
    !({ details with claimed := 250 } : Details).expensesClaim.established := by
  decide +kernel

theorem deck_loading_needs_the_consent_the_bill_situation_demands_unless_the_load_unit_is_deck_fit :
    loading.deckByShipper.established ∧ loading.deckException.established ∧ !loading.deckUnlawful.established ∧
    loading.receiptInBill.established ∧ loading.carrierDuty.established ∧ loading.transship.established ∧
    !({ loading with billIssued := .yes } : Loading).deckByShipper.established ∧
    ({ loading with billIssued := .yes, loaderConsents := .yes } : Loading).deckByLoader.established ∧
    ({ loading with billIssued := .yes, unitFitForDeck := .no } : Loading).deckUnlawful.established ∧
    !({ loading with billIssued := .yes, unitFitForDeck := .no } : Loading).deckException.established ∧
    ({ loading with shipperConsents := .no, deckEquipped := .no } : Loading).deckUnlawful.established ∧
    !({ loading with shipperConsents := .no } : Loading).deckUnlawful.established ∧
    !({ loading with otherwise := .yes } : Loading).carrierDuty.established ∧
    !({ loading with inContainer := false } : Loading).transship.established ∧
    packing.packed.established ∧ packing.stowed.established ∧ packing.markedGoods.established ∧ !packing.packBreach.established ∧
    ({ packing with packedProtectively := .no } : Packing).packBreach.established ∧
    ({ packing with stowedSecurely := .no } : Packing).stowBreach.established ∧
    !({ packing with loadUnit := false, stowedSecurely := .no } : Packing).stowBreach.established ∧
    ({ packing with marked := .no } : Packing).markBreach.established ∧ !({ packing with marked := .no } : Packing).markedGoods.established ∧
    !({ ship with manned := .no } : Ship).seaworthy.established ∧ ship.seaworthy.established ∧
    ({ ship with manned := .no } : Ship).unseaworthy.established ∧ ship.cargoworthy.established ∧
    ({ ship with holdsSuitable := .no } : Ship).uncargoworthy.established := by
  decide +kernel

theorem documents_cap_and_shipper_liability_follow_fault_the_bill_and_the_carriers_contribution :
    documents.capped = 5000 ∧ documents.cap.established ∧ documents.ineffectiveDeviation.established ∧ documents.billClauseVoid.established ∧
    ({ documents with negotiated := .yes } : Documents).effectiveDeviation.established ∧
    !({ documents with unavoidable := .yes } : Documents).responsible.established ∧
    !({ documents with claimed := 9000 } : Documents).cap.established ∧
    !({ documents with claimantIsThird := .no } : Documents).billClauseVoid.established ∧
    liability.reduced = 1400 ∧ liability.shipperLiable.established ∧ liability.billStrict.established ∧
    liability.contribution.established ∧ liability.ownOnly.established ∧ liability.exclusionVoid.established ∧
    !({ liability with claimed := 2000 } : ShipperLiability).contribution.established ∧
    ({ liability with notRepresented := .yes } : ShipperLiability).shipperExempt.established ∧
    !({ liability with notRepresented := .yes } : ShipperLiability).shipperLiable.established ∧
    ({ liability with notRepresented := .yes } : ShipperLiability).billStrict.established ∧
    !({ liability with billIssued := .no } : ShipperLiability).billStrict.established ∧
    ({ liability with ownStatement := .no } : ShipperLiability).notOwn.established ∧
    !({ liability with ownStatement := .no } : ShipperLiability).ownOnly.established ∧
    ({ liability with exclusionAgreed := .no } : ShipperLiability).limitValid.established ∧
    ({ liability with who := .third, notRepresented := .yes } : ShipperLiability).thirdExempt.established ∧
    !({ liability with who := .third, cause := .packing } : ShipperLiability).thirdLiable.established := by
  decide +kernel

theorem termination_pays_a_third_or_the_net_freight_and_late_loading_gives_the_carrier_the_same_rights :
    termination.actual = 840 ∧ termination.dead = 300 ∧ termination.nr1.established ∧ !termination.nr2.established ∧
    ({ termination with election := .deadFreight, claimed := 300 } : Termination).nr2.established ∧
    !({ termination with election := .deadFreight, claimed := 300, carrierRisk := .yes } : Termination).nr2.established ∧
    ({ termination with carrierRisk := .yes } : Termination).deadBarred.established ∧
    ({ termination with carrierRisk := .yes, interest := .no } : Termination).actualBarred.established ∧
    !({ termination with carrierRisk := .yes, interest := .yes } : Termination).actualBarred.established ∧
    termination.loaded.established ∧ !({ termination with carrierRisk := .yes } : Termination).loaded.established ∧
    ({ termination with carrierRisk := .yes } : Termination).carrierBears.established ∧
    deadline.terminate.established ∧ deadline.setGrace.established ∧
    !({ deadline with graceSet := .no } : Deadline).terminate.established ∧
    ({ deadline with graceExpired := .no, obviouslyNone := .yes } : Deadline).terminate.established ∧
    !({ deadline with graceExpired := .no } : Deadline).terminate.established ∧
    ({ deadline with graceSet := .no, refusal := .yes } : Deadline).refused.established ∧
    ({ deadline with graceSet := .no, unreasonable := .yes } : Deadline).unzumutbar.established ∧
    ({ deadline with carrierRisk := .yes } : Deadline).barred.established ∧
    !({ deadline with carrierRisk := .yes } : Deadline).terminate.established ∧
    ({ deadline with nothingLoaded := .no, partlyLoaded := .yes } : Deadline).partialClaim.established ∧
    ({ deadline with nothingLoaded := .no, partlyLoaded := .yes, substitute := 200, claimed := 830 } : Deadline).deduct.established ∧
    !({ deadline with nothingLoaded := .no, partlyLoaded := .yes, substitute := 200, claimed := 1030 } : Deadline).deduct.established ∧
    ({ deadline with nothingLoaded := .no, partlyLoaded := .yes } : Deadline).security.established := by
  decide +kernel

theorem instructions_hindrances_payment_the_consignee_and_the_lien_follow_the_facts :
    disposal.dispose.established ∧ disposal.follow.established ∧ disposal.costs.established ∧ disposal.cap.established ∧
    !({ disposal with arrived := .yes } : Disposal).dispose.established ∧ ({ disposal with arrived := .yes } : Disposal).ends.established ∧
    !({ disposal with billHolderHasRight := .yes } : Disposal).dispose.established ∧
    ({ disposal with disadvantage := .yes } : Disposal).mayRefuse.established ∧
    ({ disposal with presented := .no } : Disposal).presentationMissing.established ∧
    ({ disposal with by_ := .consignee, arrived := .yes } : Disposal).consigneeCosts.established ∧
    hindrance.sale.established ∧ hindrance.costs.established ∧ !({ hindrance with carrierRisk := .yes } : Hindrance).costs.established ∧
    ({ hindrance with measure := .thirdParty, selectionCareful := .no } : Hindrance).carelessSelection.established ∧
    ({ payment with claimedFreight := 720 } : Payment).proportional.established ∧ payment.share = 720 ∧ !({ payment with claimedFreight := 500 } : Payment).proportional.established ∧
    ({ payment with claimedFreight := 1000 } : Payment).credited.established ∧ !({ payment with shipperRisk := .no, acceptanceDefault := .no } : Payment).retained.established ∧
    ({ payment with shipperRisk := .no, claimedFreight := 0 } : Payment).lapses.established ∧
    ({ payment with claimedFreight := 1000 } : Payment).quantity.established ∧ !({ payment with claimedFreight := 900 } : Payment).quantity.established ∧
    consignee.cap = 800 ∧ consignee.documentFreight.established ∧ !consignee.agreed.established ∧
    ({ consignee with documentPresented := .no, claimed := 1000 } : Consignee).agreed.established ∧
    ({ consignee with notifiedAtDelivery := .no } : Consignee).delayUnnotified.established ∧
    !({ consignee with notifiedAtDelivery := .no } : Consignee).delay.established ∧
    lien.lien.established ∧ lien.docs.established ∧ lien.possession.established ∧ !lien.lost.established ∧
    !({ lien with owner := .otherThird } : Lien).lien.established ∧
    ({ lien with claim := .otherContract } : Lien).otherLien.established ∧
    !({ lien with claim := .otherContract, undisputed := .no } : Lien).otherLien.established ∧
    !({ lien with claim := .otherContract, owner := .loader } : Lien).otherLien.established ∧
    ({ lien with delivered := .yes, suedAtAll := .yes, daysUntilSuit := 10, stillWithConsignee := .yes } : Lien).survives.established ∧
    ({ lien with delivered := .yes, suedAtAll := .yes, daysUntilSuit := 11, stillWithConsignee := .yes } : Lien).expired.established ∧
    lien.threatToConsignee.established ∧
    ({ lien with consigneeUntraceableOrRefuses := .yes, threatTo := .shipper } : Lien).threatToShipper.established ∧
    !({ lien with consigneeUntraceableOrRefuses := .yes } : Lien).threatToConsignee.established ∧
    successor.exercise.established ∧ successor.lienLasts.established ∧
    ({ successor with lastHasLien := .no } : Successor).lienEnds.established ∧
    !({ successor with lastHasLien := .no } : Successor).lienLasts.established ∧
    !({ successor with satisfiedBySuccessor := .no } : Successor).transfer.established ∧
    !({ successor with forwarderParticipated := .no } : Successor).forwarder.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-sea-cargo-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Verursachungs- und Verschuldensfragen werden als Belege oder Eingaben übernommen; Beträge sind ganze Euro, angemessene Vergütungen und Mitwirkungsanteile sind als Betrag oder Prozentsatz eingegeben."]⟩

def cases : List PackageCase := [
  mk "contract" "Ein Stückgutfrachtvertrag über eine Seebeförderung im Betrieb eines Gewerbetreibenden." evaluation contract.findings,
  mk "contract-air" "Das Gut wird nicht über See befördert; die Vorschriften über den Stückgutfrachtvertrag gelten nicht."
    evaluation ({ contract with bySea := false } : Contract).findings,
  mk "contract-small" "Ein Kleinunternehmer ohne kaufmännischen Betrieb: Der Erste Abschnitt gilt ergänzend, nicht aber die §§ 348 bis 350."
    evaluation ({ contract with firstSectionNorm := 349 } : Contract).findings,
  mk "details" "Der Befrachter macht die Angaben, der ahnungslose Verfrachter lädt das gefährliche Gut aus und verlangt Aufwendungen."
    evaluation details.findings,
  mk "details-late" "Die Gefahr wird nicht rechtzeitig mitgeteilt, der Verfrachter ist ahnungslos, und die Angaben des Befrachters fehlen."
    evaluation ({ details with dangerTimely := .no, detailsBeforeHandover := .no, textFormDetails := .no, thirdHandsOver := .no } : Details).findings,
  mk "details-informed" "Dem Verfrachter war die Gefahr bei Übernahme bekannt; er darf nur handeln, weil Schiff und Ladung gefährdet sind."
    evaluation ({ details with carrierKnew := .yes } : Details).findings,
  mk "details-informed-harmless" "Dem Verfrachter war die Gefahr bekannt und Schiff und Ladung sind nicht gefährdet; er darf nicht ersatzfrei handeln."
    evaluation ({ details with carrierKnew := .yes, endangersShipOrCargo := .no } : Details).findings,
  mk "details-third" "Ein benannter Dritter übergibt das Gut mit unrichtigen Angaben; er trifft dieselbe Mitteilungspflicht."
    evaluation ({ details with obligor := .third, detailsWrong := .yes } : Details).findings,
  mk "packing" "Der Befrachter verpackt, staut und kennzeichnet das Gut ordnungsgemäß." evaluation packing.findings,
  mk "packing-breach" "Das Gut ist unverpackt, ungesichert im Lademittel und nicht gekennzeichnet."
    evaluation ({ packing with packedProtectively := .no, stowedSecurely := .no, marked := .no } : Packing).findings,
  mk "ship" "Das Schiff ist see- und ladungstüchtig." evaluation ship.findings,
  mk "ship-defective" "Die Besatzung ist unvollständig und die Laderäume sind nicht im erforderlichen Zustand."
    evaluation ({ ship with manned := .no, holdsSuitable := .no } : Ship).findings,
  mk "loading" "Rechtzeitige Abladung, Empfangsbekenntnis im Konnossement und Deckverladung eines deckstauglichen Containers mit Zustimmung."
    evaluation loading.findings,
  mk "loading-deck-bill" "Ein Konnossement ist ausgestellt; der Ablader stimmt der Deckverladung zu."
    evaluation ({ loading with billIssued := .yes, loaderConsents := .yes, inLoadUnit := false } : Loading).findings,
  mk "loading-deck-unlawful" "Ein Konnossement ist ausgestellt, der Ablader stimmt nicht zu, und das Lademittel ist nicht deckstauglich."
    evaluation ({ loading with billIssued := .yes, loaderConsents := .no, unitFitForDeck := .no, deliveredInTime := .no, receiptTextForm := .no } : Loading).findings,
  mk "documents" "Zollpapiere gehen verloren; der Verfrachter haftet höchstens mit dem Betrag bei Verlust des Gutes."
    evaluation documents.findings,
  mk "documents-negotiated" "Die Haftungsminderung ist im Einzelnen ausgehandelt und steht nicht im Konnossement."
    evaluation ({ documents with negotiated := .yes, inBill := .no, claimantIsThird := .no } : Documents).findings,
  mk "documents-avoidable" "Ein ordentlicher Verfrachter hätte den Schaden nicht abwenden können; die Urkunden hat der Befrachter nicht bereitgestellt."
    evaluation ({ documents with unavoidable := .yes, shipperProvided := .no, deviation := .none } : Documents).findings,
  mk "liability" "Falsche Gewichtsangabe im Konnossement; Befrachter und Ablader haften ohne Verschulden, der Anteil des Verfrachters wird abgezogen."
    evaluation liability.findings,
  mk "liability-exempt" "Der Befrachter hat die Pflichtverletzung nicht zu vertreten; er ist von der Haftung nach Absatz 1 befreit, haftet aber nach Absatz 3."
    evaluation ({ liability with notRepresented := .yes, exclusionAgreed := .no, negotiated := .yes } : ShipperLiability).findings,
  mk "liability-foreign" "Der Schaden entsteht aus Angaben eines anderen; ohne Konnossement haftet der Befrachter nur nach Absatz 1."
    evaluation ({ liability with ownStatement := .no, billIssued := .no, carrierContributed := .no } : ShipperLiability).findings,
  mk "liability-third" "Ein Dritter macht unrichtige Angaben und hat die Pflichtverletzung nicht zu vertreten."
    evaluation ({ liability with who := .third, notRepresented := .yes, cause := .dangerSilence } : ShipperLiability).findings,
  mk "liability-third-fault" "Ein Dritter verschweigt schuldhaft die Gefahr und haftet."
    evaluation ({ liability with who := .third, notRepresented := .no, cause := .dangerSilence } : ShipperLiability).findings,
  mk "termination" "Der Befrachter kündigt; der Verfrachter rechnet Fracht und Aufwendungen abzüglich der Ersparnis ab, das Gut ist bereits verladen."
    evaluation termination.findings,
  mk "termination-dead-freight" "Der Verfrachter wählt die Fautfracht von einem Drittel."
    evaluation ({ termination with election := .deadFreight, claimed := 300 } : Termination).findings,
  mk "termination-carrier-risk" "Die Kündigung beruht auf Gründen im Risikobereich des Verfrachters und die Beförderung ist ohne Interesse."
    evaluation ({ termination with carrierRisk := .yes, interest := .no, claimed := 0 } : Termination).findings,
  mk "deadline" "Der Verfrachter setzt eine Frist; nach deren Ablauf ist nichts abgeladen, und er kündigt."
    evaluation deadline.findings,
  mk "deadline-partial" "Nach Fristablauf ist nur ein Teil abgeladen; der Verfrachter verlangt die volle Fracht und Sicherheit."
    evaluation ({ deadline with nothingLoaded := .no, partlyLoaded := .yes } : Deadline).findings,
  mk "deadline-substitute" "Anstelle des nicht verladenen Gutes wird anderes Gut befördert; die Ersatzfracht wird abgezogen."
    evaluation ({ deadline with nothingLoaded := .no, partlyLoaded := .yes, substitute := 200, claimed := 830 } : Deadline).findings,
  mk "deadline-refusal" "Der Befrachter verweigert die Abladung ernsthaft und endgültig; der Verfrachter braucht keine Frist."
    evaluation ({ deadline with graceSet := .no, refusal := .yes } : Deadline).findings,
  mk "deadline-unreasonable" "Besondere Umstände machen die Fortsetzung unzumutbar; der Verfrachter kündigt ohne Frist."
    evaluation ({ deadline with graceSet := .no, unreasonable := .yes } : Deadline).findings,
  mk "deadline-carrier-risk" "Das Gut wird aus Gründen im Risikobereich des Verfrachters nicht abgeladen."
    evaluation ({ deadline with carrierRisk := .yes } : Deadline).findings,
  mk "disposal" "Der Befrachter weist an, an einem anderen Löschplatz abzuliefern; der Verfrachter erhält Aufwendungen und Vergütung."
    evaluation disposal.findings,
  mk "disposal-consignee" "Nach Ankunft am Löschplatz steht das Verfügungsrecht dem Empfänger zu."
    evaluation ({ disposal with by_ := .consignee, arrived := .yes, disadvantage := .yes, presented := .no, notified := .no, deviation := .none } : Disposal).findings,
  mk "disposal-bill" "Das Gut ist angekommen, der Konnossementsinhaber hat das Verfügungsrecht; die abweichende Haftungsvereinbarung ist ausgehandelt."
    evaluation ({ disposal with billHolderHasRight := .yes, arrived := .yes, deviation := .extended, negotiated := .yes } : Disposal).findings,
  mk "hindrance" "Der Empfänger ist nicht auffindbar; der Verfrachter lässt verderbliches Gut verkaufen."
    evaluation hindrance.findings,
  mk "hindrance-third" "Der Verfrachter vertraut das Gut einem Dritten an und wählt ihn nicht sorgfältig aus; ein Konnossement ist ausgestellt."
    evaluation ({ hindrance with measure := .thirdParty, selectionCareful := .no, billIssued := .yes, carrierRisk := .yes, perishable := .no } : Hindrance).findings,
  mk "hindrance-destroy" "Das Gut ist unverwertbar und wird vernichtet; der Verfrachter erlangt keine Weisungen."
    evaluation ({ hindrance with measure := .destroy, discharged := .no } : Hindrance).findings,
  mk "payment" "Die Beförderung wird aus Gründen im Risikobereich des Befrachters unmöglich; der Verfrachter behält die Fracht abzüglich Ersparnis."
    evaluation payment.findings,
  mk "payment-impossible" "Die Beförderung wird ohne Verantwortung des Befrachters unmöglich; die Fracht entfällt."
    evaluation ({ payment with shipperRisk := .no, claimedFreight := 0, delivered := .no } : Payment).findings,
  mk "payment-proportional" "Die Beförderung endet nach 3.000 von 5.000 Seemeilen; gebührt ist die anteilige Fracht."
    evaluation ({ payment with claimedFreight := 720, impossible := .no, quantityAgreed := .no } : Payment).findings,
  mk "consignee" "Der Empfänger zahlt die noch geschuldete Fracht bis zum Betrag im Dokument und die mitgeteilte Verzögerungsvergütung."
    evaluation consignee.findings,
  mk "consignee-no-document" "Das Dokument wird nicht vorgelegt; der Empfänger zahlt die vereinbarte Fracht, die Verzögerungsvergütung wurde nicht mitgeteilt."
    evaluation ({ consignee with documentPresented := .no, claimed := 1000, notifiedAtDelivery := .no, paid := .yes } : Consignee).findings,
  mk "lien" "Der Verfrachter hat das Gut seines Befrachters in Besitz; das Pfandrecht besteht und erfasst die Begleitpapiere."
    evaluation lien.findings,
  mk "lien-other-contract" "Eine unbestrittene Forderung aus einem anderen Vertrag mit dem Befrachter sichert das Pfandrecht am Gut des Befrachters."
    evaluation ({ lien with claim := .otherContract, owner := .shipper } : Lien).findings,
  mk "lien-delivered" "Nach der Ablieferung macht der Verfrachter das Pfandrecht binnen zehn Tagen gerichtlich geltend; das Gut ist noch beim Empfänger."
    evaluation ({ lien with inPossession := .no, delivered := .yes, suedAtAll := .yes, daysUntilSuit := 8, stillWithConsignee := .yes, consigneeUntraceableOrRefuses := .yes, consigneeEntitled := .no, threatTo := .shipper } : Lien).findings,
  mk "lien-expired" "Die Klage wird erst nach zehn Tagen erhoben; das Pfandrecht ist erloschen. Das Gut gehört einem Dritten ohne Zustimmung."
    evaluation ({ lien with inPossession := .no, delivered := .yes, suedAtAll := .yes, daysUntilSuit := 12, stillWithConsignee := .no, owner := .otherThird } : Lien).findings,
  mk "successor" "Der letzte Verfrachter zieht die Forderungen der vorhergehenden ein und übt ihr Pfandrecht aus."
    evaluation successor.findings,
  mk "successor-no-lien" "Der letzte Verfrachter hat kein Pfandrecht mehr; der vorhergehende wurde nicht befriedigt, ein Spediteur wirkte nicht mit."
    evaluation ({ successor with lastHasLien := .no, satisfiedBySuccessor := .no, forwarderParticipated := .no } : Successor).findings
]

end Examples

def package : Package :=
  ⟨"sea-cargo-contract", "Stückgutfrachtvertrag nach §§ 481–496 HGB", Examples.cases⟩

end GermanLegalLean.HGB.SeaCargoContract
