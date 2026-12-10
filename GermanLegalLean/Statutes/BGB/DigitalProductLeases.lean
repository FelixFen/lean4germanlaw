import GermanLegalLean.Statutes.BGB.DigitalProductScope
import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm

namespace GermanLegalLean.BGB.DigitalProductLeases

open AvoidanceGrounds (Moment)
open ConsumerContractScope (RoleEvidence)
open DigitalProductScope (LinkKind)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseTermEndAndRenewal (startOfDayTick)
open PerformanceBreach (Occurrence)
open ResidentialFixedTerm (Message)
open ResidentialTerminationForm (fact gap emit)
open Std.Time

abbrev defectSource := "bgb.578b.1.1.1.lease-defect-rules-excluded-for-digital-product"
abbrev deliverySource := "bgb.578b.1.1.2.non-delivery-lease-grounds-excluded-for-digital-product"
abbrev substituteSource := "bgb.578b.1.2.digital-product-rules-replace-excluded-lease-rules"
abbrev carrierSource := "bgb.578b.1.3.non-delivery-exclusion-does-not-cover-exclusive-physical-carrier"
abbrev settlementSource := "bgb.578b.2.1.sections-546-through-548-excluded-after-qualifying-digital-ending"
abbrev settlementSubstituteSource := "bgb.578b.2.2.digital-product-rules-replace-excluded-lease-settlement"
abbrev componentSource := "bgb.578b.3.1.exclusions-limited-to-digital-part-of-linked-object-rental"
abbrev supplierSource := "bgb.578b.4.1.lease-cost-recourse-excluded-for-concrete-section-327l-expense"
abbrev supplierSubstituteSource := "bgb.578b.4.2.digital-distribution-recourse-rules-replace-section-536a-2"

def inForce := (startOfDayTick (PlainDate.ofYearMonthDayClip 2022 1 1)).getD 0

inductive RentalObject where
  | directDigital
  | linkedThing (thing : String) (relation : LinkKind) (sameContractIncludesProduct : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive Component where
  | wholeLease
  | digitalPart (product : String)
  | physicalOrOtherPart (part : String)
  deriving Repr

def Component.label : Component → String
  | .wholeLease => "der Mietvertrag insgesamt"
  | .digitalPart name => "Digitalbestandteil " ++ name
  | .physicalOrOtherPart name => "anderer Bestandteil " ++ name

structure Review where
  context : DigitalProductScope.Context
  rental : RentalObject
  qualifiesAsLease : Evidence := .unknown
  deriving Repr

def consumerTransition (context : DigitalProductScope.Context) (source : String) : Guard :=
  let date := context.contract.atTime
  let inconsistent := fact source "Vertragsschluss und Zuordnung im digitalen Übergangsrecht widersprechen sich" .disputed
  .all [.check "Prüfung im seit Januar 2022 eröffneten Regime" (inForce ≤ context.asOf),
    if inForce ≤ date then
      match context.transition with
      | .earlierContract _ | .disputed => inconsistent
      | .contractFrom2022 | .unknown => .top
    else
      match context.transition with
      | .earlierContract supplied => fact source "Beim Altvertrag erfolgt gerade die vertragsgegenständliche Bereitstellung ab dem 1. Januar 2022 (Art. 229 § 57 Abs. 2 EGBGB)" supplied
      | .disputed | .contractFrom2022 => inconsistent
      | .unknown => gap source "Bereitstellungszeit der digitalen Leistung aus dem Altvertrag"]

def Review.temporal (r : Review) (source : String) : Guard :=
  consumerTransition r.context source

def Review.base (r : Review) (source : String) : Guard :=
  let contract : ConsumerContractScope.Facts := { contract := r.context.contract, asOf := r.context.asOf }
  .all [contract.base,contract.roles,contract.closed,r.temporal source,
    fact source "Dieser Vertrag ist im Übrigen rechtswirksam" contract.contract.otherwiseEffective,
    .check "Gegenstand der digitalen Bereitstellung ist bezeichnet" !r.context.product.id.isEmpty,
    r.context.product.kind.digital,
    fact source "Dies ist ein Mietvertrag mit der bezeichneten Leistungspflicht des Unternehmers" r.qualifiesAsLease,
    fact source "Der Unternehmer schuldet die Bereitstellung gerade dieses digitalen Produkts"
      r.context.product.objectOfPromisedSupplyByTrader]

def Review.direct (r : Review) : Guard := .all [
  r.base defectSource,
  match r.rental with
  | .directDigital => .top
  | .unknown => gap defectSource "Unmittelbare Miete des konkret bezeichneten Digitalprodukts"
  | .disputed => fact defectSource "Als Mietgegenstand bezeichnetes Digitalprodukt ist streitig" .disputed
  | _ => .bottom]

def Review.linkedPart (r : Review) (part : Component) : Guard := .all [
  r.base componentSource,
  match r.rental,part with
  | .linkedThing thing relation covered,.digitalPart product => .all [
      .check "Die konkrete Sache und ihr gleichfalls erfasster digitaler Bestandteil sind getrennt zugeordnet"
        (!thing.isEmpty && thing != product && product == r.context.product.id),
      fact componentSource
        (match relation with
         | .contained => "Das enthaltene Digitalprodukt gehört zur Sache im selben Mietvertrag"
         | .connected => "Das mit der Sache verbundene Digitalprodukt gehört zum selben Mietvertrag") covered]
  | .unknown,_ => gap componentSource "Mietsache mit enthaltenem oder verbundenem Digitalprodukt"
  | .disputed,_ => fact componentSource "Zusammensetzung des Mietgegenstands ist streitig" .disputed
  | _,_ => .bottom]

def Review.covers (r : Review) (part : Component) : Guard := .any [
  .all [r.direct,match part with
    | .wholeLease => .top
    | .digitalPart product => .check "Der geprüfte Digitalteil entspricht dem digitalen Mietprodukt" (product == r.context.product.id)
    | .physicalOrOtherPart _ => .bottom],
  r.linkedPart part]

inductive ReplacedRules where
  | defects | nonDelivery
  deriving Repr

def Review.defectRulesExcluded (r : Review) (part : Component) : Guard := r.covers part

def Review.deliveryRulesExcluded (r : Review) (part : Component) : Guard :=
  .all [r.covers part,.deny r.context.carrier]

def Review.carrierException (r : Review) (part : Component) : Guard :=
  .all [r.covers part,r.context.carrier]

def Review.digitalRulesInstead (r : Review) (part : Component) : ReplacedRules → Guard
  | .defects => r.defectRulesExcluded part
  | .nonDelivery => r.deliveryRulesExcluded part

inductive EndingGround where
  | nonDelivery (rightUnder327cAtReceipt : Evidence)
  | defect (rightUnder327mAtReceipt : Evidence)
  | change (rightUnder327rAtReceipt : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Ending where
  contract : String
  formed : Tick
  product : String
  declaration : Message
  ground : EndingGround
  expressesEndingOfThisLeasePart : Evidence := .unknown
  requiredParticipantsIncluded : Evidence := .unknown
  deriving Repr

def Review.declarationKey (r : Review) : LeaseRef :=
  ⟨r.context.contract.id,r.context.product.id,r.context.contract.business,r.context.contract.customer⟩

def Ending.groundApplies (e : Ending) (r : Review) : Guard :=
  match e.ground with
  | .nonDelivery right => .all [.deny r.context.carrier,
      fact settlementSource "Das Beendigungsrecht wegen Nichtbereitstellung nach § 327c bestand beim Zugang" right]
  | .defect right => fact settlementSource "Das Beendigungsrecht wegen Mangels nach § 327m bestand beim Zugang" right
  | .change right => .all [
      .check "Für § 327r wurde der Verbrauchervertrag ab dem 1. Januar 2022 abgeschlossen"
        (inForce ≤ r.context.contract.atTime),
      fact settlementSource "Das Beendigungsrecht wegen Änderung nach § 327r Abs. 3 und 4 bestand beim Zugang" right]
  | .other => .bottom
  | .unknown => gap settlementSource "Ausgeübter gesetzlicher digitaler Beendigungsgrund"
  | .disputed => fact settlementSource "Digitaler Beendigungsgrund ist streitig" .disputed

def Ending.effective (e : Ending) (r : Review) (part : Component) : Guard := .all [
  r.covers part,
  .check "Beendigungsgrund, Erklärung und untersuchter Mietvertrag beziehen sich auf dieses Digitalprodukt"
    (e.contract == r.context.contract.id && e.formed == r.context.contract.atTime && e.product == r.context.product.id &&
      e.formed ≤ e.declaration.made.atTime),
  fact settlementSource "Die Erklärung bringt die Beendigung gerade für den rechtlich erfassten Mietbestandteil zum Ausdruck"
    e.expressesEndingOfThisLeasePart,
  fact settlementSource "Die für die wirksame Ausübung erforderlichen Beteiligten sind einbezogen (§ 327o Abs. 1)"
    e.requiredParticipantsIncluded,
  e.declaration.delivered r.declarationKey e.formed r.context.asOf r.context.contract.customer r.context.contract.business
    settlementSource fun _ atTime => .all [
      .check "Die vertragsbeendende Erklärung ging im zeitlichen Anwendungsbereich des Digitalrechts zu"
        (inForce ≤ atTime),
      e.groundApplies r]]

def Ending.digitalSettlementInstead (e : Ending) (r : Review) (part : Component) : Guard := e.effective r part

structure SupplierAgreement where
  id : String
  formed : Occurrence
  provider : String
  retailer : String
  product : String
  consumerContract : String
  providerRole : RoleEvidence := .given .unknown
  retailerRole : RoleEvidence := .given .unknown
  otherwiseEffective : Evidence := .unknown
  servesDeliveryInThisConsumerContract : Evidence := .unknown
  section578b4AppliesInTime : Evidence := .unknown
  deriving Repr

def SupplierAgreement.bound (s : SupplierAgreement) (r : Review) : Guard := .all [
  r.covers (.digitalPart s.product),
  .check "Der vorgelagerte Vertrag steht zwischen dem Verbrauchervermieter und dem konkret bezeichneten Vertriebspartner"
    (!s.id.isEmpty && s.id != r.context.contract.id && !s.provider.isEmpty && s.provider != s.retailer &&
      s.provider != r.context.contract.customer && s.retailer == r.context.contract.business &&
      s.consumerContract == r.context.contract.id && s.product == r.context.product.id && s.formed.name == s.id),
  s.formed.observed r.context.asOf "Zeitpunkt des Abschlusses des geprüften Unternehmervertrags" [supplierSource],
  s.providerRole.guard s.provider s.id s.formed.atTime r.context.asOf false,
  s.retailerRole.guard s.retailer s.id s.formed.atTime r.context.asOf false,
  fact supplierSource "Dieser Unternehmervertrag besteht im Übrigen wirksam" s.otherwiseEffective,
  fact supplierSource "Er dient der digitalen Bereitstellung gerade aus diesem konkreten Verbrauchermietvertrag"
    s.servesDeliveryInThisConsumerContract,
  fact supplierSource "§ 578b Abs. 4 ist auf die geprüfte Unternehmerstufe zeitlich anwendbar"
    s.section578b4AppliesInTime]

structure CureExpense where
  supplierContract : String
  consumerContract : String
  product : String
  retailer : String
  claim : String
  incurred : Occurrence
  burdenUnder327lForThisExpense : Evidence := .unknown
  deriving Repr

def CureExpense.leaseRecourseExcluded (e : CureExpense) (r : Review) (s : SupplierAgreement) : Guard := .all [
  s.bound r,
  .check "Aufwendung und Rückgriff sind genau dieser Bereitstellung und den bezeichneten Vertragsstufen zugeordnet"
    (e.supplierContract == s.id && e.consumerContract == s.consumerContract && e.product == s.product &&
      e.retailer == s.retailer && !e.claim.isEmpty && !e.incurred.name.isEmpty &&
      s.formed.atTime ≤ e.incurred.atTime && r.context.contract.atTime ≤ e.incurred.atTime),
  e.incurred.observed r.context.asOf "Geprüfte konkrete Nacherfüllungsaufwendung ist entstanden" [supplierSource],
  fact supplierSource "Der Unternehmer hat gerade diese Aufwendung dem Verbraucher gegenüber nach § 327l zu tragen"
    e.burdenUnder327lForThisExpense]

def CureExpense.digitalRecourseInstead (e : CureExpense) (r : Review) (s : SupplierAgreement) : Guard := .all [
  e.leaseRecourseExcluded r s,
  .check "Der Unternehmervertrag erfüllt die zeitliche Anknüpfung der §§ 327t und 327u nach Art. 229 § 57 Abs. 4 EGBGB"
    (inForce ≤ s.formed.atTime)]

def Review.findings (r : Review) (part : Component) : List (Branch String) :=
  let subject := r.context.contract.id ++ " · " ++ part.label
  [emit "578b-digital-lease-defect-rules-excluded" [defectSource] subject
    "§ 535 Abs. 1 Satz 2 und §§ 536 bis 536d finden für die geprüfte Mängelfrage keine Anwendung."
    (r.defectRulesExcluded part),
   emit "578b-digital-lease-non-delivery-rules-excluded" [deliverySource] subject
    "§ 543 Abs. 2 Satz 1 Nr. 1 und Abs. 4 finden für die geprüfte Nichtbereitstellung keine Anwendung."
    (r.deliveryRulesExcluded part),
   emit "578b-digital-rules-instead-for-defects" [substituteSource,defectSource] subject
    "Für den Ausschluss der mietrechtlichen Mängelregeln gelten an ihrer Stelle die Vorschriften über digitale Produkte."
    (r.digitalRulesInstead part .defects),
   emit "578b-digital-rules-instead-for-non-delivery" [substituteSource,deliverySource] subject
    "Für den Ausschluss der mietrechtlichen Regeln zur Nichtbereitstellung gelten an ihrer Stelle die Vorschriften über digitale Produkte."
    (r.digitalRulesInstead part .nonDelivery),
   emit "578b-exclusive-carrier-exception" [carrierSource] subject
    "Bei dem ausschließlich als Träger digitaler Inhalte dienenden körperlichen Datenträger greift der Ausschluss der Nichtbereitstellungsregeln nicht."
    (r.carrierException part),
   emit "578b-linked-object-digital-component" [componentSource] subject
    "Der abgefragte Vertragsbestandteil gehört zum Digitalteil der Miete einer Sache mit Digitalprodukt."
    (r.linkedPart part)]

def Ending.findings (e : Ending) (r : Review) (part : Component) : List (Branch String) :=
  let subject := r.context.contract.id ++ " · " ++ part.label
  [emit "578b-lease-returns-and-limitation-excluded" [settlementSource] subject
    "Nach wirksamer Beendigung aus dem bezeichneten Digitalgrund greifen §§ 546 bis 548 für diesen Gegenstand nicht."
    (e.effective r part) (e.declaration.received.when?.bind Moment.tick?),
   emit "578b-digital-settlement-rules-instead" [settlementSubstituteSource] subject
    "Für die Abwicklung dieses beendeten Digitalbestandteils gelten anstelle der ausgeschlossenen Mietregeln die Vorschriften über digitale Produkte."
    (e.digitalSettlementInstead r part) (e.declaration.received.when?.bind Moment.tick?)]

def CureExpense.findings (e : CureExpense) (r : Review) (s : SupplierAgreement) : List (Branch String) :=
  [emit "578b-lease-recourse-excluded-for-327l-expense" [supplierSource] e.claim
    "§ 536a Abs. 2 ist für den Rückgriff wegen genau dieser nach § 327l zu tragenden Aufwendung ausgeschlossen."
    (e.leaseRecourseExcluded r s) (some e.incurred.atTime),
   emit "578b-digital-recourse-rules-instead" [supplierSubstituteSource] e.claim
    "Anstelle von § 536a Abs. 2 gelten für diesen Rückgriff die Vorschriften des digitalen Vertriebsrückgriffs."
    (e.digitalRecourseInstead r s) (some e.incurred.atTime)]

namespace Examples

private def moment (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,sec⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def formed := tick (moment 2031 4 1)
private def now := tick (moment 2031 12 12)
private def ctx : DigitalProductScope.Context := {
  contract := ⟨"Digitalmiete T39","Peri Voß","Archiv GmbH",formed,.yes,.yes,.given .yes,.given .yes,.yes⟩
  asOf := now
  product := {
    id := "Digitaler Bildbestand B39"
    kind := .content ⟨.yes,.yes⟩
    objectOfPromisedSupplyByTrader := .yes
    carrier := .noPhysicalCarrier}
  transition := .contractFrom2022 }
private def direct : Review := ⟨ctx,.directDigital,.yes⟩
private def disc : Review := {direct with context := {ctx with product := {ctx.product with carrier := .carriesOnlyThisContent}}}
private def linked : Review := {direct with rental := .linkedThing "Projektionsgerät U39" .connected .yes}
private def digital := Component.digitalPart ctx.product.id
private def physical := Component.physicalOrOtherPart "Projektionsgerät U39"
private def ending (r : Review) (ground : EndingGround) (receipt : Moment := moment 2031 5 9) : Ending :=
  let c := r.context.contract
  let action := "Verbraucherbeendigung E39"
  let received := tick receipt
  let made := received - 86400
  ⟨c.id,c.atTime,r.context.product.id,
    ⟨r.declarationKey,c.atTime,⟨action,made,.yes⟩,c.customer,c.business,.occurred receipt,
      some (.assessed ⟨action,c.business,⟨made,received,.yes,.yes⟩,.yes⟩)⟩,ground,.yes,.yes⟩
private def wrongAddressee : Ending :=
  let e := ending direct (.defect .yes)
  {e with declaration := {e.declaration with recipient := "Andere Gesellschaft"}}
private def noReceipt : Ending :=
  let e := ending direct (.defect .yes)
  {e with declaration := {e.declaration with access := none,received := .unknown}}
private def oldDirect : Review := {direct with context := {ctx with
  contract := {ctx.contract with atTime := tick (moment 2021 12 31 86399)}
  transition := .earlierContract .yes}}
private def earlierSupplyLease : Review := {oldDirect with context.contract.atTime := tick (moment 2021 10 2)}
private def earlyEnding := ending earlierSupplyLease (.defect .yes) (moment 2021 12 31 86399)
private def inconsistentTransition : Review := {direct with context.transition := .earlierContract .yes}
private def provider : SupplierAgreement :=
  ⟨"Vertrieb D39",⟨"Vertrieb D39",tick (moment 2031 2 4),.yes⟩,"Vertrieb GmbH",ctx.contract.business,ctx.product.id,
    ctx.contract.id,.given .yes,.given .yes,.yes,.yes,.yes⟩
private def expense : CureExpense :=
  ⟨provider.id,ctx.contract.id,ctx.product.id,ctx.contract.business,"Wiederherstellung Bildbestand",
    ⟨"Nacherfüllungsaufwand entstanden",tick (moment 2031 5 2),.yes⟩,.yes⟩

set_option maxHeartbeats 18000000
set_option maxRecDepth 15000

theorem defect_replacement_and_carrier_exception_distinguish_statutory_topics :
    (direct.defectRulesExcluded .wholeLease).established ∧
    (direct.deliveryRulesExcluded .wholeLease).established ∧
    (disc.defectRulesExcluded .wholeLease).established ∧
    (disc.deliveryRulesExcluded .wholeLease).established false ∧
    (disc.carrierException .wholeLease).established ∧
    (disc.digitalRulesInstead .wholeLease .defects).established ∧
    (disc.digitalRulesInstead .wholeLease .nonDelivery).established false ∧
    ({direct with qualifiesAsLease := .no}.defectRulesExcluded .wholeLease).established false := by decide

theorem linked_lease_exclusions_follow_only_the_identified_digital_component :
    (linked.linkedPart digital).established ∧
    (linked.defectRulesExcluded digital).established ∧
    (linked.defectRulesExcluded physical).established false ∧
    (linked.deliveryRulesExcluded .wholeLease).established false ∧
    ((ending linked (.defect .yes)).effective linked physical).established false ∧
    ((ending linked (.defect .yes)).effective linked digital).established := by decide

theorem settlement_exclusion_requires_received_exercise_and_preserves_ground_specific_dates :
    ((ending direct (.nonDelivery .yes)).effective direct .wholeLease).established ∧
    ((ending direct (.change .yes)).digitalSettlementInstead direct .wholeLease).established ∧
    ((ending direct .other).effective direct .wholeLease).established false ∧
    (wrongAddressee.effective direct .wholeLease).established false ∧
    (noReceipt.effective direct .wholeLease).established = false ∧
    (noReceipt.effective direct .wholeLease).established false = false ∧
    ((ending disc (.nonDelivery .yes)).effective disc .wholeLease).established false ∧
    (oldDirect.defectRulesExcluded .wholeLease).established ∧
    ((ending oldDirect (.change .yes)).effective oldDirect .wholeLease).established false := by decide

theorem replacement_in_supply_chain_keeps_the_identified_expense_and_agreement :
    (expense.leaseRecourseExcluded direct provider).established ∧
    (expense.digitalRecourseInstead linked provider).established ∧
    ({expense with burdenUnder327lForThisExpense := .no}.leaseRecourseExcluded direct provider).established false ∧
    ({expense with product := "Nicht verbundenes Produkt"}.leaseRecourseExcluded direct provider).established false ∧
    (expense.digitalRecourseInstead direct {provider with formed := {provider.formed with atTime := tick (moment 2021 12 31)}}).established false := by decide

theorem digital_transition_respects_the_date_of_receipt_and_consistent_conclusion :
    (earlyEnding.effective earlierSupplyLease .wholeLease).established false ∧
    ((ending earlierSupplyLease (.defect .yes) (moment 2022 1 1)).effective earlierSupplyLease .wholeLease).established ∧
    (inconsistentTransition.defectRulesExcluded .wholeLease).established = false ∧
    (inconsistentTransition.defectRulesExcluded .wholeLease).established false = false ∧
    ({direct with context.transition := .unknown}.defectRulesExcluded .wholeLease).established := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"DPL-" ++ id,description,findings,some now,[],[]⟩

def cases : List PackageCase := [
  demo "DIGITALE-MIETE-DOWNLOAD" "Die Unternehmerin vermietet der Verbraucherin den bezeichneten Digitalbestand zum Herunterladen."
    (direct.findings .wholeLease),
  demo "DIGITALE-MIETE-REINER-DATENTRAEGER" "Die geschuldete Bereitstellung erfolgt auf einem körperlichen Datenträger, der ausschließlich den Digitalinhalt trägt."
    (disc.findings .wholeLease),
  demo "PROJEKTIONSGERAET-DIGITALER-TEIL" "Die Verbraucherin mietet ein Projektionsgerät mit verbundenem Digitalbestand. Geprüft ist der digitale Vertragsbestandteil."
    (linked.findings digital ++ (ending linked (.defect .yes)).findings linked digital),
  demo "PROJEKTIONSGERAET-PHYSISCHER-TEIL" "Beim selben Vertrag wird eine Anwendung der Ausschlüsse auf das Projektionsgerät selbst geprüft."
    (linked.findings physical ++ (ending linked (.defect .yes)).findings linked physical),
  demo "ENDE-WEGEN-NICHTBEREITSTELLUNG" "Die Beendigung wegen bestätigter Nichtbereitstellung ist bei der konkret zugeordneten Unternehmerin zugegangen."
    ((ending direct (.nonDelivery .yes)).findings direct .wholeLease),
  demo "ENDE-WEGEN-AENDERUNG" "Der nach 2021 geschlossene Mietvertrag wird durch zugegangene Erklärung aus dem belegten digitalen Änderungsgrund beendet."
    ((ending direct (.change .yes)).findings direct .wholeLease),
  demo "ENDE-AENDERUNG-ALTVERTRAG" "Die vertragsgegenständliche Bereitstellung aus dem Altvertrag erfolgt ab 2022. Für die Beendigung wegen Änderung wird die eigene zeitliche Grenze geprüft."
    (oldDirect.findings .wholeLease ++ (ending oldDirect (.change .yes)).findings oldDirect .wholeLease),
  demo "ENDE-ZUGANG-VOR-DIGITALRECHT" "Der Altvertrag sieht die Bereitstellung ab 2022 vor. Die Beendigungserklärung wegen eines behaupteten digitalen Mangels geht noch am 31. Dezember 2021 zu."
    (earlyEnding.findings earlierSupplyLease .wholeLease),
  demo "VERTRAGSDATUM-UND-ALTVERTRAG-WIDERSPRUCH" "Ein belegtes Vertragsdatum im Jahr 2031 steht der Angabe gegenüber, der Vertrag gehöre in den Übergangszweig für vor 2022 geschlossene Verträge."
    (inconsistentTransition.findings .wholeLease),
  demo "ENDE-EMPFAENGER-STIMMT-NICHT" "Der Beendigungsbeleg ist einem anderen Empfänger als der Unternehmerin zugeordnet."
    (wrongAddressee.findings direct .wholeLease),
  demo "ENDE-ZUGANG-UNGEKLAERT" "Die Akte enthält eine Erklärung, lässt ihren Zugang bei der Unternehmerin aber offen."
    (noReceipt.findings direct .wholeLease),
  demo "RUECKGRIFF-KONKRETE-NACHERFUELLUNG" "Der Vertriebsvertrag dient derselben digitalen Vermietung. Der Unternehmer trägt den zugeordneten Aufwand nach § 327l."
    (expense.findings direct provider),
  demo "RUECKGRIFF-FREMDER-AUFWAND" "Der Vorgang ist dem Vertrag zugeordnet. Die konkret bezeichnete Aufwendung war nachweislich nicht nach § 327l zu tragen."
    ({expense with burdenUnder327lForThisExpense := .no}.findings direct provider)]

end Examples

def package : Package := ⟨"digital-product-leases","Miete digitaler Produkte und digitaler Bestandteile (§ 578b BGB)",Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductLeases
