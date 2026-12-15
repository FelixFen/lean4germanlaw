import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.MaritimeProcedure

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev competenceSource := "hgb.618.1.1.salvor-application-to-court-of-main-action"
abbrev paymentSource := "hgb.618.1.2.interim-payment-of-equitable-amount-for-salvage-claim"
abbrev conditionsSource := "hgb.618.1.3.order-regulates-conditions-of-payment"
abbrev withoutGroundsSource := "hgb.618.2.1.order-available-without-zpo-grounds"
abbrev actionSource := "hgb.619.1.1.enforcement-action-of-ship-creditor-servable-on-master"
abbrev arrestSource := "hgb.619.1.2.arrest-judgment-or-order-servable-on-master"
abbrev addresseeSource := "hgb.619.1.3.service-on-master-or-on-skipper-of-inland-vessel"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-! ### § 618: Einstweilige Verfügung eines Bergers -/

inductive Demand where
  | salvageReward | specialCompensation | salvageCosts | other
  deriving BEq, DecidableEq, Repr

structure Interim where
  salvor : String
  debtor : String
  atTime : Moment
  demand : Demand
  /-- Antrag des Bergers im Sinne des § 574 Absatz 1. -/
  applicationBySalvor : Evidence := .unknown
  courtOfMainAction : Evidence := .unknown
  /-- Ob der konkret beantragte Betrag billig und gerecht ist; Betrag und Bedingungen setzt das Gericht fest. -/
  amountEquitable : Evidence := .unknown
  /-- Verfügungsgrund nach den §§ 935, 940 ZPO; dient nur der Fallbeschreibung, kein Guard liest es (Satz 2). -/
  zpoGrounds : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Interim.scope (a : Interim) (source : String) : Guard := .all [
  .check "Berger und Schuldner sind bezeichnet" (!a.salvor.isEmpty && !a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Interim.competent (a : Interim) : Guard := .all [
  a.scope competenceSource,
  .fact "Der Berger hat den Antrag gestellt" a.applicationBySalvor [competenceSource],
  .fact "Das Gericht ist für die Hauptsache zuständig" a.courtOfMainAction [competenceSource]]

def Interim.salvageClaim (a : Interim) : Guard :=
  .check "Es geht um Bergelohn oder Sondervergütung" (a.demand == .salvageReward || a.demand == .specialCompensation)

/-- Billigkeit und Bedingungen sind Inhalt der gerichtlichen Festsetzung, keine Voraussetzung der Verfügung. -/
def Interim.payment (a : Interim) : Guard := .all [a.competent, a.salvageClaim]

/-- Eigene Aussage zur Höhe: Ein überhöhter Antrag schließt die Verfügung nicht aus, nur die beantragte Höhe. -/
def Interim.amount (a : Interim) : Guard := .all [
  a.payment,
  .fact "Der beantragte Abschlag ist ein billiger und gerechter Betrag" a.amountEquitable [paymentSource]]

def Interim.conditions (a : Interim) : Guard := .all [a.competent, a.salvageClaim]

/-- Die Verfügungsgründe der §§ 935, 940 ZPO werden bewusst nicht geprüft (Satz 2). -/
def Interim.withoutGrounds (a : Interim) : Guard := .all [a.payment, a.scope withoutGroundsSource]

def Interim.findings (a : Interim) : List (Branch String) :=
  let b := branch (a.salvor ++ " gegen " ++ a.debtor) a.atTime.tick?
  [b "competent" [competenceSource]
     "Das Gericht der Hauptsache kann auf Antrag des Bergers eine einstweilige Verfügung erlassen" a.competent,
   b "payment" [paymentSource]
     "Der Schuldner kann zu einer Abschlagszahlung in billiger Höhe verpflichtet werden" a.payment,
   b "amount" [paymentSource]
     "Der Abschlag ist in der beantragten Höhe festsetzbar" a.amount,
   b "conditions" [conditionsSource]
     "Die Verfügung kann die Bedingungen der Leistung regeln" a.conditions,
   b "without-grounds" [withoutGroundsSource]
     "Die Verfügung kann ergehen, auch wenn die Verfügungsgründe der §§ 935, 940 ZPO fehlen" a.withoutGrounds]

/-! ### § 619: Zustellungen an den Kapitän oder Schiffer -/

inductive Document where
  | enforcementAction | arrestJudgment | arrestOrder | other
  deriving BEq, DecidableEq, Repr

inductive Vessel where
  | seaShip | inlandVessel
  deriving BEq, DecidableEq, Repr

inductive Addressee where
  | master | skipper | owner
  deriving BEq, DecidableEq, Repr

structure Service where
  party : String
  atTime : Moment
  document : Document
  vessel : Vessel
  addressee : Addressee
  /-- Der Kläger ist Schiffsgläubiger. -/
  shipCreditor : Evidence := .unknown
  /-- Der Empfänger ist Kapitän beziehungsweise Schiffer des Schiffes, auf das sich Klage oder Arrest beziehen. -/
  concernsThisShip : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Service.scope (a : Service) (source : String) : Guard := .all [
  .check "Die Partei ist bezeichnet" (!a.party.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Der Empfänger ist Kapitän beziehungsweise Schiffer des Schiffes, auf das sich Klage oder Arrest beziehen" a.concernsThisShip [source]]

def Service.actionServable (a : Service) : Guard := .all [
  a.scope actionSource,
  .check "Es handelt sich um eine Klage auf Duldung der Zwangsvollstreckung in ein Schiff" (a.document == .enforcementAction),
  .fact "Der Kläger ist Schiffsgläubiger" a.shipCreditor [actionSource]]

def Service.arrestServable (a : Service) : Guard := .all [
  a.scope arrestSource,
  .check "Es handelt sich um ein Urteil oder einen Beschluss im Arrestverfahren" (a.document == .arrestJudgment || a.document == .arrestOrder)]

def Service.rightAddressee (a : Service) : Bool :=
  (a.vessel == .seaShip && a.addressee == .master) || (a.vessel == .inlandVessel && a.addressee == .skipper)

def Service.onMaster (a : Service) : Guard := .all [
  a.scope addresseeSource,
  .any [a.actionServable, a.arrestServable],
  .check "Zugestellt wird dem Kapitän des Schiffes beziehungsweise dem Schiffer des Binnenschiffs" a.rightAddressee]

def Service.findings (a : Service) : List (Branch String) :=
  let b := branch a.party a.atTime.tick?
  [b "action" [actionSource]
     "Die Klage des Schiffsgläubigers kann dem Kapitän beziehungsweise Schiffer zugestellt werden" a.actionServable,
   b "arrest" [arrestSource]
     "Das Urteil oder der Beschluss im Arrestverfahren kann dem Kapitän beziehungsweise Schiffer zugestellt werden" a.arrestServable,
   b "addressee" [addresseeSource]
     "Die Zustellung an den Kapitän, bei Binnenschiffen an den Schiffer, ist zulässig" a.onMaster]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def interim : Interim :=
  { salvor := "Nordsee Bergung GmbH", debtor := "Hanse Reederei GmbH", atTime := evaluation, demand := .salvageReward,
    applicationBySalvor := .yes, courtOfMainAction := .yes, amountEquitable := .yes,
    zpoGrounds := .no, pinnedVersionApplies := .yes }

theorem interim_order_needs_salvor_application_and_competent_court :
    interim.competent.established ∧ interim.payment.established ∧ interim.conditions.established ∧
    ({ interim with applicationBySalvor := .no } : Interim).competent.established false ∧
    ({ interim with courtOfMainAction := .no } : Interim).payment.established false ∧
    ({ interim with demand := .other } : Interim).payment.established false ∧
    interim.amount.established ∧
    !({ interim with amountEquitable := .unknown } : Interim).amount.established ∧
    ({ interim with amountEquitable := .no } : Interim).amount.established false ∧
    ({ interim with amountEquitable := .no } : Interim).payment.established ∧
    ({ interim with amountEquitable := .no } : Interim).conditions.established := by decide +kernel

theorem interim_order_does_not_depend_on_zpo_grounds :
    interim.withoutGrounds.established ∧
    ({ interim with zpoGrounds := .yes } : Interim).withoutGrounds.established ∧
    ({ interim with zpoGrounds := .unknown } : Interim).withoutGrounds.established ∧
    ({ interim with demand := .specialCompensation } : Interim).withoutGrounds.established ∧
    ({ interim with demand := .salvageCosts } : Interim).withoutGrounds.established false := by decide +kernel

/-- Satz 2 allgemein: Der Verfügungsgrund ändert das Ergebnis für keinen Beleg. -/
theorem interim_order_ignores_zpo_grounds_for_every_evidence (a : Interim) (e : Evidence) :
    ({ a with zpoGrounds := e } : Interim).withoutGrounds.established = a.withoutGrounds.established := rfl

def action : Service :=
  { party := "Werft Elbe AG", atTime := evaluation, document := .enforcementAction, vessel := .seaShip,
    addressee := .master, shipCreditor := .yes, concernsThisShip := .yes, pinnedVersionApplies := .yes }
def arrestOrder : Service := { action with document := .arrestOrder, shipCreditor := .unknown }
def inland : Service := { action with vessel := .inlandVessel, addressee := .skipper }
def inlandArrest : Service := { inland with document := .arrestOrder, shipCreditor := .unknown }

theorem service_goes_to_master_or_inland_skipper_for_ship_proceedings :
    action.onMaster.established ∧ arrestOrder.onMaster.established ∧ arrestOrder.arrestServable.established ∧
    inland.onMaster.established ∧
    ({ action with addressee := .skipper } : Service).onMaster.established false ∧
    ({ inland with addressee := .master } : Service).onMaster.established false ∧
    ({ action with addressee := .owner } : Service).onMaster.established false ∧
    ({ action with shipCreditor := .no } : Service).actionServable.established false ∧
    ({ action with document := .other } : Service).onMaster.established false ∧
    !({ action with concernsThisShip := .unknown } : Service).onMaster.established ∧
    ({ action with concernsThisShip := .no } : Service).onMaster.established false ∧
    inlandArrest.onMaster.established := by decide +kernel

private def interimCase (id description : String) (a : Interim) : PackageCase :=
  ⟨"hgb-maritime-procedure-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Voraussetzungen der einstweiligen Verfügung des Bergers nach § 618. Betrag und Bedingungen setzt das Gericht fest; ob der beantragte Betrag billig ist, ist eine eigene Aussage zur Höhe und wird als Beleg eingegeben. Die Verfügungsgründe der §§ 935, 940 ZPO werden nicht verlangt."]⟩

private def serviceCase (id description : String) (a : Service) : PackageCase :=
  ⟨"hgb-maritime-procedure-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist allein, ob an den Kapitän oder Schiffer zugestellt werden darf (§ 619). Widerlegt heißt nur, dass der Sonderweg des § 619 nicht trägt; die Zustellung nach den allgemeinen Regeln der ZPO bleibt möglich. Die Wirksamkeit der Zustellung im Übrigen bleibt offen."]⟩

def cases : List PackageCase := [
  interimCase "salvor-interim-payment" "Der Berger beantragt beim Gericht der Hauptsache einen billigen Abschlag auf den Bergelohn samt Zahlungsbedingungen." interim,
  interimCase "special-compensation" "Der Berger verlangt einen Abschlag auf die Sondervergütung."
    { interim with demand := .specialCompensation },
  interimCase "no-zpo-grounds" "Verfügungsgründe nach §§ 935, 940 ZPO liegen nicht vor; die Verfügung ist dennoch möglich."
    { interim with zpoGrounds := .no },
  interimCase "other-claim" "Der Antrag betrifft einen anderen Anspruch als Bergelohn oder Sondervergütung."
    { interim with demand := .other },
  interimCase "no-salvor-application" "Der Antrag stammt nicht von einem Berger im Sinne des § 574 Absatz 1."
    { interim with applicationBySalvor := .no },
  interimCase "wrong-court" "Das angerufene Gericht ist für die Hauptsache nicht zuständig."
    { interim with courtOfMainAction := .no },
  interimCase "amount-open" "Ob der verlangte Abschlag billig und gerecht ist, ist offen."
    { interim with amountEquitable := .unknown },
  interimCase "amount-excessive" "Der Berger verlangt einen überhöhten Abschlag; das Gericht kann einen niedrigeren, billigen Betrag festsetzen."
    { interim with amountEquitable := .no },
  serviceCase "action-on-master" "Die Duldungsklage eines Schiffsgläubigers wird dem Kapitän des Seeschiffs zugestellt." action,
  serviceCase "arrest-order-on-master" "Ein Arrestbeschluss in das Schiff wird dem Kapitän zugestellt." arrestOrder,
  serviceCase "inland-skipper" "Die Klage betrifft ein Binnenschiff und wird dem Schiffer zugestellt." inland,
  serviceCase "skipper-on-sea-ship" "Zugestellt wird einem Schiffer, obwohl ein Seeschiff betroffen ist."
    { action with addressee := .skipper },
  serviceCase "not-a-ship-creditor" "Der Kläger ist kein Schiffsgläubiger."
    { action with shipCreditor := .no },
  serviceCase "owner-addressee" "Zugestellt wird dem Eigentümer statt dem Kapitän; § 619 trägt nicht, die allgemeinen Zustellungsregeln der ZPO bleiben anwendbar."
    { action with addressee := .owner },
  serviceCase "other-ship-open" "Ob das Verfahren das Schiff betrifft, auf dem zugestellt wird, ist offen."
    { action with concernsThisShip := .unknown },
  serviceCase "other-ship-master" "Zugestellt wird dem Kapitän eines anderen Schiffes als dem, auf das sich die Klage bezieht."
    { action with concernsThisShip := .no },
  serviceCase "inland-arrest-on-skipper" "Ein Arrestbeschluss in ein Binnenschiff wird dem Schiffer zugestellt." inlandArrest
]

end Examples

def package : Package := ⟨"maritime-procedure", "Verfahrensvorschriften im Seehandel nach §§ 618–619 HGB", Examples.cases⟩

end GermanLegalLean.HGB.MaritimeProcedure
