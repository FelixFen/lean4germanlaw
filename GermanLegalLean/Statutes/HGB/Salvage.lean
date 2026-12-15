import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.Salvage

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev nr1Source := "hgb.574.1.nr1.help-to-endangered-property-in-sea-waters"
abbrev nr2Source := "hgb.574.1.nr2.help-to-endangered-sea-ship-in-inland-waters"
abbrev nr3Source := "hgb.574.1.nr3.help-to-inland-property-from-a-sea-ship"
abbrev floatSource := "hgb.574.2.1.floating-device-counts-as-ship"
abbrev freightSource := "hgb.574.2.2.endangered-freight-claim-counts-as-property"
abbrev fixedSource := "hgb.574.2.nr1.permanently-fixed-shore-object-excluded"
abbrev platformSource := "hgb.574.2.nr2.mineral-platform-and-drilling-rig-excluded"
abbrev careSource := "hgb.574.3.1.salvor-owes-due-care"
abbrev callSource := "hgb.574.3.2.salvor-calls-other-salvors-when-circumstances-require"
abbrev acceptSource := "hgb.574.3.3.salvor-accepts-reasonably-requested-intervention"
abbrev coopSource := "hgb.574.4.1.owner-and-master-cooperate-with-salvor"
abbrev takeBackSource := "hgb.574.4.2.take-back-on-reasonable-request"
abbrev envSalvorSource := "hgb.575.1.1.salvor-prevents-environmental-damage"
abbrev envOwnerSource := "hgb.575.1.2.owner-and-master-prevent-environmental-damage"
abbrev envVoidSource := "hgb.575.1.3.deviating-agreement-void"
abbrev envDefSource := "hgb.575.2.1.environmental-damage-defined"
abbrev successSource := "hgb.576.1.1.successful-salvage-gives-salvage-reward"
abbrev sameOwnerSource := "hgb.576.1.2.same-owner-of-salvaged-and-salvaging-ship"
abbrev expensesSource := "hgb.576.2.1.reward-includes-expenses"
abbrev chargesSource := "hgb.576.2.2.salvage-costs-are-not-included"
abbrev proportionSource := "hgb.576.3.1.owners-pay-in-proportion-to-values"
abbrev incentiveSource := "hgb.577.1.1.reward-creates-an-incentive"
abbrev criteriaSource := "hgb.577.1.2.ten-criteria-considered"
abbrev capSource := "hgb.577.2.1.reward-capped-at-salvaged-value"
abbrev specialSource := "hgb.578.1.1.special-compensation-for-environmental-threat"
abbrev specialSameSource := "hgb.578.1.2.special-compensation-when-same-owner"
abbrev unkostenSource := "hgb.578.2.1.special-compensation-equals-expenses"
abbrev equipmentSource := "hgb.578.2.2.expenses-include-equipment-and-personnel"
abbrev equipCriteriaSource := "hgb.578.2.3.criteria-8-to-10-for-equipment-and-personnel"
abbrev uplift30Source := "hgb.578.3.1.uplift-up-to-30-percent-for-environmental-damage-prevented"
abbrev uplift100Source := "hgb.578.3.2.uplift-up-to-100-percent-if-equitable"
abbrev priorContractSource := "hgb.579.1.no-reward-for-performance-of-a-prior-contract"
abbrev prohibitionSource := "hgb.579.2.no-reward-against-express-reasonable-prohibition"
abbrev faultSource := "hgb.580.1.reward-reduced-or-denied-for-fault-or-fraud"
abbrev specialFaultSource := "hgb.580.2.special-compensation-denied-for-fault-or-negligence"
abbrev splitSource := "hgb.581.1.1.owner-two-thirds-master-and-crew-one-sixth-each"
abbrev planSource := "hgb.581.2.1.master-distributes-by-announced-plan"
abbrev voidSplitSource := "hgb.581.3.1.deviation-to-the-detriment-of-master-and-crew-void"
abbrev tugSource := "hgb.581.4.1.distribution-rules-not-applied-to-salvage-and-tug-vessels"
abbrev shareSource := "hgb.582.1.1.each-salvor-only-a-share-of-the-reward"
abbrev shareCriteriaSource := "hgb.582.1.2.shares-follow-the-criteria-of-section-577"
abbrev fullSource := "hgb.582.2.1.full-reward-after-unreasonable-request"
abbrev rescuedSource := "hgb.583.1.1.rescued-persons-owe-nothing"
abbrev lifeShareSource := "hgb.583.2.1.life-saver-claims-appropriate-share"
abbrev lifeDirectSource := "hgb.583.2.2.direct-claim-against-owners-for-the-reduction"
abbrev authorityCargoSource := "hgb.584.1.1.owner-and-master-contract-for-goods-on-board"
abbrev authorityShipSource := "hgb.584.1.2.master-contracts-for-the-ship-owner"
abbrev influenceSource := "hgb.584.2.nr1.contract-under-undue-influence-or-danger-and-unfair"
abbrev imbalanceSource := "hgb.584.2.nr2.remuneration-excessively-high-or-low"
abbrev shipLienSource := "hgb.585.1.1.ship-creditor-rights-on-the-salvaged-ship"
abbrev pledgeSource := "hgb.585.2.1.pledge-on-other-salvaged-things"
abbrev retentionSource := "hgb.585.2.2.retention-for-the-sole-possessor"
abbrev securityOfferedSource := "hgb.585.3.nr1.pledge-not-assertable-against-sufficient-security"
abbrev stateImmuneSource := "hgb.585.3.nr2.pledge-not-assertable-against-immune-state-property"
abbrev humanitarianSource := "hgb.585.3.nr3.pledge-not-assertable-against-humanitarian-state-cargo"
abbrev priorityAllSource := "hgb.586.1.1.pledge-ranks-before-all-other-pledges"
abbrev laterFirstSource := "hgb.586.2.1.later-claim-ranks-first"
abbrev equalSource := "hgb.586.2.2.simultaneous-claims-rank-equally"
abbrev averageSource := "hgb.586.2.3.same-rule-against-general-average-pledge"
abbrev expireSource := "hgb.586.3.1.pledge-expires-one-year-after-claim-arose"
abbrev seizureSource := "hgb.586.3.2.seizure-in-time-preserves-the-pledge"
abbrev enforceSource := "hgb.586.4.1.satisfaction-by-enforcement"
abbrev suitSource := "hgb.586.4.2.suit-against-the-master-for-undelivered-things"
abbrev judgmentSource := "hgb.586.4.3.judgment-against-the-master-binds-the-owner"
abbrev securityDemandSource := "hgb.587.1.1.salvor-may-demand-security"
abbrev stateExceptionSource := "hgb.587.1.2.no-security-from-immune-state-ship"
abbrev ensureCargoSource := "hgb.587.2.1.ship-owner-ensures-cargo-security-before-release"
abbrev removalSource := "hgb.587.3.1.no-removal-without-consent-before-satisfaction-or-security"
abbrev masterLiableSource := "hgb.587.4.1.master-liable-for-cargo-delivered-contrary-to-removal-ban"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Alle zehn Kriterien des § 577 Absatz 1 Satz 2 sind berücksichtigt. -/
private def covers (xs ns : List Nat) : Bool := ns.all xs.contains

private def allCriteria : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Eigentümer des Schiffes, Schiffer oder Kapitän, Eigentümer eines sonstigen Gegenstands, sonstige Person. -/
inductive Role where
  | owner | master | assetOwner | other
  deriving BEq, DecidableEq, Repr

inductive ClaimKind where
  | reward | special | costs | other
  deriving BEq, DecidableEq, Repr

/-! ### §§ 574 und 575: Berger, Pflichten, Umweltschaden -/

inductive Water where
  | sea | inland
  deriving BEq, DecidableEq, Repr

inductive Thing where
  | seaShip | inlandShip | floatingDevice | freightClaim | property | platform
  deriving BEq, DecidableEq, Repr

inductive Harm where
  | health | marineLife | marineResources | other
  deriving BEq, DecidableEq, Repr

inductive Cause where
  | pollution | contamination | fire | explosion | similarSerious | other
  deriving BEq, DecidableEq, Repr

structure Aid where
  helper : String
  atTime : Moment
  water : Water := .sea
  thing : Thing := .seaShip
  /-- Die Hilfe wird von einem Seeschiff aus geleistet. -/
  fromSeaShip : Evidence := .unknown
  inDanger : Evidence := .unknown
  helped : Evidence := .unknown
  fixedPermanent : Evidence := .unknown
  platformOnSite : Evidence := .unknown
  person : Role := .other
  othersNeeded : Evidence := .unknown
  requestReasonable : Evidence := .unknown
  broughtToSafety : Evidence := .unknown
  takeBackRequest : Evidence := .unknown
  agreementDeviates : Evidence := .unknown
  significant : Evidence := .unknown
  inCoastalWaters : Evidence := .unknown
  harm : Harm := .other
  cause : Cause := .other
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Aid.scope (a : Aid) (source : String) : Guard := .all [
  .check "Der Helfer ist bezeichnet" (!a.helper.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Aid.fixedExcluded (a : Aid) : Guard := .all [
  a.scope fixedSource,
  .fact "Die Sache ist auf Dauer und absichtlich an der Küste oder am Ufer befestigt" a.fixedPermanent [fixedSource]]

def Aid.platformExcluded (a : Aid) : Guard := .all [
  a.scope platformSource,
  .check "Es handelt sich um eine Plattform oder bewegliche Bohreinrichtung" (a.thing == .platform),
  .fact "Die Einrichtung ist zur Gewinnung mineralischer Ressourcen des Meeresbodens vor Ort im Einsatz" a.platformOnSite [platformSource]]

def Aid.helpOk (a : Aid) (source : String) : Guard := .all [
  a.scope source,
  .fact "Der Gegenstand befindet sich in Gefahr" a.inDanger [source],
  .fact "Der Helfer leistet Hilfe" a.helped [source],
  .deny a.fixedExcluded, .deny a.platformExcluded]

def Aid.nr1 (a : Aid) : Guard := .all [
  a.helpOk nr1Source, .check "Die Gefahr besteht in Seegewässern" (a.water == .sea)]

def Aid.nr2 (a : Aid) : Guard := .all [
  a.helpOk nr2Source, .check "Die Gefahr besteht in Binnengewässern" (a.water == .inland),
  .check "Der gefährdete Gegenstand ist ein Seeschiff" (a.thing == .seaShip)]

def Aid.nr3 (a : Aid) : Guard := .all [
  a.helpOk nr3Source, .check "Die Gefahr besteht in Binnengewässern" (a.water == .inland),
  .check "Der gefährdete Gegenstand ist ein Binnenschiff oder ein sonstiger Vermögensgegenstand" (a.thing != .seaShip),
  .fact "Die Hilfe wird von einem Seeschiff aus geleistet" a.fromSeaShip [nr3Source]]

def Aid.berger (a : Aid) : Guard := .any [a.nr1, a.nr2, a.nr3]

def Aid.floating (a : Aid) : Guard := .all [
  a.scope floatSource, a.berger,
  .check "Der Gegenstand ist ein schwimmendes Gerät oder schwimmfähiges Bauwerk" (a.thing == .floatingDevice)]

def Aid.freight (a : Aid) : Guard := .all [
  a.scope freightSource, a.berger,
  .check "Der Gegenstand ist ein gefährdeter Anspruch auf Fracht" (a.thing == .freightClaim)]

def Aid.care (a : Aid) : Guard := .all [a.scope careSource, a.berger]

def Aid.callOthers (a : Aid) : Guard := .all [
  a.scope callSource, a.berger,
  .fact "Die Umstände erfordern bei vernünftiger Betrachtung die Unterstützung anderer Berger" a.othersNeeded [callSource]]

def Aid.acceptOthers (a : Aid) : Guard := .all [
  a.scope acceptSource, a.berger,
  .fact "Schiffer, Kapitän oder Eigentümer ersuchen vernünftigerweise um das Eingreifen anderer Berger" a.requestReasonable
    [acceptSource]]

def Aid.isParty (a : Aid) : Bool := a.person != .other

def Aid.cooperate (a : Aid) : Guard := .all [
  a.scope coopSource, a.berger,
  .check "Die Person ist Eigentümer, Schiffer oder Kapitän des Schiffes oder Eigentümer des sonstigen Gegenstands" a.isParty]

def Aid.takeBack (a : Aid) : Guard := .all [
  a.scope takeBackSource, a.berger,
  .check "Die Person ist Eigentümer, Schiffer oder Kapitän des Schiffes oder Eigentümer des sonstigen Gegenstands" a.isParty,
  .fact "Das Schiff oder der Gegenstand wurde in Sicherheit gebracht" a.broughtToSafety [takeBackSource],
  .fact "Der Berger ersucht vernünftigerweise um Rücknahme" a.takeBackRequest [takeBackSource]]

def Aid.envSalvor (a : Aid) : Guard := .all [a.scope envSalvorSource, a.berger]

def Aid.envOwner (a : Aid) : Guard := .all [
  a.scope envOwnerSource, a.berger,
  .check "Die Person ist Eigentümer, Schiffer oder Kapitän des Schiffes oder Eigentümer des sonstigen Gegenstands" a.isParty]

def Aid.envVoid (a : Aid) : Guard := .all [
  a.scope envVoidSource, a.berger,
  .fact "Die Parteien haben eine abweichende Vereinbarung über die Umweltschutzpflicht getroffen" a.agreementDeviates
    [envVoidSource]]

def Aid.envDamage (a : Aid) : Guard := .all [
  a.scope envDefSource,
  .fact "Die physische Schädigung ist erheblich" a.significant [envDefSource],
  .fact "Die Schädigung betrifft Küsten- oder Binnengewässer oder angrenzende Gebiete" a.inCoastalWaters [envDefSource],
  .check "Betroffen sind die menschliche Gesundheit, die Tier- und Pflanzenwelt des Meeres oder Meeresressourcen" (a.harm != .other),
  .check "Ursache sind Verschmutzung, Verseuchung, Feuer, Explosion oder ähnliche schwerwiegende Ereignisse" (a.cause != .other)]

def Aid.findings (a : Aid) : List (Branch String) :=
  let b := branch a.helper a.atTime.tick?
  [b "sea-waters" [nr1Source] "Der Helfer ist Berger: Gefahr in Seegewässern" a.nr1,
   b "inland-sea-ship" [nr2Source] "Der Helfer ist Berger: Seeschiff in Binnengewässern in Gefahr" a.nr2,
   b "inland-from-sea-ship" [nr3Source] "Der Helfer ist Berger: Hilfe von einem Seeschiff aus in Binnengewässern" a.nr3,
   b "floating-device" [floatSource] "Das schwimmende Gerät gilt als Schiff im Sinne des Absatzes 1" a.floating,
   b "freight-claim" [freightSource] "Der gefährdete Anspruch auf Fracht gilt als Vermögensgegenstand" a.freight,
   b "fixed-excluded" [fixedSource] "Die dauerhaft am Ufer befestigte Sache gilt nicht als Schiff oder Vermögensgegenstand" a.fixedExcluded,
   b "platform-excluded" [platformSource] "Die Plattform oder Bohreinrichtung im Einsatz gilt nicht als Schiff oder Vermögensgegenstand"
     a.platformExcluded,
   b "care" [careSource] "Der Berger muss die Leistung mit der gebotenen Sorgfalt durchführen" a.care,
   b "call-others" [callSource] "Der Berger muss andere Berger um Unterstützung bitten" a.callOthers,
   b "accept-others" [acceptSource] "Der Berger muss das Eingreifen anderer Berger hinnehmen" a.acceptOthers,
   b "cooperate" [coopSource] "Die Person muss mit dem Berger in jeder Hinsicht zusammenarbeiten" a.cooperate,
   b "take-back" [takeBackSource] "Die Person muss das in Sicherheit gebrachte Schiff oder den Gegenstand zurücknehmen" a.takeBack,
   b "env-salvor" [envSalvorSource] "Der Berger muss Umweltschäden mit der gebotenen Sorgfalt verhüten oder begrenzen" a.envSalvor,
   b "env-owner" [envOwnerSource] "Dieselbe Pflicht trifft den Eigentümer und den Schiffer oder Kapitän gegenüber dem Berger" a.envOwner,
   b "env-void" [envVoidSource] "Die abweichende Vereinbarung über die Umweltschutzpflicht ist nichtig" a.envVoid,
   b "env-damage" [envDefSource] "Es liegt ein Umweltschaden im Sinne des Absatzes 2 vor" a.envDamage]

/-! ### §§ 576 bis 580 und 583: Bergelohn, Sondervergütung, Ausschluss, Fehlverhalten, Menschenrettung -/

structure Reward where
  salvor : String
  atTime : Moment
  /-- Die Maßnahmen betrafen ein Schiff (Voraussetzung der Sondervergütung). -/
  forShip : Bool := true
  success : Evidence := .unknown
  sameOwner : Evidence := .unknown
  /-- Bergelohn in Euro einschließlich Aufwendungen. -/
  reward : Nat := 0
  expensesExtra : Nat := 0
  charges : Nat := 0
  claimTotal : Nat := 0
  salvagedValue : Nat := 0
  /-- Eigentümer: Name, Wert des Schiffes oder Gegenstands, geforderter Anteil an Bergelohn und Bergungskosten. -/
  owners : List (String × Nat × Nat) := []
  agreedAmount : Evidence := .unknown
  incentive : Evidence := .unknown
  criteria : List Nat := []
  shipThreat : Evidence := .unknown
  outlayReasonable : Evidence := .unknown
  equipmentReasonable : Evidence := .unknown
  outlay : Nat := 0
  equipment : Nat := 0
  /-- Zuschlag auf die Sondervergütung in Prozent. -/
  uplift : Nat := 0
  envPrevented : Evidence := .unknown
  equitable : Evidence := .unknown
  priorContract : Evidence := .unknown
  withinContract : Evidence := .unknown
  prohibited : Evidence := .unknown
  prohibitionReasonable : Evidence := .unknown
  prohibitor : Role := .other
  assetOwnerOnBoard : Evidence := .unknown
  fault : Evidence := .unknown
  fraud : Evidence := .unknown
  negligentEnv : Evidence := .unknown
  /-- Herabsetzung des Bergelohns in Prozent (§ 580 Absatz 1). -/
  reductionPct : Nat := 0
  lifeSaved : Evidence := .unknown
  rescuedCharged : Nat := 0
  lifeSavingActs : Evidence := .unknown
  lifeShare : Nat := 0
  directClaim : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Reward.scope (a : Reward) (source : String) : Guard := .all [
  .check "Der Berger ist bezeichnet" (!a.salvor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Reward.priorContractExcl (a : Reward) : Guard := .all [
  a.scope priorContractSource,
  .fact "Vor Eintritt der Gefahr bestand ein Vertrag über die Hilfeleistung" a.priorContract [priorContractSource],
  .fact "Die Maßnahmen gehen nicht über die ordnungsgemäße Erfüllung dieses Vertrags hinaus" a.withinContract [priorContractSource]]

def Reward.prohibitionExcl (a : Reward) : Guard := .all [
  a.scope prohibitionSource,
  .fact "Der Berger handelt entgegen einem ausdrücklichen Verbot" a.prohibited [prohibitionSource],
  .fact "Das Verbot ist vernünftig" a.prohibitionReasonable [prohibitionSource],
  .check "Das Verbot geht vom Eigentümer, Schiffer oder Kapitän oder vom Eigentümer eines sonstigen Gegenstands aus"
    (a.prohibitor != .other),
  .any [.check "Das Verbot geht nicht vom Eigentümer eines sonstigen Gegenstands aus" (a.prohibitor != .assetOwner),
    .deny (.fact "Der Eigentümer des sonstigen Gegenstands befindet oder befand sich an Bord" a.assetOwnerOnBoard
      [prohibitionSource])]]

def Reward.entitled (a : Reward) : Guard := .all [
  a.scope successSource,
  .fact "Die Bergungsmaßnahmen sind erfolgreich" a.success [successSource],
  .deny a.priorContractExcl, .deny a.prohibitionExcl]

/-- Bergelohn, der dem Berger nach § 576 und den §§ 579 zusteht (vor Herabsetzung). -/
def Reward.owed (a : Reward) : Nat := if a.entitled.established then a.reward else 0

def Reward.ground (a : Reward) : Guard := .any [
  .fact "Die Maßnahmen wurden durch Verschulden des Bergers notwendig oder schwieriger" a.fault [faultSource],
  .fact "Der Berger hat sich des Betrugs oder eines anderen unredlichen Verhaltens schuldig gemacht" a.fraud [faultSource]]

/-- Bergelohn nach einer Herabsetzung aus den Gründen des § 580 Absatz 1. -/
def Reward.due (a : Reward) : Nat :=
  if a.ground.established then a.owed * (100 - min a.reductionPct 100) / 100 else a.owed

def Reward.reduction (a : Reward) : Nat := a.owed - a.due

def Reward.criteriaComplete (a : Reward) : Bool := covers a.criteria allCriteria

def Reward.sharesCorrect (a : Reward) : Bool :=
  let total := a.owners.foldl (fun s o => s + o.2.1) 0
  total > 0 && a.owners.all fun o => o.2.2 == a.claimTotal * o.2.1 / total

def Reward.base (a : Reward) : Nat := a.outlay + a.equipment

def Reward.specialTotal (a : Reward) : Nat := a.base * (100 + a.uplift) / 100

def Reward.specialNet (a : Reward) : Nat := a.specialTotal - a.due

def Reward.successful (a : Reward) : Guard := .all [
  a.scope successSource, a.entitled]

def Reward.sameOwnerReward (a : Reward) : Guard := .all [
  a.scope sameOwnerSource, a.entitled,
  .fact "Geborgenes Schiff und Bergungsschiff gehören demselben Eigentümer" a.sameOwner [sameOwnerSource]]

def Reward.expensesIncluded (a : Reward) : Guard := .all [
  a.scope expensesSource, a.entitled,
  .check "Die Aufwendungen werden zusätzlich zum Bergelohn gesondert verlangt" (a.expensesExtra > 0)]

def Reward.costsExtra (a : Reward) : Guard := .all [
  a.scope chargesSource, a.entitled,
  .check "Behördenkosten, Abgaben oder Aufbewahrungskosten fallen an" (a.charges > 0),
  .check "Die Gesamtforderung ist Bergelohn zuzüglich Bergungskosten" (a.claimTotal == a.reward + a.charges)]

def Reward.proportional (a : Reward) : Guard := .all [
  a.scope proportionSource, a.entitled,
  .check "Es haften mehrere Eigentümer" (a.owners.length > 1),
  .check "Jeder Eigentümer haftet anteilig im Verhältnis der Werte" a.sharesCorrect]

def Reward.incentiveSet (a : Reward) : Guard := .all [
  a.scope incentiveSource, a.entitled,
  .deny (.fact "Die Parteien haben die Höhe des Bergelohns vereinbart" a.agreedAmount [incentiveSource]),
  .fact "Die Festsetzung schafft einen Anreiz für Bergungsmaßnahmen" a.incentive [incentiveSource]]

def Reward.tenCriteria (a : Reward) : Guard := .all [
  a.scope criteriaSource, a.entitled,
  .deny (.fact "Die Parteien haben die Höhe des Bergelohns vereinbart" a.agreedAmount [criteriaSource]),
  .check "Alle zehn Kriterien des Absatzes 1 Satz 2 sind berücksichtigt" a.criteriaComplete]

def Reward.capRespected (a : Reward) : Guard := .all [
  a.scope capSource, a.entitled,
  .check "Der Bergelohn übersteigt den Wert der geborgenen Gegenstände nicht" (a.reward ≤ a.salvagedValue)]

def Reward.capApplies (a : Reward) : Guard := .all [
  a.scope capSource, a.entitled,
  .check "Der verlangte Bergelohn übersteigt den Wert der geborgenen Gegenstände" (a.reward > a.salvagedValue)]

def Reward.threat (a : Reward) (source : String) : Guard := .all [
  a.scope source,
  .fact "Das Schiff stellte als solches oder durch seine Ladung eine Gefahr für die Umwelt dar" a.shipThreat [source],
  .check "Die Bergungsmaßnahmen betrafen ein Schiff" a.forShip,
  .deny a.priorContractExcl, .deny a.prohibitionExcl]

def Reward.special (a : Reward) : Guard := .all [
  a.threat specialSource,
  .check "Die Sondervergütung übersteigt den dem Berger zustehenden Bergelohn" (a.specialTotal > a.due)]

def Reward.specialSame (a : Reward) : Guard := .all [
  a.threat specialSameSource,
  .fact "Geborgenes Schiff und Bergungsschiff gehören demselben Eigentümer" a.sameOwner [specialSameSource]]

def Reward.unkosten (a : Reward) : Guard := .all [
  a.threat unkostenSource,
  .fact "Die Auslagen wurden vernünftigerweise aufgewendet" a.outlayReasonable [unkostenSource]]

def Reward.equipmentAmount (a : Reward) : Guard := .all [
  a.threat equipmentSource,
  .fact "Ausrüstung und Personal wurden tatsächlich und vernünftigerweise eingesetzt" a.equipmentReasonable [equipmentSource]]

def Reward.equipCriteria (a : Reward) : Guard := .all [
  a.threat equipCriteriaSource,
  .check "Die Kriterien 8 bis 10 des § 577 Absatz 1 Satz 2 sind berücksichtigt" (covers a.criteria [8, 9, 10])]

def Reward.upliftSmall (a : Reward) : Guard := .all [
  a.threat uplift30Source,
  .fact "Der Berger hat durch seine Maßnahmen einen Umweltschaden verhütet oder begrenzt" a.envPrevented [uplift30Source],
  .check "Der Zuschlag beträgt mehr als 0 und höchstens 30 Prozent" (a.uplift > 0 && a.uplift ≤ 30)]

def Reward.upliftLarge (a : Reward) : Guard := .all [
  a.threat uplift100Source,
  .fact "Der Berger hat durch seine Maßnahmen einen Umweltschaden verhütet oder begrenzt" a.envPrevented [uplift100Source],
  .fact "Die Erhöhung erscheint billig und gerecht" a.equitable [uplift100Source],
  .check "Alle Kriterien des § 577 Absatz 1 Satz 2 sind berücksichtigt" a.criteriaComplete,
  .check "Der Zuschlag beträgt mehr als 30 und höchstens 100 Prozent" (a.uplift > 30 && a.uplift ≤ 100)]

def Reward.priorContractBar (a : Reward) : Guard := a.priorContractExcl

def Reward.prohibitionBar (a : Reward) : Guard := a.prohibitionExcl

def Reward.rewardReduced (a : Reward) : Guard := .all [
  a.scope faultSource, a.entitled, a.ground]

def Reward.specialDenied (a : Reward) : Guard := .all [
  a.threat specialFaultSource,
  .any [a.ground,
    .fact "Der Berger hat nachlässig gehandelt und dadurch versäumt, Umweltschäden zu verhüten oder zu begrenzen"
      a.negligentEnv [specialFaultSource]]]

def Reward.payable (a : Reward) : Nat := a.due + (if a.special.established then a.specialNet else 0)

def Reward.rescued (a : Reward) : Guard := .all [
  a.scope rescuedSource,
  .fact "Menschen sind aus Lebensgefahr gerettet worden" a.lifeSaved [rescuedSource],
  .check "Von den Geretteten wird Bergelohn oder Sondervergütung verlangt" (a.rescuedCharged > 0)]

def Reward.lifeShareClaim (a : Reward) : Guard := .all [
  a.scope lifeShareSource,
  .fact "Der Anspruchsteller hat bei den Bergungsmaßnahmen Handlungen zur Rettung von Menschenleben unternommen" a.lifeSavingActs
    [lifeShareSource],
  .check "Dem Berger steht nach diesem Unterabschnitt eine Vergütung zu" (a.payable > 0),
  .check "Der verlangte Anteil ist positiv und übersteigt die Vergütung nicht" (a.lifeShare > 0 && a.lifeShare ≤ a.payable)]

def Reward.lifeDirect (a : Reward) : Guard := .all [
  a.scope lifeDirectSource, a.entitled, a.ground,
  .fact "Der Anspruchsteller hat bei den Bergungsmaßnahmen Handlungen zur Rettung von Menschenleben unternommen" a.lifeSavingActs
    [lifeDirectSource],
  .check "Die Vergütung des Bergers ist gemindert" (a.reduction > 0),
  .check "Der unmittelbar geltend gemachte Betrag entspricht der Minderung" (a.directClaim == a.reduction)]

def Reward.findings (a : Reward) : List (Branch String) :=
  let b := branch a.salvor a.atTime.tick?
  [b "reward" [successSource] s!"Der Berger hat Anspruch auf Bergelohn von {a.owed} Euro" a.successful,
   b "same-owner" [sameOwnerSource] "Der Anspruch besteht auch bei demselben Eigentümer beider Schiffe" a.sameOwnerReward,
   b "expenses-included" [expensesSource]
     "Der Bergelohn umfasst die Aufwendungen; eine gesonderte Erstattung ist ausgeschlossen" a.expensesIncluded,
   b "costs-extra" [chargesSource] s!"Die Bergungskosten von {a.charges} Euro treten zum Bergelohn hinzu" a.costsExtra,
   b "proportional" [proportionSource] "Die Eigentümer zahlen im Verhältnis der Werte anteilig" a.proportional,
   b "incentive" [incentiveSource] "Der Bergelohn ist so festzusetzen, dass er einen Anreiz schafft" a.incentiveSet,
   b "criteria" [criteriaSource] "Bei der Festsetzung sind alle zehn Kriterien berücksichtigt" a.tenCriteria,
   b "cap-respected" [capSource] "Der Bergelohn übersteigt den Wert der geborgenen Gegenstände nicht" a.capRespected,
   b "cap-applies" [capSource] s!"Der Bergelohn ist auf den Wert von {a.salvagedValue} Euro zu begrenzen" a.capApplies,
   b "special" [specialSource] s!"Der Berger kann Sondervergütung von {a.specialNet} Euro vom Schiffseigentümer verlangen" a.special,
   b "special-same-owner" [specialSameSource] "Die Sondervergütung besteht auch bei demselben Eigentümer beider Schiffe" a.specialSame,
   b "special-equals-outlay" [unkostenSource]
     s!"Die Sondervergütung entspricht den Unkosten von {a.base} Euro" a.unkosten,
   b "equipment" [equipmentSource] "Zu den Unkosten zählt ein angemessener Betrag für Ausrüstung und Personal" a.equipmentAmount,
   b "equipment-criteria" [equipCriteriaSource]
     "Bei Ausrüstung und Personal sind die Kriterien 8 bis 10 des § 577 zu berücksichtigen" a.equipCriteria,
   b "uplift-30" [uplift30Source] s!"Die Sondervergütung darf um {a.uplift} Prozent erhöht werden" a.upliftSmall,
   b "uplift-100" [uplift100Source] s!"Die Sondervergütung darf um {a.uplift} Prozent erhöht werden" a.upliftLarge,
   b "prior-contract" [priorContractSource] "Für Maßnahmen im Rahmen eines vorher eingegangenen Vertrags besteht keine Vergütung"
     a.priorContractBar,
   b "prohibition" [prohibitionSource] "Entgegen dem ausdrücklichen und vernünftigen Verbot besteht keine Vergütung"
     a.prohibitionBar,
   b "reward-reduced" [faultSource]
     s!"Der Bergelohn kann herabgesetzt oder versagt werden; bei der gewählten Herabsetzung bleiben {a.due} Euro" a.rewardReduced,
   b "special-denied" [specialFaultSource] "Die Sondervergütung kann ganz oder teilweise versagt werden" a.specialDenied,
   b "rescued" [rescuedSource] "Die Forderung gegen die geretteten Menschen ist unbegründet" a.rescued,
   b "life-share" [lifeShareSource] s!"Der Lebensretter kann einen angemessenen Anteil an der Vergütung von {a.payable} Euro verlangen"
     a.lifeShareClaim,
   b "life-direct" [lifeDirectSource]
     s!"Der Anteil kann in Höhe von {a.reduction} Euro unmittelbar gegen die Eigentümer geltend gemacht werden" a.lifeDirect]

/-! ### § 581: Verteilung bei Bergung durch ein anderes Schiff -/

structure Split where
  party : String
  atTime : Moment
  byOtherVessel : Evidence := .unknown
  fromSalvageOrTug : Evidence := .unknown
  total : Nat := 0
  damages : Nat := 0
  expenses : Nat := 0
  ownerShare : Nat := 0
  masterShare : Nat := 0
  crewShare : Nat := 0
  plan : Evidence := .unknown
  planAnnounced : Evidence := .unknown
  agreedMaster : Option Nat := none
  agreedCrew : Option Nat := none
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Split.rest (a : Split) : Nat := a.total - (a.damages + a.expenses)
def Split.owner (a : Split) : Nat := min a.total (a.damages + a.expenses) + a.rest * 2 / 3
def Split.master (a : Split) : Nat := a.rest / 6
def Split.crew (a : Split) : Nat := a.rest / 6

def Split.scope (a : Split) (source : String) : Guard := .all [
  .check "Die Beteiligten sind bezeichnet" (!a.party.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Split.applies (a : Split) (source : String) : Guard := .all [
  a.scope source,
  .deny (.fact "Die Bergung wird von einem Bergungs- oder Schleppschiff aus durchgeführt" a.fromSalvageOrTug [source])]

def Split.distribution (a : Split) : Guard := .all [
  a.applies splitSource,
  .fact "Ein Schiff oder seine Ladung wird von einem anderen Schiff geborgen" a.byOtherVessel [splitSource],
  .check "Der Eigner erhält Schäden und Unkosten sowie zwei Drittel des Rests" (a.ownerShare == a.owner),
  .check "Der Schiffer oder Kapitän erhält ein Sechstel des Rests" (a.masterShare == a.master),
  .check "Die übrige Besatzung erhält ein Sechstel des Rests" (a.crewShare == a.crew)]

def Split.crewPlan (a : Split) : Guard := .all [
  a.applies planSource,
  .fact "Der Kapitän verteilt den Besatzungsanteil mittels eines Verteilungsplans mit Bruchteilen" a.plan [planSource],
  .fact "Der Plan wird vor Beendigung der Reise bekannt gegeben" a.planAnnounced [planSource]]

def Split.detriment (a : Split) : Bool :=
  (a.agreedMaster.any fun x => x < a.master) || (a.agreedCrew.any fun x => x < a.crew)

def Split.voidAgreement (a : Split) : Guard := .all [
  a.applies voidSplitSource,
  .check "Die Vereinbarung weicht zu Lasten des Schiffers oder der Besatzung ab" a.detriment]

def Split.exempt (a : Split) : Guard := .all [
  a.scope tugSource,
  .fact "Die Bergung wird von einem Bergungs- oder Schleppschiff aus durchgeführt" a.fromSalvageOrTug [tugSource]]

def Split.findings (a : Split) : List (Branch String) :=
  let b := branch a.party a.atTime.tick?
  [b "distribution" [splitSource]
     s!"Eigner {a.owner} Euro, Schiffer {a.master} Euro, übrige Besatzung {a.crew} Euro" a.distribution,
   b "plan" [planSource] "Der Besatzungsanteil wird durch den Kapitän nach Verteilungsplan verteilt" a.crewPlan,
   b "void" [voidSplitSource] "Die abweichende Vereinbarung zu Lasten von Schiffer oder Besatzung ist nichtig" a.voidAgreement,
   b "exempt" [tugSource] "Die Absätze 1 bis 3 sind nicht anzuwenden" a.exempt]

/-! ### § 582: Mehrere Berger -/

structure Shares where
  party : String
  atTime : Moment
  reward : Nat := 0
  /-- Berger und der von ihm verlangte Anteil in Euro. -/
  shares : List (String × Nat) := []
  criteria : List Nat := []
  tolerated : Evidence := .unknown
  requestFromOwner : Evidence := .unknown
  requestUnreasonable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Shares.scope (a : Shares) (source : String) : Guard := .all [
  .check "Die Berger sind bezeichnet" (!a.party.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Shares.sum (a : Shares) : Nat := a.shares.foldl (fun s x => s + x.2) 0

def Shares.shared (a : Shares) : Guard := .all [
  a.scope shareSource,
  .check "Mehrere Berger wirken an der Bergung mit" (a.shares.length > 1),
  .check "Die verlangten Anteile übersteigen den Bergelohn nicht" (a.sum ≤ a.reward)]

def Shares.byCriteria (a : Shares) : Guard := .all [
  a.scope shareCriteriaSource,
  .check "Mehrere Berger wirken an der Bergung mit" (a.shares.length > 1),
  .check "Das Verhältnis der Anteile folgt allen zehn Kriterien des § 577 Absatz 1" (covers a.criteria allCriteria)]

def Shares.full (a : Shares) : Guard := .all [
  a.scope fullSource,
  .check "Mehrere Berger wirken an der Bergung mit" (a.shares.length > 1),
  .fact "Der Berger hat das Eingreifen anderer Berger hingenommen" a.tolerated [fullSource],
  .fact "Das Ersuchen ging vom Eigentümer des gefährdeten Schiffes oder Gegenstands aus" a.requestFromOwner [fullSource],
  .fact "Das Ersuchen erweist sich als nicht vernünftig" a.requestUnreasonable [fullSource]]

def Shares.findings (a : Shares) : List (Branch String) :=
  let b := branch a.party a.atTime.tick?
  [b "shared" [shareSource] "Jeder Berger kann nur einen Anteil am Bergelohn verlangen" a.shared,
   b "criteria" [shareCriteriaSource] "Das Verhältnis der Anteile bestimmt sich nach § 577 Absatz 1 entsprechend" a.byCriteria,
   b "full" [fullSource] s!"Der Berger kann den Bergelohn in voller Höhe von {a.reward} Euro verlangen" a.full]

/-! ### § 584: Bergungsvertrag -/

inductive Principal where
  | cargoOwner | shipOwner | other
  deriving BEq, DecidableEq, Repr

structure Contract where
  party : String
  atTime : Moment
  actor : Role := .other
  onBehalfOf : Principal := .other
  goodsOnBoard : Evidence := .unknown
  undueInfluence : Evidence := .unknown
  underDanger : Evidence := .unknown
  unfair : Evidence := .unknown
  excessiveHigh : Evidence := .unknown
  excessiveLow : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Contract.scope (a : Contract) (source : String) : Guard := .all [
  .check "Die Partei ist bezeichnet" (!a.party.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Contract.cargoAuthority (a : Contract) : Guard := .all [
  a.scope authorityCargoSource,
  .check "Handelnder ist der Eigentümer oder der Schiffer oder Kapitän des gefährdeten Schiffes" (a.actor == .owner || a.actor == .master),
  .check "Der Vertrag wird im Namen der Eigentümer der Vermögensgegenstände an Bord geschlossen" (a.onBehalfOf == .cargoOwner),
  .fact "Die Vermögensgegenstände befinden sich an Bord des Schiffes" a.goodsOnBoard [authorityCargoSource]]

def Contract.shipAuthority (a : Contract) : Guard := .all [
  a.scope authorityShipSource,
  .check "Handelnder ist der Schiffer oder Kapitän des gefährdeten Schiffes" (a.actor == .master),
  .check "Der Vertrag wird im Namen des Schiffseigentümers geschlossen" (a.onBehalfOf == .shipOwner)]

def Contract.influence (a : Contract) : Guard := .all [
  a.scope influenceSource,
  .any [.fact "Der Vertrag ist infolge unzulässiger Beeinflussung eingegangen worden" a.undueInfluence [influenceSource],
    .fact "Der Vertrag ist unter dem Einfluss der Gefahr eingegangen worden" a.underDanger [influenceSource]],
  .fact "Die Bestimmungen des Vertrags sind unbillig" a.unfair [influenceSource]]

def Contract.imbalance (a : Contract) : Guard := .all [
  a.scope imbalanceSource,
  .any [.fact "Die vereinbarte Vergütung ist im Verhältnis zu den Leistungen übermäßig hoch" a.excessiveHigh [imbalanceSource],
    .fact "Die vereinbarte Vergütung ist im Verhältnis zu den Leistungen übermäßig gering" a.excessiveLow [imbalanceSource]]]

def Contract.findings (a : Contract) : List (Branch String) :=
  let b := branch a.party a.atTime.tick?
  [b "cargo-authority" [authorityCargoSource] "Der Handelnde darf im Namen der Eigentümer der Güter an Bord Bergungsverträge schließen"
     a.cargoAuthority,
   b "ship-authority" [authorityShipSource] "Der Schiffer oder Kapitän darf auch im Namen des Schiffseigentümers Bergungsverträge schließen"
     a.shipAuthority,
   b "influence" [influenceSource] "Der Bergungsvertrag kann auf Antrag durch Urteil für nichtig erklärt oder abgeändert werden"
     a.influence,
   b "imbalance" [imbalanceSource] "Die Vergütungsabrede kann auf Antrag durch Urteil für nichtig erklärt oder abgeändert werden"
     a.imbalance]

/-! ### §§ 585 und 586: Pfandrecht, Zurückbehaltungsrecht, Rang, Erlöschen, Befriedigung -/

inductive Pledge where
  | otherPledge | salvagePledge | averagePledge
  deriving BEq, DecidableEq, Repr

inductive Defendant where
  | master | owner | other
  deriving BEq, DecidableEq, Repr

structure Lien where
  creditor : String
  atTime : Moment
  claim : ClaimKind := .reward
  /-- Das geborgene Stück ist das Schiff selbst. -/
  onShip : Bool := false
  soleHolder : Evidence := .unknown
  offered : Evidence := .unknown
  securityAmount : Nat := 0
  claimAmount : Nat := 0
  interest : Nat := 0
  costs : Nat := 0
  stateShip : Evidence := .unknown
  nonCommercial : Evidence := .unknown
  immunity : Evidence := .unknown
  cargo : Evidence := .unknown
  humanitarian : Evidence := .unknown
  stateAgreed : Evidence := .unknown
  competing : Pledge := .otherPledge
  /-- Ende der Bergungsmaßnahmen als Zeitpunkt der Entstehung (§ 586 Absatz 2 in Verbindung mit § 603 Absatz 3). -/
  arisen : Option PlainDate := none
  competingArisen : Option PlainDate := none
  seizure : Option PlainDate := none
  viaEnforcement : Bool := true
  delivered : Evidence := .unknown
  defendant : Defendant := .master
  judgment : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Lien.scope (a : Lien) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Lien.salvageClaim (a : Lien) : Bool := a.claim == .reward || a.claim == .special || a.claim == .costs
def Lien.thingClaim (a : Lien) : Bool := a.claim == .reward || a.claim == .costs

def Lien.shipRights (a : Lien) : Guard := .all [
  a.scope shipLienSource,
  .check "Die Forderung ist Bergelohn, Sondervergütung oder Bergungskosten" a.salvageClaim,
  .check "Es geht um das geborgene Schiff" a.onShip]

def Lien.thingPledge (a : Lien) (source : String) : Guard := .all [
  a.scope source,
  .check "Die Forderung ist Bergelohn oder Bergungskosten" a.thingClaim,
  .check "Es geht um eine sonstige geborgene Sache" (!a.onShip)]

def Lien.pledge (a : Lien) : Guard := a.thingPledge pledgeSource

def Lien.retention (a : Lien) : Guard := .all [
  a.thingPledge retentionSource,
  .fact "Der Gläubiger ist Alleinbesitzer der Sache" a.soleHolder [retentionSource]]

def Lien.securityBar (a : Lien) : Guard := .all [
  a.scope securityOfferedSource,
  .check "Die Forderung ist Bergelohn, Sondervergütung oder Bergungskosten" a.salvageClaim,
  .fact "Sicherheit wurde in gehöriger Weise angeboten oder geleistet" a.offered [securityOfferedSource],
  .check "Die Sicherheit deckt Forderung, Zinsen und Kosten" (a.securityAmount ≥ a.claimAmount + a.interest + a.costs)]

def Lien.stateBar (a : Lien) : Guard := .all [
  a.scope stateImmuneSource,
  .check "Die Forderung ist Bergelohn, Sondervergütung oder Bergungskosten" a.salvageClaim,
  .fact "Das Schiff oder die Sache gehört einem Staat oder wird von ihm betrieben" a.stateShip [stateImmuneSource],
  .fact "Das Schiff oder die Sache dient nichtgewerblichen Zwecken" a.nonCommercial [stateImmuneSource],
  .fact "Das Schiff oder die Sache genoss bei den Bergungsmaßnahmen Staatenimmunität" a.immunity [stateImmuneSource]]

def Lien.humanitarianBar (a : Lien) : Guard := .all [
  a.scope humanitarianSource,
  .check "Die Forderung ist Bergelohn oder Bergungskosten" a.thingClaim,
  .fact "Es handelt sich um geborgene Ladung" a.cargo [humanitarianSource],
  .fact "Die Ladung wurde von einem Staat für humanitäre Zwecke gespendet" a.humanitarian [humanitarianSource],
  .fact "Der Staat hat sich bereit erklärt, die Bergungsleistungen zu bezahlen" a.stateAgreed [humanitarianSource]]

def Lien.priorityAll (a : Lien) : Guard := .all [
  a.thingPledge priorityAllSource,
  .check "Das andere Pfandrecht ist ein sonstiges Pfandrecht an der Sache" (a.competing == .otherPledge)]

def Lien.cmp (a : Lien) : Option Ordering :=
  match a.arisen, a.competingArisen with
  | some x, some y => some (compare x y)
  | _, _ => none

def Lien.later (a : Lien) : Guard := .all [
  a.thingPledge laterFirstSource,
  .check "Das andere Pfandrecht besteht nach § 585 Absatz 2" (a.competing == .salvagePledge),
  .check "Die Forderung ist später entstanden als die andere" (a.cmp == some .gt)]

def Lien.equal (a : Lien) : Guard := .all [
  a.thingPledge equalSource,
  .check "Das andere Pfandrecht besteht nach § 585 Absatz 2" (a.competing == .salvagePledge),
  .check "Die Forderungen sind gleichzeitig entstanden" (a.cmp == some .eq)]

def Lien.rankText (a : Lien) : String :=
  match a.cmp with
  | some .gt => "geht dem Pfandrecht für den Haverei-Beitrag vor"
  | some .eq => "ist mit dem Pfandrecht für den Haverei-Beitrag gleichberechtigt"
  | some .lt => "geht dem Pfandrecht für den Haverei-Beitrag nach"
  | none => "Rang offen"

def Lien.average (a : Lien) : Guard := .all [
  a.thingPledge averageSource,
  .check "Das andere Pfandrecht sichert einen Beitrag zur Großen Haverei aus demselben Ereignis" (a.competing == .averagePledge),
  .check "Beide Entstehungstage sind angegeben" a.cmp.isSome]

def Lien.lastDay (a : Lien) : Option PlainDate := a.arisen.map fun d => d.addYearsClip 1

def Lien.expired (a : Lien) : Bool :=
  match a.lastDay with
  | some e => compare e a.atTime.day == .lt
  | none => false

def Lien.preserved (a : Lien) : Bool :=
  match a.seizure, a.lastDay with
  | some s, some e => compare s e != .gt
  | _, _ => false

def Lien.lapsed (a : Lien) : Guard := .all [
  a.thingPledge expireSource,
  .check "Seit der Entstehung der Forderung ist mehr als ein Jahr vergangen" a.expired,
  .check "Eine rechtzeitige Beschlagnahme erhält das Pfandrecht nicht" (!a.preserved)]

def Lien.seized (a : Lien) : Guard := .all [
  a.thingPledge seizureSource,
  .check "Die Jahresfrist ist abgelaufen" a.expired,
  .check "Die Beschlagnahme wurde innerhalb der Frist erwirkt" a.preserved]

def Lien.enforced (a : Lien) : Guard := .all [
  a.thingPledge enforceSource,
  .check "Die Befriedigung erfolgt nach den Vorschriften über die Zwangsvollstreckung" a.viaEnforcement]

def Lien.suit (a : Lien) : Guard := .all [
  a.thingPledge suitSource,
  .deny (.fact "Die Sachen sind bereits ausgeliefert" a.delivered [suitSource]),
  .check "Die Klage richtet sich gegen den Schiffer oder Kapitän" (a.defendant == .master)]

def Lien.judgmentBinds (a : Lien) : Guard := .all [
  a.thingPledge judgmentSource,
  .check "Die Klage richtete sich gegen den Schiffer oder Kapitän" (a.defendant == .master),
  .fact "Ein Urteil gegen den Schiffer oder Kapitän liegt vor" a.judgment [judgmentSource]]

def Lien.findings (a : Lien) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "ship-rights" [shipLienSource] "Der Gläubiger hat die Rechte eines Schiffsgläubigers an dem geborgenen Schiff" a.shipRights,
   b "pledge" [pledgeSource] "Der Gläubiger hat ein Pfandrecht an der geborgenen Sache" a.pledge,
   b "retention" [retentionSource] "Der Gläubiger hat auch ein Zurückbehaltungsrecht" a.retention,
   b "security-bar" [securityOfferedSource] "Das Pfandrecht darf wegen ausreichender Sicherheit nicht geltend gemacht werden" a.securityBar,
   b "state-bar" [stateImmuneSource] "Das Pfandrecht darf wegen Staatenimmunität nicht geltend gemacht werden" a.stateBar,
   b "humanitarian-bar" [humanitarianSource] "Das Pfandrecht an humanitärer Staatsladung darf nicht geltend gemacht werden" a.humanitarianBar,
   b "priority-all" [priorityAllSource] "Das Pfandrecht hat Vorrang vor allen anderen Pfandrechten, auch früher entstandenen" a.priorityAll,
   b "later-first" [laterFirstSource] "Das Pfandrecht der später entstandenen Forderung geht vor" a.later,
   b "equal" [equalSource] "Die Pfandrechte gleichzeitig entstandener Forderungen sind gleichberechtigt" a.equal,
   b "average" [averageSource] s!"Das Pfandrecht {a.rankText}" a.average,
   b "lapsed" [expireSource] "Das Pfandrecht ist ein Jahr nach Entstehung der Forderung erloschen" a.lapsed,
   b "seizure" [seizureSource] "Die rechtzeitige Beschlagnahme erhält das Pfandrecht" a.seized,
   b "enforcement" [enforceSource] "Die Befriedigung erfolgt nach den Vorschriften über die Zwangsvollstreckung" a.enforced,
   b "suit" [suitSource] "Die Klage ist gegen den Schiffer oder Kapitän zu richten" a.suit,
   b "judgment" [judgmentSource] "Das Urteil gegen den Schiffer oder Kapitän ist auch gegenüber dem Eigentümer wirksam" a.judgmentBinds]

/-! ### § 587: Sicherheitsleistung -/

structure Security where
  salvor : String
  atTime : Moment
  claim : ClaimKind := .reward
  debtor : String := ""
  demanded : Nat := 0
  claimAmount : Nat := 0
  interest : Nat := 0
  costs : Nat := 0
  stateShip : Evidence := .unknown
  nonCommercial : Evidence := .unknown
  immunity : Evidence := .unknown
  actor : Role := .other
  cargoRelease : Evidence := .unknown
  removed : Evidence := .unknown
  consent : Evidence := .unknown
  satisfied : Evidence := .unknown
  secured : Evidence := .unknown
  delivered : Evidence := .unknown
  masterFault : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Security.scope (a : Security) (source : String) : Guard := .all [
  .check "Der Berger ist bezeichnet" (!a.salvor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Security.rewardClaim (a : Security) : Bool := a.claim == .reward || a.claim == .special

def Security.stateException (a : Security) : Guard := .all [
  a.scope stateExceptionSource,
  .check "Die Forderung ist Bergelohn oder Sondervergütung" a.rewardClaim,
  .fact "Das Schiff gehört einem Staat oder wird von ihm betrieben" a.stateShip [stateExceptionSource],
  .fact "Das Schiff dient nichtgewerblichen Zwecken" a.nonCommercial [stateExceptionSource],
  .fact "Das Schiff genoss bei den Bergungsmaßnahmen Staatenimmunität" a.immunity [stateExceptionSource]]

def Security.demand (a : Security) : Guard := .all [
  a.scope securityDemandSource,
  .check "Die Forderung ist Bergelohn oder Sondervergütung" a.rewardClaim,
  .check "Der Schuldner ist bezeichnet" (!a.debtor.isEmpty),
  .check "Die verlangte Sicherheit ist positiv und übersteigt Forderung, Zinsen und Kosten nicht"
    (a.demanded > 0 && a.demanded ≤ a.claimAmount + a.interest + a.costs),
  .deny a.stateException]

def Security.ensureCargo (a : Security) : Guard := .all [
  a.scope ensureCargoSource,
  .check "Die Forderung ist Bergelohn oder Sondervergütung" a.rewardClaim,
  .check "Handelnder ist der Eigentümer des geborgenen Schiffes" (a.actor == .owner),
  .fact "Die Ladung soll freigegeben werden" a.cargoRelease [ensureCargoSource]]

def Security.unsettled (a : Security) (source : String) : Guard := .all [
  a.scope source,
  .check "Die Forderung ist Bergelohn oder Sondervergütung" a.rewardClaim,
  .deny (.fact "Der Berger hat zugestimmt" a.consent [source]),
  .deny (.fact "Die Forderungen des Bergers sind befriedigt" a.satisfied [source]),
  .deny (.fact "Die Forderungen des Bergers sind sichergestellt" a.secured [source])]

def Security.removalBar (a : Security) : Guard := .all [
  a.unsettled removalSource,
  .fact "Das Schiff oder die Sache soll von dem Hafen oder Ort entfernt werden, den sie zuerst erreicht haben" a.removed [removalSource]]

def Security.masterLiable (a : Security) : Guard := .all [
  a.unsettled masterLiableSource,
  .check "Handelnder ist der Schiffer oder Kapitän" (a.actor == .master),
  .fact "Der Schiffer oder Kapitän liefert geborgene Ladung aus" a.delivered [masterLiableSource],
  .fact "Dem Schiffer oder Kapitän fällt Verschulden zur Last" a.masterFault [masterLiableSource]]

def Security.findings (a : Security) : List (Branch String) :=
  let b := branch a.salvor a.atTime.tick?
  [b "demand" [securityDemandSource] s!"Der Berger kann Sicherheit bis zu {a.claimAmount + a.interest + a.costs} Euro verlangen" a.demand,
   b "state-exception" [stateExceptionSource] "Der Anspruch auf Sicherheit besteht für das Staatsschiff nicht" a.stateException,
   b "ensure-cargo" [ensureCargoSource] "Der Schiffseigentümer muss die Sicherheit der Ladungseigentümer sicherstellen" a.ensureCargo,
   b "removal" [removalSource] "Das Schiff oder die Sache darf ohne Zustimmung des Bergers nicht entfernt werden" a.removalBar,
   b "master-liable" [masterLiableSource] "Der Schiffer oder Kapitän haftet für den dem Berger entstandenen Schaden" a.masterLiable]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

/-! #### Beispiele: §§ 574 und 575 -/

def seaRescue : Aid :=
  { helper := "Schlepper Nordwind", atTime := evaluation, water := .sea, thing := .seaShip, fromSeaShip := .yes,
    inDanger := .yes, helped := .yes, fixedPermanent := .no, platformOnSite := .no, person := .master,
    othersNeeded := .yes, requestReasonable := .yes, broughtToSafety := .yes, takeBackRequest := .yes,
    agreementDeviates := .yes, significant := .yes, inCoastalWaters := .yes, harm := .marineLife, cause := .pollution,
    pinnedVersionApplies := .yes }

def inlandSea : Aid := { seaRescue with water := .inland }
def inlandBarge : Aid := { seaRescue with water := .inland, thing := .inlandShip }

theorem salvor_status_depends_on_waters_and_object_and_the_listed_exclusions :
    seaRescue.nr1.established ∧ seaRescue.berger.established ∧
    ({ seaRescue with thing := .inlandShip } : Aid).nr1.established ∧
    inlandSea.nr2.established ∧ inlandSea.nr1.established false ∧
    ({ inlandSea with thing := .inlandShip } : Aid).nr2.established false ∧
    inlandBarge.nr3.established ∧ inlandBarge.nr2.established false ∧
    ({ inlandBarge with fromSeaShip := .no } : Aid).berger.established false ∧
    ({ seaRescue with thing := .floatingDevice } : Aid).floating.established ∧ seaRescue.floating.established false ∧
    ({ seaRescue with thing := .freightClaim } : Aid).freight.established ∧
    ({ seaRescue with inDanger := .no } : Aid).berger.established false ∧
    ({ seaRescue with fixedPermanent := .yes } : Aid).fixedExcluded.established ∧
    ({ seaRescue with fixedPermanent := .yes } : Aid).berger.established false ∧
    ({ seaRescue with thing := .platform, platformOnSite := .yes } : Aid).platformExcluded.established ∧
    ({ seaRescue with thing := .platform, platformOnSite := .yes } : Aid).nr1.established false ∧
    ({ seaRescue with thing := .platform, platformOnSite := .no } : Aid).nr1.established := by decide +kernel

theorem duties_of_salvor_owner_and_master_and_the_environmental_damage_definition :
    seaRescue.care.established ∧ seaRescue.callOthers.established ∧
    ({ seaRescue with othersNeeded := .no } : Aid).callOthers.established false ∧
    seaRescue.acceptOthers.established ∧ ({ seaRescue with requestReasonable := .no } : Aid).acceptOthers.established false ∧
    seaRescue.cooperate.established ∧ ({ seaRescue with person := .other } : Aid).cooperate.established false ∧
    seaRescue.takeBack.established ∧ ({ seaRescue with broughtToSafety := .no } : Aid).takeBack.established false ∧
    seaRescue.envSalvor.established ∧ seaRescue.envOwner.established ∧
    ({ seaRescue with person := .other } : Aid).envOwner.established false ∧
    seaRescue.envVoid.established ∧ ({ seaRescue with agreementDeviates := .no } : Aid).envVoid.established false ∧
    seaRescue.envDamage.established ∧ ({ seaRescue with significant := .no } : Aid).envDamage.established false ∧
    ({ seaRescue with cause := .other } : Aid).envDamage.established false ∧
    ({ seaRescue with harm := .health, cause := .explosion } : Aid).envDamage.established ∧
    !({ seaRescue with helped := .unknown } : Aid).care.established := by decide +kernel

/-! #### Beispiele: §§ 576 bis 580 und 583 -/

def rewarded : Reward :=
  { salvor := "Nordsee Bergung GmbH", atTime := evaluation, success := .yes, sameOwner := .no, reward := 80000,
    charges := 5000, claimTotal := 85000, salvagedValue := 400000,
    owners := [("Reederei Elbe", 300000, 63750), ("Ladungseigner Weser", 100000, 21250)],
    agreedAmount := .no, incentive := .yes, criteria := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], shipThreat := .no,
    priorContract := .no, withinContract := .no, prohibited := .no, fault := .no, fraud := .no, negligentEnv := .no,
    lifeSaved := .no, lifeSavingActs := .no, pinnedVersionApplies := .yes }

/-- Bergung misslingt, das Schiff gefährdete aber die Umwelt: nur Sondervergütung. -/
def failedButThreat : Reward :=
  { rewarded with
    success := .no, reward := 0, charges := 0, claimTotal := 0, owners := [], shipThreat := .yes, outlayReasonable := .yes,
    equipmentReasonable := .yes, outlay := 40000, equipment := 20000, envPrevented := .no, equitable := .no }

def upliftSmall : Reward :=
  { failedButThreat with
    success := .yes, reward := 30000, sameOwner := .yes, envPrevented := .yes, uplift := 30, lifeSavingActs := .yes,
    lifeShare := 10000 }

theorem reward_follows_success_with_costs_extra_a_value_cap_and_proportional_payment :
    rewarded.successful.established ∧ rewarded.owed = 80000 ∧ rewarded.costsExtra.established ∧
    rewarded.proportional.established ∧ rewarded.sharesCorrect ∧
    ({ rewarded with owners := [("Reederei Elbe", 300000, 70000), ("Ladungseigner Weser", 100000, 15000)] } : Reward).proportional.established false ∧
    ({ rewarded with success := .no } : Reward).successful.established false ∧
    ({ rewarded with success := .no } : Reward).owed = 0 ∧
    ({ rewarded with sameOwner := .yes } : Reward).sameOwnerReward.established ∧ rewarded.sameOwnerReward.established false ∧
    ({ rewarded with expensesExtra := 3000 } : Reward).expensesIncluded.established ∧ rewarded.expensesIncluded.established false ∧
    ({ rewarded with claimTotal := 80000 } : Reward).costsExtra.established false ∧
    rewarded.incentiveSet.established ∧ rewarded.tenCriteria.established ∧
    ({ rewarded with agreedAmount := .yes } : Reward).incentiveSet.established false ∧
    ({ rewarded with criteria := [1, 2, 3, 4, 5, 6, 8, 9, 10] } : Reward).tenCriteria.established false ∧
    rewarded.capRespected.established ∧ rewarded.capApplies.established false ∧
    ({ rewarded with reward := 450000 } : Reward).capApplies.established ∧
    ({ rewarded with reward := 450000 } : Reward).capRespected.established false := by decide +kernel

theorem special_compensation_without_success_is_capped_by_outlay_and_the_two_uplift_stages :
    failedButThreat.successful.established false ∧ failedButThreat.owed = 0 ∧
    failedButThreat.special.established ∧ failedButThreat.specialNet = 60000 ∧
    failedButThreat.unkosten.established ∧ failedButThreat.equipmentAmount.established ∧
    failedButThreat.equipCriteria.established ∧
    ({ failedButThreat with shipThreat := .no } : Reward).special.established false ∧
    ({ failedButThreat with forShip := false } : Reward).special.established false ∧
    ({ failedButThreat with equipmentReasonable := .no } : Reward).equipmentAmount.established false ∧
    ({ failedButThreat with criteria := [1, 2, 3, 4, 5, 6, 7] } : Reward).equipCriteria.established false ∧
    upliftSmall.specialTotal = 78000 ∧ upliftSmall.specialNet = 48000 ∧ upliftSmall.special.established ∧
    upliftSmall.specialSame.established ∧ upliftSmall.upliftSmall.established ∧ upliftSmall.upliftLarge.established false ∧
    ({ upliftSmall with uplift := 80, equitable := .yes } : Reward).upliftLarge.established ∧
    ({ upliftSmall with uplift := 80, equitable := .yes } : Reward).upliftSmall.established false ∧
    ({ upliftSmall with uplift := 80, equitable := .no } : Reward).upliftLarge.established false ∧
    ({ upliftSmall with uplift := 80, equitable := .yes } : Reward).specialTotal = 108000 ∧
    ({ upliftSmall with envPrevented := .no } : Reward).upliftSmall.established false := by decide +kernel

theorem exclusions_misconduct_and_life_saving_adjust_the_reward :
    ({ rewarded with priorContract := .yes, withinContract := .yes } : Reward).priorContractBar.established ∧
    ({ rewarded with priorContract := .yes, withinContract := .yes } : Reward).successful.established false ∧
    ({ rewarded with priorContract := .yes, withinContract := .no } : Reward).priorContractBar.established false ∧
    ({ rewarded with priorContract := .yes, withinContract := .no } : Reward).successful.established ∧
    ({ rewarded with prohibited := .yes, prohibitionReasonable := .yes, prohibitor := .master } : Reward).prohibitionBar.established ∧
    ({ rewarded with prohibited := .yes, prohibitionReasonable := .yes, prohibitor := .master } : Reward).owed = 0 ∧
    ({ rewarded with prohibited := .yes, prohibitionReasonable := .no, prohibitor := .master } : Reward).prohibitionBar.established false ∧
    ({ rewarded with prohibited := .yes, prohibitionReasonable := .yes, prohibitor := .assetOwner, assetOwnerOnBoard := .yes } : Reward).prohibitionBar.established false ∧
    ({ rewarded with prohibited := .yes, prohibitionReasonable := .yes, prohibitor := .assetOwner, assetOwnerOnBoard := .no } : Reward).prohibitionBar.established ∧
    ({ rewarded with fault := .yes, reductionPct := 50 } : Reward).rewardReduced.established ∧
    ({ rewarded with fault := .yes, reductionPct := 50 } : Reward).due = 40000 ∧
    ({ rewarded with fraud := .yes, reductionPct := 100 } : Reward).due = 0 ∧
    rewarded.rewardReduced.established false ∧
    ({ rewarded with negligentEnv := .yes, shipThreat := .yes } : Reward).specialDenied.established ∧
    ({ rewarded with negligentEnv := .yes, shipThreat := .yes } : Reward).rewardReduced.established false ∧
    ({ rewarded with negligentEnv := .no, shipThreat := .yes } : Reward).specialDenied.established false ∧
    ({ failedButThreat with lifeSaved := .yes, rescuedCharged := 5000 } : Reward).rescued.established ∧
    ({ failedButThreat with lifeSaved := .yes, rescuedCharged := 0 } : Reward).rescued.established false ∧
    upliftSmall.lifeShareClaim.established ∧ upliftSmall.payable = 78000 ∧
    ({ upliftSmall with lifeShare := 90000 } : Reward).lifeShareClaim.established false ∧
    ({ rewarded with lifeSaved := .yes, success := .no, reward := 0, lifeSavingActs := .yes, lifeShare := 1000 } : Reward).lifeShareClaim.established false ∧
    ({ rewarded with fault := .yes, reductionPct := 50, lifeSavingActs := .yes, directClaim := 40000 } : Reward).lifeDirect.established ∧
    ({ rewarded with fault := .yes, reductionPct := 50, lifeSavingActs := .yes, directClaim := 50000 } : Reward).lifeDirect.established false ∧
    ({ rewarded with lifeSavingActs := .yes, directClaim := 40000 } : Reward).lifeDirect.established false := by decide +kernel

/-! #### Beispiele: §§ 581 und 582 -/

def split : Split :=
  { party := "Bergungsschiff Möwe", atTime := evaluation, byOtherVessel := .yes, fromSalvageOrTug := .no, total := 90000,
    damages := 6000, expenses := 12000, ownerShare := 66000, masterShare := 12000, crewShare := 12000, plan := .yes,
    planAnnounced := .yes, pinnedVersionApplies := .yes }

def twoSalvors : Shares :=
  { party := "Bergungsunternehmen A und B", atTime := evaluation, reward := 100000,
    shares := [("A", 60000), ("B", 40000)], criteria := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], tolerated := .no,
    requestFromOwner := .no, requestUnreasonable := .no, pinnedVersionApplies := .yes }

theorem the_prize_is_split_two_thirds_one_sixth_one_sixth_and_shared_among_several_salvors :
    split.owner = 66000 ∧ split.master = 12000 ∧ split.crew = 12000 ∧ split.distribution.established ∧
    ({ split with ownerShare := 70000 } : Split).distribution.established false ∧
    ({ split with byOtherVessel := .no } : Split).distribution.established false ∧
    ({ split with fromSalvageOrTug := .yes } : Split).distribution.established false ∧
    ({ split with fromSalvageOrTug := .yes } : Split).exempt.established ∧ split.exempt.established false ∧
    split.crewPlan.established ∧ ({ split with planAnnounced := .no } : Split).crewPlan.established false ∧
    ({ split with agreedMaster := some 6000 } : Split).voidAgreement.established ∧
    ({ split with agreedCrew := some 12000 } : Split).voidAgreement.established false ∧
    ({ split with agreedMaster := some 6000, fromSalvageOrTug := .yes } : Split).voidAgreement.established false ∧
    twoSalvors.shared.established ∧ twoSalvors.byCriteria.established ∧
    ({ twoSalvors with shares := [("A", 100000), ("B", 100000)] } : Shares).shared.established false ∧
    ({ twoSalvors with shares := [("A", 100000)] } : Shares).shared.established false ∧
    ({ twoSalvors with criteria := [1, 2, 3] } : Shares).byCriteria.established false ∧
    ({ twoSalvors with tolerated := .yes, requestFromOwner := .yes, requestUnreasonable := .yes } : Shares).full.established ∧
    ({ twoSalvors with tolerated := .yes, requestFromOwner := .yes, requestUnreasonable := .no } : Shares).full.established false ∧
    twoSalvors.full.established false := by decide +kernel

/-! #### Beispiele: § 584 -/

def contract : Contract :=
  { party := "Kapitän Brandt", atTime := evaluation, actor := .master, onBehalfOf := .cargoOwner, goodsOnBoard := .yes,
    undueInfluence := .no, underDanger := .no, unfair := .no, excessiveHigh := .no, excessiveLow := .no,
    pinnedVersionApplies := .yes }

theorem authority_to_contract_and_the_two_grounds_for_review :
    contract.cargoAuthority.established ∧ ({ contract with actor := .owner } : Contract).cargoAuthority.established ∧
    ({ contract with actor := .other } : Contract).cargoAuthority.established false ∧
    ({ contract with goodsOnBoard := .no } : Contract).cargoAuthority.established false ∧
    ({ contract with onBehalfOf := .shipOwner } : Contract).shipAuthority.established ∧
    ({ contract with onBehalfOf := .shipOwner, actor := .owner } : Contract).shipAuthority.established false ∧
    contract.shipAuthority.established false ∧
    ({ contract with underDanger := .yes, unfair := .yes } : Contract).influence.established ∧
    ({ contract with undueInfluence := .yes, unfair := .yes } : Contract).influence.established ∧
    ({ contract with underDanger := .yes, unfair := .no } : Contract).influence.established false ∧
    ({ contract with unfair := .yes } : Contract).influence.established false ∧
    ({ contract with excessiveHigh := .yes } : Contract).imbalance.established ∧
    ({ contract with excessiveLow := .yes } : Contract).imbalance.established ∧
    contract.imbalance.established false := by decide +kernel

/-! #### Beispiele: §§ 585 und 586 -/

def cargoLien : Lien :=
  { creditor := "Nordsee Bergung GmbH", atTime := evaluation, claim := .reward, onShip := false, soleHolder := .yes,
    offered := .no, claimAmount := 85000, interest := 1000, costs := 500, stateShip := .no, nonCommercial := .no,
    immunity := .no, cargo := .no, humanitarian := .no, stateAgreed := .no, competing := .otherPledge,
    arisen := some (date("2026-09-01")), competingArisen := some (date("2026-08-01")), viaEnforcement := true,
    delivered := .no, defendant := .master, judgment := .yes, pinnedVersionApplies := .yes }

def oldLien : Lien := { cargoLien with arisen := some (date("2025-11-01")) }

theorem the_salvors_lien_covers_ship_and_cargo_unless_barred_and_ranks_by_arising :
    ({ cargoLien with onShip := true, claim := .special } : Lien).shipRights.established ∧
    ({ cargoLien with onShip := true, claim := .other } : Lien).shipRights.established false ∧
    cargoLien.shipRights.established false ∧ cargoLien.pledge.established ∧ cargoLien.retention.established ∧
    ({ cargoLien with claim := .special } : Lien).pledge.established false ∧
    ({ cargoLien with onShip := true } : Lien).pledge.established false ∧
    ({ cargoLien with soleHolder := .no } : Lien).retention.established false ∧
    ({ cargoLien with offered := .yes, securityAmount := 86500 } : Lien).securityBar.established ∧
    ({ cargoLien with offered := .yes, securityAmount := 80000 } : Lien).securityBar.established false ∧
    ({ cargoLien with claim := .special, stateShip := .yes, nonCommercial := .yes, immunity := .yes } : Lien).stateBar.established ∧
    ({ cargoLien with stateShip := .yes, nonCommercial := .no, immunity := .yes } : Lien).stateBar.established false ∧
    ({ cargoLien with cargo := .yes, humanitarian := .yes, stateAgreed := .yes } : Lien).humanitarianBar.established ∧
    ({ cargoLien with cargo := .yes, humanitarian := .yes, stateAgreed := .no } : Lien).humanitarianBar.established false ∧
    cargoLien.priorityAll.established ∧ ({ cargoLien with competing := .salvagePledge } : Lien).priorityAll.established false ∧
    ({ cargoLien with competing := .salvagePledge } : Lien).later.established ∧
    ({ cargoLien with competing := .salvagePledge, competingArisen := some (date("2026-10-01")) } : Lien).later.established false ∧
    ({ cargoLien with competing := .salvagePledge, competingArisen := some (date("2026-09-01")) } : Lien).equal.established ∧
    ({ cargoLien with competing := .salvagePledge } : Lien).equal.established false ∧
    ({ cargoLien with competing := .averagePledge, competingArisen := some (date("2026-09-20")) } : Lien).average.established ∧
    ({ cargoLien with competing := .averagePledge, competingArisen := some (date("2026-09-20")) } : Lien).rankText =
      "geht dem Pfandrecht für den Haverei-Beitrag nach" ∧
    ({ cargoLien with competing := .averagePledge, competingArisen := none } : Lien).average.established false ∧
    oldLien.lastDay = some (date("2026-11-01")) ∧ oldLien.lapsed.established ∧ cargoLien.lapsed.established false ∧
    ({ oldLien with seizure := some (date("2026-06-01")) } : Lien).seized.established ∧
    ({ oldLien with seizure := some (date("2026-06-01")) } : Lien).lapsed.established false ∧
    ({ oldLien with seizure := some (date("2026-12-01")) } : Lien).seized.established false ∧
    ({ oldLien with seizure := some (date("2026-12-01")) } : Lien).lapsed.established ∧
    cargoLien.enforced.established ∧ ({ cargoLien with viaEnforcement := false } : Lien).enforced.established false ∧
    cargoLien.suit.established ∧ ({ cargoLien with delivered := .yes } : Lien).suit.established false ∧
    ({ cargoLien with defendant := .owner } : Lien).suit.established false ∧
    cargoLien.judgmentBinds.established ∧ ({ cargoLien with judgment := .no } : Lien).judgmentBinds.established false := by
  decide +kernel

/-! #### Beispiele: § 587 -/

def secured : Security :=
  { salvor := "Nordsee Bergung GmbH", atTime := evaluation, claim := .reward, debtor := "Reederei Elbe", demanded := 86000,
    claimAmount := 85000, interest := 1000, costs := 500, stateShip := .no, nonCommercial := .no, immunity := .no,
    actor := .owner, cargoRelease := .yes, removed := .yes, consent := .no, satisfied := .no, secured := .no,
    delivered := .yes, masterFault := .yes, pinnedVersionApplies := .yes }

theorem security_removal_ban_and_the_masters_liability :
    secured.demand.established ∧ ({ secured with claim := .special } : Security).demand.established ∧
    ({ secured with claim := .costs } : Security).demand.established false ∧
    ({ secured with demanded := 90000 } : Security).demand.established false ∧
    ({ secured with debtor := "" } : Security).demand.established false ∧
    ({ secured with stateShip := .yes, nonCommercial := .yes, immunity := .yes } : Security).stateException.established ∧
    ({ secured with stateShip := .yes, nonCommercial := .yes, immunity := .yes } : Security).demand.established false ∧
    secured.stateException.established false ∧
    secured.ensureCargo.established ∧ ({ secured with actor := .master } : Security).ensureCargo.established false ∧
    ({ secured with cargoRelease := .no } : Security).ensureCargo.established false ∧
    secured.removalBar.established ∧ ({ secured with consent := .yes } : Security).removalBar.established false ∧
    ({ secured with satisfied := .yes } : Security).removalBar.established false ∧
    ({ secured with secured := .yes } : Security).removalBar.established false ∧
    ({ secured with actor := .master } : Security).masterLiable.established ∧
    secured.masterLiable.established false ∧
    ({ secured with actor := .master, masterFault := .no } : Security).masterLiable.established false ∧
    ({ secured with actor := .master, consent := .yes } : Security).masterLiable.established false := by decide +kernel

private def aidCase (id description : String) (a : Aid) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft wird, ob der Helfer Berger ist und welche Pflichten bestehen. Gewässer, Art des Gegenstands und Gefahrenlage sind Eingaben; Sorgfalt und Erforderlichkeit der Unterstützung werden als Belege eingegeben."]⟩

private def rewardCase (id description : String) (a : Reward) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Beträge sind ganze Euro. Erfolg, Umweltgefahr, Verbot, vorheriger Vertrag, Fehlverhalten und Billigkeit werden als Belege eingegeben; die Höhe im Einzelfall setzt das Gericht fest."]⟩

private def splitCase (id description : String) (a : Split) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Die Teilung wird mit ganzen Euro nachgerechnet; der Rest ist durch sechs teilbar angenommen."]⟩

private def sharesCase (id description : String) (a : Shares) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Der Anteil jedes Bergers wird als Eingabe übernommen und nur gegen den Gesamtbetrag geprüft."]⟩

private def contractCase (id description : String) (a : Contract) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Unzulässige Beeinflussung, Gefahrdruck, Unbilligkeit und Missverhältnis werden als Belege eingegeben."]⟩

private def lienCase (id description : String) (a : Lien) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Das Ende der Bergungsmaßnahmen gilt als Entstehungstag der Forderung; die Jahresfrist wird nach den §§ 187, 188 BGB berechnet."]⟩

private def securityCase (id description : String) (a : Security) : PackageCase :=
  ⟨"hgb-salvage-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Ausreichende Sicherheit wird als Betrag gegen Forderung, Zinsen und Kosten geprüft; Zustimmung, Befriedigung und Verschulden sind Belege."]⟩

def cases : List PackageCase := [
  aidCase "aid-sea-ship" "Ein Schlepper hilft einem havarierten Frachter in der Nordsee." seaRescue,
  aidCase "aid-inland-sea-ship" "Ein Seeschiff gerät im Hafenbecken in Gefahr." inlandSea,
  aidCase "aid-inland-from-sea-ship" "Ein Binnenschiff wird in Binnengewässern von einem Seeschiff aus gerettet." inlandBarge,
  aidCase "aid-inland-without-sea-ship" "Ein Binnenschiff wird in Binnengewässern von einem Binnenfahrzeug geborgen; die Unterstützung anderer ist nicht geboten, die Zusammenarbeit fehlt."
    { inlandBarge with
      fromSeaShip := .no, othersNeeded := .no, requestReasonable := .no, person := .other, broughtToSafety := .no,
      agreementDeviates := .no, significant := .no },
  aidCase "aid-floating-device" "Ein Schwimmkran gerät in Seenot." { seaRescue with thing := .floatingDevice },
  aidCase "aid-freight-claim" "Ein gefährdeter Frachtanspruch wird gesichert." { seaRescue with thing := .freightClaim },
  aidCase "aid-shore-object" "Eine fest am Ufer verankerte Anlage wird gerettet."
    { seaRescue with thing := .property, fixedPermanent := .yes },
  aidCase "aid-platform" "Eine Bohrinsel im Einsatz wird gerettet."
    { seaRescue with thing := .platform, platformOnSite := .yes },
  rewardCase "reward-success" "Die Bergung eines Frachters gelingt; Bergelohn und Bergungskosten werden anteilig verlangt." rewarded,
  rewardCase "reward-over-value" "Der verlangte Bergelohn übersteigt den Wert der geborgenen Sache; Aufwendungen werden extra verlangt."
    { rewarded with reward := 450000, charges := 0, claimTotal := 450000, owners := [], expensesExtra := 3000 },
  rewardCase "reward-criteria-missing" "Der Bergelohn wird festgesetzt, ohne das Kriterium 7 zu berücksichtigen."
    { rewarded with criteria := [1, 2, 3, 4, 5, 6, 8, 9, 10] },
  rewardCase "reward-agreed-wrong-shares" "Die Parteien vereinbaren die Höhe; die Eigentümer sollen nicht nach Werten zahlen."
    { rewarded with
      agreedAmount := .yes, owners := [("Reederei Elbe", 300000, 70000), ("Ladungseigner Weser", 100000, 15000)] },
  rewardCase "special-without-success" "Erfolg fehlt: kein Bergelohn, aber das Schiff bedrohte die Umwelt." failedButThreat,
  rewardCase "special-uplift-30" "Ein Umweltschaden wird verhütet; Zuschlag von 30 Prozent; beide Schiffe gehören demselben Eigentümer; Lebensretter verlangt Anteil."
    upliftSmall,
  rewardCase "special-uplift-100" "Zuschlag von 80 Prozent, weil es billig und gerecht erscheint."
    { upliftSmall with uplift := 80, equitable := .yes },
  rewardCase "special-uplift-not-equitable" "Zuschlag von 80 Prozent ohne Billigkeit; der Berger war nachlässig bei der Umweltabwehr."
    { upliftSmall with uplift := 80, equitable := .no, negligentEnv := .yes },
  rewardCase "reward-prohibited" "Der Kapitän verbietet die Hilfe ausdrücklich und vernünftig; der Berger hilft trotzdem."
    { rewarded with prohibited := .yes, prohibitionReasonable := .yes, prohibitor := .master },
  rewardCase "reward-prior-contract" "Der Berger erfüllt nur einen vor der Gefahr geschlossenen Vertrag."
    { rewarded with priorContract := .yes, withinContract := .yes },
  rewardCase "reward-salvor-fault" "Der Berger hat die Bergung durch eigenes Verschulden erschwert; der Bergelohn wird um die Hälfte gekürzt."
    { rewarded with fault := .yes, reductionPct := 50 },
  rewardCase "reward-reduced-life-saver" "Der Bergelohn ist wegen Fehlverhaltens gekürzt; ein Lebensretter verlangt die Minderung unmittelbar."
    { rewarded with fault := .yes, reductionPct := 50, lifeSavingActs := .yes, directClaim := 40000 },
  rewardCase "life-saving-only" "Menschen werden gerettet, ein Vermögensgegenstand nicht; sie sollen Bergelohn zahlen."
    { rewarded with
      success := .no, reward := 0, charges := 0, claimTotal := 0, owners := [], lifeSaved := .yes, rescuedCharged := 5000,
      lifeSavingActs := .yes, lifeShare := 1000 },
  splitCase "split-other-vessel" "Ein Handelsschiff birgt ein anderes Schiff; der Erlös wird verteilt." split,
  splitCase "split-salvage-tug" "Die Bergung erfolgt von einem Bergungsschlepper aus." { split with fromSalvageOrTug := .yes },
  splitCase "split-detriment" "Der Eigner will mit dem Kapitän eine geringere Beteiligung vereinbaren; falsche Verteilung, Plan nicht bekannt gegeben."
    { split with agreedMaster := some 6000, ownerShare := 70000, planAnnounced := .no },
  sharesCase "shares-two-salvors" "Zwei Bergungsunternehmen teilen sich den Bergelohn." twoSalvors,
  sharesCase "shares-both-claim-full" "Beide Berger verlangen den vollen Bergelohn; das Ersuchen des Eigentümers war vernünftig."
    { twoSalvors with
      shares := [("A", 100000), ("B", 100000)], tolerated := .yes, requestFromOwner := .yes, requestUnreasonable := .no },
  sharesCase "shares-unreasonable-request" "Der Eigentümer verlangt unvernünftig, die Konkurrenz hinzunehmen."
    { twoSalvors with tolerated := .yes, requestFromOwner := .yes, requestUnreasonable := .yes },
  contractCase "contract-cargo-authority" "Der Kapitän schließt für die Ladungseigner einen Bergungsvertrag." contract,
  contractCase "contract-ship-owner" "Der Kapitän schließt den Vertrag im Namen des Schiffseigentümers."
    { contract with onBehalfOf := .shipOwner },
  contractCase "contract-no-authority" "Ein Schiffsmakler schließt den Vertrag; der Vertrag war unter Gefahrdruck fair."
    { contract with actor := .other, underDanger := .yes, unfair := .no },
  contractCase "contract-under-danger" "Der Vertrag wurde unter dem Einfluss der Gefahr zu unbilligen Bedingungen geschlossen."
    { contract with underDanger := .yes, unfair := .yes },
  contractCase "contract-excessive" "Die vereinbarte Vergütung ist übermäßig hoch." { contract with excessiveHigh := .yes },
  lienCase "lien-ship" "Der Berger beansprucht Sondervergütung am geborgenen Schiff."
    { cargoLien with onShip := true, claim := .special },
  lienCase "lien-cargo" "Der Berger hält als Alleinbesitzer die geborgene Ladung zurück; ein früheres Bankpfandrecht konkurriert." cargoLien,
  lienCase "lien-special-on-cargo" "Der Berger will wegen Sondervergütung ein Pfandrecht an der Ladung; Sicherheit wird unzureichend angeboten."
    { cargoLien with claim := .special, offered := .yes, securityAmount := 80000 },
  lienCase "lien-security-and-later-salvor" "Ausreichende Sicherheit wird angeboten; zugleich konkurriert ein früher beendeter Bergungseinsatz."
    { cargoLien with offered := .yes, securityAmount := 86500, competing := .salvagePledge },
  lienCase "lien-state-immune" "Der Berger beansprucht das Pfandrecht an einem Staatsschiff im nichtgewerblichen Dienst."
    { cargoLien with onShip := true, stateShip := .yes, nonCommercial := .yes, immunity := .yes },
  lienCase "lien-humanitarian-cargo" "Der Berger beansprucht ein Pfandrecht an gespendeter humanitärer Ladung; ein gleichzeitig beendeter Einsatz konkurriert."
    { cargoLien with
      cargo := .yes, humanitarian := .yes, stateAgreed := .yes, competing := .salvagePledge,
      competingArisen := some (date("2026-09-01")) },
  lienCase "lien-average-pledge" "Ein Pfandrecht für einen Haverei-Beitrag aus demselben Ereignis entsteht später."
    { cargoLien with competing := .averagePledge, competingArisen := some (date("2026-09-20")) },
  lienCase "lien-expired-delivered" "Das Pfandrecht ist über ein Jahr alt; die Ladung ist ausgeliefert, verklagt wird der Eigentümer."
    { oldLien with delivered := .yes, defendant := .owner },
  lienCase "lien-seizure-preserved" "Das Pfandrecht ist über ein Jahr alt, die Beschlagnahme war aber rechtzeitig."
    { oldLien with seizure := some (date("2026-06-01")) },
  securityCase "security-demand" "Der Berger verlangt Sicherheit; der Schiffseigentümer soll die Ladungssicherheit sicherstellen." secured,
  securityCase "security-state-ship" "Das geborgene Schiff ist ein Staatsschiff im nichtgewerblichen Dienst."
    { secured with stateShip := .yes, nonCommercial := .yes, immunity := .yes },
  securityCase "security-master-delivers" "Der Kapitän liefert Ladung entgegen dem Entfernungsverbot aus."
    { secured with actor := .master },
  securityCase "security-consent" "Der Berger hat der Entfernung zugestimmt; der Kapitän liefert aus."
    { secured with actor := .master, consent := .yes }
]

end Examples

def package : Package :=
  ⟨"salvage", "Bergung nach §§ 574–587 HGB", Examples.cases⟩

end GermanLegalLean.HGB.Salvage
