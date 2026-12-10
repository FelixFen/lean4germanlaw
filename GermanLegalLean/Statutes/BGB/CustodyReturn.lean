import GermanLegalLean.Statutes.BGB.CustodyPerformance

namespace GermanLegalLean.BGB.CustodyReturn

open CustodyAgreements
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev depositorDemandSource := "bgb.695.0.1.depositor-may-demand-return-at-any-time"
abbrev depositorClockSource := "bgb.695.0.2.return-limitation-starts-with-effective-demand"
abbrev indefiniteCustodySource := "bgb.696.0.1.keeper-may-demand-retaking-at-any-time-without-fixed-period"
abbrev earlyRetakingSource := "bgb.696.0.2.important-reason-required-for-early-retaking"
abbrev keeperClockSource := "bgb.696.0.3.retake-limitation-starts-with-effective-demand"
abbrev placeSource := "bgb.697.0.1.return-at-the-place-where-property-was-to-be-kept"
abbrev deliverySource := "bgb.697.0.1.keeper-need-not-bring-thing-to-depositor"
abbrev ownMoneySource := "bgb.698.0.1.custodian-pays-interest-from-own-use-of-deposited-money"

inductive DemandDirection where | depositorReturns | keeperRequestsRetaking
  deriving BEq, Repr

structure Demand where
  ref : Ref
  direction : DemandDirection
  byParticipant : String
  toParticipant : String
  made : Occurrence
  reached : Occurrence
  effectiveReceiptForTheSpecifiedParticipant : Evidence := .unknown
  establishedContentsForThisItem : Evidence := .unknown
  madeBeforeReceiptAtSharedMark : Evidence := .unknown
  afterHandoverAtSharedMark : Evidence := .unknown
  afterConclusionAtSharedMark : Evidence := .unknown
  itemWasStillOwedWhenDemandReached : Evidence := .unknown
  firstEffectiveDemandForThisSameDuty : Evidence := .unknown
  deriving Repr

def Demand.bound (r : Demand) (c : Contract) (d : Deposit) (direction : DemandDirection) (source : String) : Guard :=
  let who := if direction == .depositorReturns then c.ref.depositor else c.ref.keeper
  let other := if direction == .depositorReturns then c.ref.keeper else c.ref.depositor
  let question := if direction == .depositorReturns then CustodyQuestion.demandReturn else .demandRetaking
  .all [d.safekeepingOwed c,c.correspondingRule question r.reached.atTime source,
    .check "Verlangen betrifft die tatsächlich hinterlegte Sache und richtet sich an den gerade zuständigen Vertragspartner"
      (r.ref == c.ref && r.direction == direction && r.byParticipant == who && r.toParticipant == other),
    ({ref := r.ref,event := r.made} : Point).bound c.ref c.asOf source "Bezeichnetes Verlangen wurde tatsächlich erklärt",
    ({ref := r.ref,event := r.reached} : Point).bound c.ref c.asOf source "Genau dieses Verlangen ist dem anderen Vertragspartner tatsächlich zugegangen",
    chronology source [c.concluded,d.handover,r.made,r.reached],
    followsOrCoincides source "Konkretes Verlangen wurde vor oder bei seinem tatsächlichen Zugang abgegeben"
      r.made r.reached r.madeBeforeReceiptAtSharedMark,
    PaidBusinessManagement.ordered source "Verlangen erreicht den anderen Vertragspartner nach Übergabe der konkreten Sache"
      d.handover r.reached r.afterHandoverAtSharedMark,
    PaidBusinessManagement.ordered source "Verlangen wurde im konkreten wirksamen Verwahrungsverhältnis gestellt"
      c.concluded r.reached r.afterConclusionAtSharedMark,
    fact source "Zugang beim genau bezeichneten Beteiligten wirkt rechtlich für dieses Verlangen" r.effectiveReceiptForTheSpecifiedParticipant,
    fact source "Tatsächlich wirksames Verlangen betrifft die konkrete hinterlegte Sache" r.establishedContentsForThisItem,
    fact source "Rückgabe oder Rücknahme der konkret hinterlegten Sache war bei Zugang noch möglich und als Position offen"
      r.itemWasStillOwedWhenDemandReached]

def Demand.returnOwed (r : Demand) (c : Contract) (d : Deposit) : Guard :=
  r.bound c d .depositorReturns depositorDemandSource

def Demand.withReturnLimitationStart (r : Demand) (c : Contract) (d : Deposit) (next : Tick → Guard) : Guard := .all [
  r.returnOwed c d,
  c.correspondingRule .returnLimitation r.reached.atTime depositorClockSource,
  fact depositorClockSource "Dies ist das erste wirksame Rückgabeverlangen für dieselbe noch offene Rückgabepflicht"
    r.firstEffectiveDemandForThisSameDuty,
  fact depositorClockSource "Verjährungsbeginn knüpft an den tatsächlichen rechtlichen Zugang der konkreten Rückforderung an" .yes,
  next r.reached.atTime]

structure FixedPeriod where
  ref : Ref
  agreed : Occurrence
  legallyDeterminedEnd : Datum Tick
  bindingPeriodForPreciselyThisItem : Evidence := .unknown
  inForceAtSameMark : Evidence := .unknown
  deriving Repr

def FixedPeriod.withEndAt (f : FixedPeriod) (c : Contract) (event : Occurrence) (source : String) (next : Tick → Guard) : Guard := .all [
  ({ref := f.ref,event := f.agreed} : Point).bound c.ref c.asOf source "Bestimmte Aufbewahrungszeit wurde tatsächlich vereinbart",
  chronology source [c.concluded,f.agreed,event],
  followsOrCoincides source "Genau diese Aufbewahrungsabrede gilt bereits zum bewerteten Ereignis"
    f.agreed event f.inForceAtSameMark,
  fact source "Der bezeichnete Endtermin ist für genau dieses Verhältnis rechtlich bestimmt und bei der Prüfung verbindlich"
    f.bindingPeriodForPreciselyThisItem,
  f.legallyDeterminedEnd.checked "Rechtlich bestimmtes Ende der Aufbewahrungszeit" [source] fun ending => .all [
    .check "Der vereinbarte Endtermin fällt nicht vor den Beginn der Verwahrungsvereinbarung" (c.concluded.atTime ≤ ending),next ending]]

inductive Period where
  | indefinite (noPeriodWasDetermined : Evidence)
  | fixed (terms : FixedPeriod)
  | unknown | disputed
  deriving Repr

structure ImportantReason where
  ref : Ref
  forDemand : String
  concernsEarlyRetakingFromThisContract : Evidence := .unknown
  legallyImportantAtActualDemand : Evidence := .unknown
  deriving Repr

def ImportantReason.applies (p : ImportantReason) (r : Demand) (c : Contract) : Guard :=
  if p.ref != c.ref || p.forDemand != r.reached.name then
    gap earlyRetakingSource "Wichtiger Grund gehört zum konkreten Vertrag und tatsächlich wirksamen Rücknahmeverlangen"
  else .all [
    fact earlyRetakingSource "Gründe beziehen sich auf die Voraussetzungen gerade der vorzeitigen Rücknahme" p.concernsEarlyRetakingFromThisContract,
    fact earlyRetakingSource "Bei diesem konkreten Zugang lag ein rechtlich wichtiger Grund für die vorzeitige Rücknahme vor" p.legallyImportantAtActualDemand]

def Demand.retakingWithoutPeriod (r : Demand) (c : Contract) (d : Deposit) (noDeterminedEnd : Evidence) : Guard := .all [
  r.bound c d .keeperRequestsRetaking indefiniteCustodySource,
  fact indefiniteCustodySource "Für die Aufbewahrung wurde keine Zeit bestimmt" noDeterminedEnd]

def Demand.earlyRetaking (r : Demand) (c : Contract) (d : Deposit) (f : FixedPeriod) (p : ImportantReason) : Guard := .all [
  r.bound c d .keeperRequestsRetaking earlyRetakingSource,
  chronology earlyRetakingSource [c.concluded,d.handover,r.made,r.reached,f.agreed],
  f.withEndAt c r.reached earlyRetakingSource fun ending => .all [
    .check "Verlangen ist vor dem rechtlich bestimmten Ende der konkreten Aufbewahrung zugegangen" (r.reached.atTime < ending),
    p.applies r c]]

def Demand.retakingOwed (r : Demand) (c : Contract) (d : Deposit) (period : Period) (p : ImportantReason) : Guard :=
  match period with
  | .indefinite confirmed => r.retakingWithoutPeriod c d confirmed
  | .fixed f =>
    let coherent := chronology earlyRetakingSource [c.concluded,d.handover,r.made,r.reached,f.agreed]
    if !coherent.established then coherent else .all [r.bound c d .keeperRequestsRetaking earlyRetakingSource,
      f.withEndAt c r.reached earlyRetakingSource fun ends =>
        if ends ≤ r.reached.atTime then
          fact earlyRetakingSource "Das konkret wirksame Verlangen ist nach Ablauf der maßgeblichen Aufbewahrungszeit zugegangen" .yes
        else p.applies r c]
  | .unknown => gap indefiniteCustodySource "Feststellung, ob und bis wann die Aufbewahrungszeit bestimmt ist"
  | .disputed => fact indefiniteCustodySource "Geltung einer bestimmten Aufbewahrungszeit für dieses Rücknahmeverlangen streitig" .disputed

def Demand.withRetakeLimitationStart (r : Demand) (c : Contract) (d : Deposit) (period : Period) (p : ImportantReason)
    (next : Tick → Guard) : Guard := .all [
  r.retakingOwed c d period p,
  c.correspondingRule .retakingLimitation r.reached.atTime keeperClockSource,
  fact keeperClockSource "Dies ist das erste wirksame Rücknahmeverlangen für dieselbe noch offene Rücknahmepflicht"
    r.firstEffectiveDemandForThisSameDuty,
  fact keeperClockSource "Verjährungsbeginn ist an das wirksame Rücknahmeverlangen gebunden" .yes,
  next r.reached.atTime]

structure ReturnPlace where
  ref : Ref
  returnIsRequiredAt : Occurrence
  lawfulCustodyLocation : String
  underContractThisWasWhereCustodyWasOwed : Evidence := .unknown
  deriving Repr

def ReturnPlace.owedThere (p : ReturnPlace) (c : Contract) (d : Deposit) (checkPlace : String → Guard) : Guard := .all [
  d.safekeepingOwed c,
  c.correspondingRule .returnPlace p.returnIsRequiredAt.atTime placeSource,
  ({ref := p.ref,event := p.returnIsRequiredAt} : Point).bound c.ref c.asOf placeSource "Konkret maßgeblicher Rückgabevorgang ist belegt",
  chronology placeSource [c.concluded,d.handover,p.returnIsRequiredAt],
  .check "Rückgabevorgang liegt in dem Zeitraum nach Übergabe der Sache" (d.handover.atTime ≤ p.returnIsRequiredAt.atTime),
  .check "Maßgeblicher rechtlicher Aufbewahrungsort ist bezeichnet" !p.lawfulCustodyLocation.isEmpty,
  fact placeSource "Der rechtlich geschuldete Aufbewahrungsort folgt aus dem konkreten Verwahrungsverhältnis"
    p.underContractThisWasWhereCustodyWasOwed,
  checkPlace p.lawfulCustodyLocation]

def ReturnPlace.noStatutoryDeliveryDuty (p : ReturnPlace) (c : Contract) (d : Deposit) : Guard :=
  p.owedThere c d fun _ => fact deliverySource "§ 697 verpflichtet den Verwahrer nicht dazu, die konkrete Sache zum Hinterleger zu bringen" .yes

structure ReturnPerformance where
  handover : Point
  legallyReceivesForDepositor : Evidence := .unknown
  location : String
  actuallyReturnedThisPreciseItem : Evidence := .unknown
  afterReturnBecameDueAtSharedMark : Evidence := .unknown
  deriving Repr

def ReturnPerformance.atOwedPlace (x : ReturnPerformance) (p : ReturnPlace) (c : Contract) (d : Deposit) : Guard := .all [
  p.owedThere c d fun place => .check "Tatsächliche Rückgabe erfolgt am geschuldeten Aufbewahrungsort" (place == x.location),
  x.handover.bound c.ref c.asOf placeSource "Genau diese Sache ist tatsächlich zurückgegeben worden",
  chronology placeSource [c.concluded,d.handover,p.returnIsRequiredAt,x.handover.event],
  followsOrCoincides placeSource "Die tatsächliche Rückgabe ist der konkret maßgeblichen Rückgabeposition zeitlich zugeordnet"
    p.returnIsRequiredAt x.handover.event x.afterReturnBecameDueAtSharedMark,
  fact placeSource "Tatsächlicher Empfänger nimmt die konkrete Sache rechtlich wirksam für den Hinterleger entgegen" x.legallyReceivesForDepositor,
  fact placeSource "Rechtlich geschuldeter konkreter Gegenstand wurde zurückgegeben" x.actuallyReturnedThisPreciseItem]

structure MoneyUse where
  point : CustodyAt
  cashObject : String
  byKeeper : String
  actualPortionCents : Datum Nat
  usedExactlyThisDepositedMoneyForOneself : Evidence := .unknown
  deriving Repr

def MoneyUse.interestOwed (u : MoneyUse) (c : Contract) (d : Deposit) : Guard := .all [
  u.point.during c d ownMoneySource,
  .check "Geldverwendung betrifft genau diesen Verwahrer und den ihm tatsächlich hinterlegten Geldbestand"
    (u.cashObject == c.ref.object && u.byKeeper == c.ref.keeper),
  (match c.objectKind with
  | .cash denomination known => .all [.check "Währung des hinterlegten Geldes ist bestimmt" !denomination.isEmpty,
    fact ownMoneySource "Die Verwahrung betrifft tatsächlich diesen hinterlegten Geldbestand" known]
  | .ordinaryMovable _ | .fungibleGoods _ | .securities _ | .immovable => .bottom
  | .animal a =>
    if a.identifiedAsAnimal == .yes then
      .deny (fact ownMoneySource "Die hier hinterlegte Tierposition ist kein hinterlegter Geldbestand" a.identifiedAsAnimal)
    else if a.identifiedAsAnimal == .disputed then fact ownMoneySource "Einordnung des hinterlegten Gegenstands ist streitig" .disputed
    else gap ownMoneySource "Einordnung des hinterlegten Gegenstands als Geld oder Tier"
  | .unknown => gap ownMoneySource "Ob der verwahrte Gegenstand hinterlegtes Geld ist"
  | .disputed => fact ownMoneySource "Geldeigenschaft des konkret Verwahrten ist streitig" .disputed),
  fact ownMoneySource "Verwahrer hat gerade diesen ihm hinterlegten Geldbestand in dem bezeichneten Umfang tatsächlich für sich verwendet"
    u.usedExactlyThisDepositedMoneyForOneself,
  match u.actualPortionCents with
  | .found 0 => fact ownMoneySource "Es ist kein positiv verwendeter Teilbetrag festgestellt" .no
  | .disputed => fact ownMoneySource "Konkrete Geldverwendung steht in der beurteilten Höhe im Tatsachenstreit" .disputed
  | _ => .top]

def MoneyUse.withInterestStart (u : MoneyUse) (c : Contract) (d : Deposit) (next : Tick → Guard) : Guard := .all [
  u.interestOwed c d,next u.point.action.event.atTime]

def MoneyUse.withInterestBase (u : MoneyUse) (c : Contract) (d : Deposit) (next : Nat → Guard) : Guard := .all [
  u.interestOwed c d,u.actualPortionCents.checked "Tatsächlich für sich verwendeter Teilbetrag in der bestätigten einheitlichen Währung" [ownMoneySource] next]

end GermanLegalLean.BGB.CustodyReturn
