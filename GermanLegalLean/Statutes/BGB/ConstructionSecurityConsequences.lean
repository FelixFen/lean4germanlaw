import GermanLegalLean.Statutes.BGB.ConstructionPerformanceSecurity
import GermanLegalLean.Statutes.BGB.ConstructionTerminationForm

namespace GermanLegalLean.BGB.ConstructionSecurityConsequences

open AvoidanceGrounds (Moment Observation)
open ConstructionPerformanceSecurity
open ConstructionTerminationForm (Document)
open Obligations (Datum)
open WorkContracts (Review WorkRef fact gap)
open WorkTermination (Notice FeeSplit DeductionAccount CalculationHistory)
open ServiceContractDuration (dates earlier)

structure ReceivedSecurity where
  instrument : Instrument
  received : Observation
  legallyObtained : Evidence := .unknown
  stillEffectiveAtAssessment : Evidence := .unknown
  principalCoveredCents : Datum Nat := .unknown
  allocatedToExactlyThisRemuneration : Evidence := .unknown
  deriving Repr

def ReceivedSecurity.historicallyObtained (a : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  g.applies r,a.instrument.linked d r mortgageSource,
  (match a.instrument.provider with
  | .otherAllowedSecurity legal => fact mortgageSource "Sicherheit gehört zu einer gesetzlich zulässigen Form" legal
  | _ => a.instrument.bankRoute d g r),
  a.received.seen r.asOf "Der Unternehmer hat das bezeichnete Sicherungsmittel tatsächlich erlangt" [mortgageSource],
  dates a.instrument.offered a.received Moment.noLaterThan mortgageSource
    "Erlangte Sicherheit ist dem bereits angebotenen Sicherungsmittel zeitlich zugeordnet",
  fact mortgageSource "Der Unternehmer erlangte die Sicherheit zu diesem Vorgang rechtlich wirksam"
    a.legallyObtained,
  fact mortgageSource "Deckung des Vergütungsanspruchs ist vom Umfang etwaiger Nebenforderungen getrennt ermittelt"
    a.allocatedToExactlyThisRemuneration,
  match a.principalCoveredCents.value?,a.instrument.amountCents.value? with
  | some principal,some security => .check "Die auf diese Vergütung entfallende Deckung ist positiv und innerhalb des Sicherungsmittels"
      (0 < principal && principal ≤ security)
  | _,_ => gap mortgageSource "Erhaltene Sicherheit und der von ihr erfasste Vergütungsanteil sind beziffert"]

def ReceivedSecurity.qualified (a : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  a.historicallyObtained d g r,
  fact mortgageSource "Der Unternehmer hält dieselbe wirksam erlangte Sicherheit am Bewertungszeitpunkt"
    a.stillEffectiveAtAssessment]

def ReceivedSecurity.toMortgageHistory (a : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review)
    (mortgageDebt : ConstructionMortgageClaim.WorkDebt) :
    Option ConstructionMortgageClaim.SecurityHistory := do
  if !(a.qualified d g r).established || mortgageDebt.contract != r.ref || mortgageDebt.id != d.id then none
  else
    let route := match a.instrument.provider with
      | .bank _ | .creditInsurer _ => ConstructionMortgageClaim.SecurityRoute.under650fTwo
      | _ => .under650fOne
    some (.obtained ⟨r.ref,d.id,a.instrument.id,route,a.received,.yes,.yes,a.principalCoveredCents⟩)

def ReceivedSecurity.excludesMortgageInThisExtent (a : ReceivedSecurity) (d : SecurityDemand) (g : Regime)
    (m : ConstructionMortgageClaim.Demand) (r : Review) : Guard := .all [
  a.qualified d g r,
  .check "Sicherungshypothek und erlangte Bauhandwerkersicherheit betreffen dieselbe Vergütungsforderung"
    (m.debt.id == d.id && m.debt.contract == r.ref)]

structure AnnualCost where
  contract : WorkRef
  instrument : String
  span : String
  fromTime : Observation
  through : Observation
  authorizedYearShare : Nat × Nat
  securedCentsForPeriod : Datum Nat
  usualCostsCents : Datum Nat
  securityEffectiveDuringPeriod : Evidence := .unknown
  annualShareAndCostsVerified : Evidence := .unknown
  requiredBecauseOfCustomersObjection : Evidence := .unknown
  thatObjectionWasUnfounded : Evidence := .unknown
  deriving Repr

def AnnualCost.identified (c : AnnualCost) (s : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  .all [s.historicallyObtained d g r,
    .check "Kosten sind der erlangten Sicherheit und einem konkret bezeichneten Zeitraum zugeordnet"
      (c.contract == r.ref && c.instrument == s.instrument.id && !c.span.isEmpty),
    c.fromTime.seen r.asOf "Erstattungszeitraum beginnt" [reimbursementSource],
    c.through.seen r.asOf "Erstattungszeitraum ist bis zum bezeichneten Stichtag belegt" [reimbursementSource],
    dates c.fromTime c.through earlier reimbursementSource "Der geprüfte Erstattungszeitraum hat positive Dauer",
    dates s.received c.fromTime Moment.noLaterThan reimbursementSource
      "Kostenzeitraum betrifft das bereits erlangte Sicherungsmittel",
    fact reimbursementSource "Der geprüfte Aufwand betrifft den Zeitraum, in dem genau diese Sicherheit wirksam gehalten wurde"
      c.securityEffectiveDuringPeriod,
    .check "Rechtlich zugeordnetes Verhältnis zur Jahresdauer ist positiv und als Bruch bestimmt"
      (c.authorizedYearShare.1 > 0 && c.authorizedYearShare.2 > 0),
    fact reimbursementSource "Sicherungsbetrag, rechtlich maßgeblicher Jahresanteil und vom Besteller getragene übliche Kosten sind bestimmt"
      c.annualShareAndCostsVerified,
    c.usualCostsCents.checked "Übliche Kosten dieses geprüften Zeitraums stehen fest" [reimbursementSource] (fun _ => .top),
    c.securedCentsForPeriod.checked "Maßgeblicher Sicherungsbetrag für diesen Zeitraum steht fest" [reimbursementSource] (fun _ => .top)]

def AnnualCost.exception (c : AnnualCost) (s : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  .all [c.identified s d g r,
    fact objectionCostsSource "Sicherheit musste in diesem Zeitraum wegen der bezeichneten Einwendungen des Bestellers fortbestehen"
      c.requiredBecauseOfCustomersObjection,
    fact objectionCostsSource "Gerade diese Einwendungen gegen die Vergütung haben sich als unbegründet erwiesen"
      c.thatObjectionWasUnfounded]

def AnnualCost.reimbursable (c : AnnualCost) (s : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  .all [c.identified s d g r,.deny (c.exception s d g r)]

def AnnualCost.exactAmount (c : AnnualCost) (s : ReceivedSecurity) (d : SecurityDemand) (g : Regime) (r : Review) :
    Option (Nat × Nat) := do
  if !(c.reimbursable s d g r).established then none else
    let usual ← c.usualCostsCents.value?
    let principal ← c.securedCentsForPeriod.value?
    let den := 100 * c.authorizedYearShare.2
    some (min (usual * den) (principal * 2 * c.authorizedYearShare.1),den)

structure SecurityDeadline where
  ref : WorkRef
  demand : String
  request : String
  received : Observation
  firstAfterExpiry : Datum Moment := .unknown
  properDemandForThisSecurity : Evidence := .unknown
  periodReasonable : Evidence := .unknown
  noAdequateSecurityByExpiry : Evidence := .unknown
  deriving Repr

def SecurityDeadline.unfulfilled (n : SecurityDeadline) (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  .all [r.inCase n.ref stopSource,
    .check "Fristsetzung und scheinbar ausstehende Sicherheit gehören zum konkret bezeichneten Verlangen"
      (n.demand == d.id && !n.request.isEmpty),
    d.demandable g r,
    n.received.seen r.asOf "Verlangen nach Leistung der Sicherheit mit Fristsetzung ging dem Besteller zu" [stopSource],
    r.onOrAfterConclusion n.received stopSource,
    fact stopSource "Das Verlangen betrifft gerade die gesetzlich geschuldete Sicherheit" n.properDemandForThisSecurity,
    fact stopSource "Die bestimmte Frist ist für die konkrete Sicherheitsleistung angemessen" n.periodReasonable,
    fact stopSource "Ausreichende Sicherheitsleistung blieb bis zum Ablauf der Frist nach belegter Aktenlage aus"
      n.noAdequateSecurityByExpiry,
    match n.firstAfterExpiry with
    | .found atTime => .all [
        dates n.received (.occurred atTime) earlier stopSource "Fristgrenze liegt nach Zugang des Sicherheitsverlangens",
        .check "Die rechtlich bestimmte Frist ist vollständig abgelaufen" (atTime.noLaterThan r.asOf)]
    | .unknown => gap stopSource "Rechtlich bestimmter erster Zeitpunkt nach Fristablauf ist bekannt"
    | .disputed => fact stopSource "Rechtliche Grenze der Nachfrist ist streitig" .disputed]

def SecurityDeadline.canSuspend (n : SecurityDeadline) (d : SecurityDemand) (g : Regime) (r : Review)
    (rightStillOperative : Evidence) : Guard := .all [
  n.unfulfilled d g r,
  fact stopSource "Für den geltend gemachten Zeitraum schließt eine nachträgliche Sicherheit oder ein anderer Umstand das Verweigerungsrecht nicht aus"
    rightStillOperative]

structure SecurityTermination where
  notice : Notice
  writing : Document
  demand : String
  missedRequest : String
  exercisesRightFromMissingSecurity : Evidence := .unknown
  rightNotLostAfterTheDeadline : Evidence := .unknown
  deriving Repr

def SecurityTermination.operative (t : SecurityTermination) (n : SecurityDeadline) (d : SecurityDemand)
    (g : Regime) (r : Review) : Guard := .all [
  n.unfulfilled d g r,
  .check "Für diese ausgebliebene Sicherheitsleistung kündigt der Unternehmer dem Besteller"
    (t.notice.sender == r.ref.contractor && t.notice.recipient == r.ref.customer &&
     t.notice.key.part == .whole && t.demand == d.id && t.missedRequest == n.request),
  t.writing.forNotice t.notice g.basis r,
  (t.notice.effect r terminateSource).1,
  fact terminateSource "Der Werkvertrag bestand beim Zugang der Kündigung" t.notice.extentAliveOnReceipt,
  fact terminateSource "Die Kündigung übt für diese unterbliebene Sicherheit das gesetzliche Beendigungsrecht aus"
    t.exercisesRightFromMissingSecurity,
  fact terminateSource "Die Befugnis ist nach dem Fristablauf bis zum Kündigungszugang fortbestanden"
    t.rightNotLostAfterTheDeadline,
  match n.firstAfterExpiry.value?.bind Moment.tick?,(t.notice.receipt r terminateSource).2 with
  | some expiry,some access => .check "Die Kündigung ging erst nach Ablauf der maßgeblichen Frist zu" (expiry ≤ access)
  | _,_ => gap terminateSource "Die Fristgrenze ist dem Zugang der Kündigung zeitlich zugeordnet"]

structure SecuritySettlement where
  price : FeeSplit
  credits : CalculationHistory
  deriving Repr

def SecuritySettlement.basis (p : SecuritySettlement) (t : SecurityTermination) (n : SecurityDeadline)
    (d : SecurityDemand) (g : Regime) (r : Review) : Guard := .all [
  t.operative n d g r,p.price.priced t.notice r wagesSource]

def SecuritySettlement.itemizedAmount (p : SecuritySettlement) (t : SecurityTermination) (n : SecurityDeadline)
    (d : SecurityDemand) (g : Regime) (r : Review) : Option Nat := do
  if !(p.basis t n d g r).established then none else
    let parts ← p.price.prices.value?
    match p.credits with
    | .documented c =>
      let amount ← c.total p.price
      some (parts.rendered + (parts.outstanding - amount))
    | _ => none

def SecuritySettlement.counterproof (p : SecuritySettlement) : Guard :=
  let label := "Nachgewiesener Nettobetrag für die unvollendete Leistung weicht von fünf Prozent ab"
  match p.credits with
  | .noCounterproofAfterReview evidence => fact estimateSource label (absentEvidence evidence)
  | .documented proof =>
    match proof.total p.price,p.price.prices.value? with
    | some saved,some costs => .check label ((costs.outstanding - saved) * 100 != costs.outstanding * 5)
    | _,_ => gap estimateSource "Ein fehlender oder nicht zugeordneter Gegenbeleg lässt den Gegenbeweis offen"
  | .unknown => gap estimateSource label
  | .disputed => fact estimateSource label .disputed

def SecuritySettlement.presumed (p : SecuritySettlement) (t : SecurityTermination) (n : SecurityDeadline)
    (d : SecurityDemand) (g : Regime) (r : Review) : Guard :=
  .all [p.basis t n d g r,.deny p.counterproof]

def SecuritySettlement.presumedAmount (p : SecuritySettlement) (t : SecurityTermination) (n : SecurityDeadline)
    (d : SecurityDemand) (g : Regime) (r : Review) : Option (Nat × Nat) := do
  if !(p.presumed t n d g r).established then none else
    let parts ← p.price.prices.value?
    some (parts.rendered * 100 + parts.outstanding * 5,100)

end GermanLegalLean.BGB.ConstructionSecurityConsequences
