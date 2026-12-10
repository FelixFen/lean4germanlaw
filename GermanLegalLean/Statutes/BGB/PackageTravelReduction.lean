import GermanLegalLean.Statutes.BGB.PackageTravelReplacementServices
import GermanLegalLean.Statutes.BGB.PackageTravelPriceEvidence
import GermanLegalLean.Statutes.BGB.PackageTravelDefectNotification
import Std.Internal.Rat

namespace GermanLegalLean.BGB.PackageTravelReduction

open Std.Internal (Rat mkRat)
open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking)
open PackageTravelCure (DefectCase)
open PackageTravelDefectNotification (DefectRef)
open PackageTravelChangeOffers (QualityComparison Acceptance Offer)
open PackageTravelReplacementServices (ServiceComparison AlternativeOffer ReplacementDuty)
open Obligations (Datum)

abbrev reductionSource := "bgb.651m.1.1.price-reduced-for-duration-of-travel-defect"
abbrev comparisonSource := "bgb.651m.1.2.compare-values-at-contract-conclusion"
abbrev estimateSource := "bgb.651m.1.3.estimate-reduction-if-necessary"
abbrev refundSource := "bgb.651m.2.1.refund-payments-over-reduced-price"
abbrev useSource := "bgb.651m.2.2.corresponding-restitution-of-uses-under-section-346"
abbrev missedUseSource := "bgb.651m.2.2.corresponding-liability-for-missed-uses-under-section-347"

structure AffectedPeriod where
  contract : String
  id : String
  defect : DefectCase
  begins : Datum Tick
  exclusiveEnd : Datum Tick
  defectObservedAt : Datum Tick
  durationLegallyAttributedToThisDefect : Evidence := .unknown
  deriving Repr

def AffectedPeriod.established (p : AffectedPeriod) (b : Booking) (t : Trip) : Guard := .all [
  .check "Mangelzeitraum ist für diesen Reisevertrag eindeutig bezeichnet"
    (p.contract == b.contractId && !p.id.isEmpty),
  fact reductionSource "Die bezeichnete Zeitspanne wird in der maßgeblichen rechtlichen Dauer von dem konkreten Reisemangel beeinträchtigt"
    p.durationLegallyAttributedToThisDefect,
  p.begins.checked "Festgestellter Beginn des betroffenen Zeitraums" [reductionSource] fun start =>
    p.exclusiveEnd.checked "Exklusives Ende des bis zur Bewertung geprüften Zeitraums" [reductionSource] fun last => .all [
      .check "Zusammenhängender betrachteter Zeitraum liegt bis zur Bewertung" (start < last && last ≤ t.asOf),
      b.withConclusion t reductionSource (fun conclusion =>
        .check "Die geprüfte Dauer betrifft den bereits geschlossenen Reisevertrag" (conclusion.atTime ≤ start)),
      p.defectObservedAt.checked "Bezugspunkt des konkret bestätigten Reisemangels" [reductionSource] fun observed =>
        .all [.check "Der bestätigte Mangel liegt im geprüften Zeitraum" (start ≤ observed && observed < last),
          p.defect.established b {t with asOf := observed}]]]

inductive ValuationMethod where
  | directlyDetermined (valueComparisonSubstantiated : Evidence)
  | estimated (estimationLegallyNecessary : Evidence) (methodAndResultLegallyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

def ValuationMethod.acceptable : ValuationMethod → Guard
  | .directlyDetermined direct =>
    fact comparisonSource "Der Vergleichswert ist unmittelbar fachlich ermittelt und belegt" direct
  | .estimated necessary quality => .all [
    fact estimateSource "Der Vergleich ist für diese konkrete Minderung erforderlichenfalls zu schätzen" necessary,
    fact estimateSource "Methode und Ergebnis der Schätzung sind für die konkrete Minderung rechtlich bestätigt" quality]
  | .unknown => gap estimateSource "Unmittelbare Wertermittlung oder fachlich bestimmte notwendige Schätzung"
  | .disputed => fact estimateSource "Ermittlungs- oder Schätzgrundlage ist streitig" .disputed

structure ValueComparison where
  contract : String
  scope : String
  originalConclusionEvent : String
  originalConclusionTime : Datum Tick
  agreedPriceForThisScopeCents : Datum Nat
  withoutDefectValue : Datum Nat
  actualValue : Datum Nat
  comparedAtOriginalConclusionAndForSameScope : Evidence := .unknown
  pricePreciselyAllocatedToThisScopeAndDuration : Evidence := .unknown
  valuation : ValuationMethod
  offeredReplacementValued : Option String := none
  deriving Repr

def ValueComparison.verified (v : ValueComparison) (scope : String) (b : Booking) (t : Trip) : Guard := .all [
  .check "Preis und Vergleichswerte betreffen genau denselben Vertrag und Bewertungsumfang"
    (v.contract == b.contractId && v.scope == scope && !scope.isEmpty),
  fact comparisonSource "Der Preisanteil ist dem geprüften Leistungsumfang und der rechtlich maßgeblichen Dauer genau zugeordnet"
    v.pricePreciselyAllocatedToThisScopeAndDuration,
  fact comparisonSource "Beide Vergleichswerte gelten für exakt diesen Leistungsumfang und den Zeitpunkt des ursprünglichen Vertragsschlusses"
    v.comparedAtOriginalConclusionAndForSameScope,
  PackageTravelPriceEvidence.withinKnownTotal v.agreedPriceForThisScopeCents b t comparisonSource,
  b.withConclusion t comparisonSource (fun actual =>
    v.originalConclusionTime.checked "Zeitmarke, auf welche sich die angegebenen Werte beziehen" [comparisonSource] fun valuedAt =>
      if v.originalConclusionEvent == actual.name && valuedAt != actual.atTime then
        fact comparisonSource "Wertakte und Vertrag nennen für dasselbe Abschlussergebnis verschiedene Zeiten" .disputed
      else .check "Wertvergleich bezieht sich auf das zugeordnete Abschlussereignis und denselben Zeitpunkt"
        (v.originalConclusionEvent == actual.name && valuedAt == actual.atTime)),
  v.valuation.acceptable,
  v.agreedPriceForThisScopeCents.checked "Vereinbarter Preis für diesen Abschnitt in Cent" [comparisonSource] (fun _ => .top),
  v.withoutDefectValue.checked "Wert desselben Abschnitts in mangelfreiem Zustand" [comparisonSource] fun full =>
    .check "Wert der mangelfreien Leistung ist als Bezugsgröße positiv" (0 < full),
  v.actualValue.checked "Wirklicher Wert desselben Abschnitts" [comparisonSource] (fun _ => .top)]

def cents (amount : Nat) : Rat := mkRat (Int.ofNat amount) 1

def adjustedCents (agreed actual expected : Nat) : Rat :=
  mkRat (Int.ofNat (agreed * min actual expected)) expected

def ValueComparison.exactAdjustedCents (v : ValueComparison) (scope : String) (b : Booking) (t : Trip) : Option Rat := do
  if !(v.verified scope b t).established then none else
    let price ← v.agreedPriceForThisScopeCents.value?
    let actual ← v.actualValue.value?
    let expected ← v.withoutDefectValue.value?
    return adjustedCents price actual expected

def ValueComparison.forNewPackage (v : ValueComparison) (q : QualityComparison) (a : Acceptance)
    (o : Offer) (b : Booking) (s : PackageTravelChangeEvidence.Schedule) (t : Trip) : Option Rat :=
  let choice := match q.comparisonFor with
    | .changedTravel => none
    | .replacement id => some id
  if v.offeredReplacementValued == choice && (q.reductionUnder651m a o b s t).established then
    v.exactAdjustedCents q.proposal b t
  else none

def ValueComparison.forReplacementServices (v : ValueComparison) (q : ServiceComparison) (a : AlternativeOffer)
    (d : ReplacementDuty) (b : Booking) (t : Trip) : Option Rat :=
  if (q.reducedPriceOfferRequired a d b t).established then v.exactAdjustedCents q.offer b t else none

structure NoticeReview where
  period : String
  defect : DefectRef
  begins : Datum Tick
  exclusiveEnd : Datum Tick
  rightsExcludedUnder651oForThisExtent : Evidence := .unknown
  deriving Repr

def NoticeReview.rightsUsable (n : NoticeReview) (p : AffectedPeriod) (b : Booking) : Guard :=
  if n.period == p.id && n.defect == DefectRef.ofCase b p.defect then
    n.begins.checked "Beginn der für die Anzeigeprüfung betrachteten Mangelphase" [refundSource] fun checkedFrom =>
      n.exclusiveEnd.checked "Exklusives Ende der für die Anzeigeprüfung betrachteten Mangelphase" [refundSource] fun checkedThrough =>
        p.begins.checked "Anfang des geltend gemachten Mangelzeitraums" [reductionSource] fun start =>
          p.exclusiveEnd.checked "Exklusives Ende des geltend gemachten Mangelzeitraums" [reductionSource] fun ending =>
            if checkedFrom != start || checkedThrough != ending then
              fact refundSource "Trotz gleicher Kennung sind Anzeigeprüfung und Minderung verschiedenen Zeiträumen zugeordnet"
                .disputed
            else .deny (fact refundSource "§ 651o Abs. 2 Nr. 1 schließt die Geltendmachung für denselben Mangelanteil aus"
              n.rightsExcludedUnder651oForThisExtent)
  else gap refundSource "Prüfung nach § 651o muss Vertrag, Mangel, Reiseleistung, Bewertungsaspekt und Zeitraum gleichermaßen betreffen"

def AffectedPeriod.priceReduced (p : AffectedPeriod) (v : ValueComparison) (b : Booking) (t : Trip) : Guard :=
  .all [p.established b t,v.verified p.id b t,
    v.agreedPriceForThisScopeCents.checked "Es besteht ein vereinbarter Preisanteil" [reductionSource] fun price =>
      v.withoutDefectValue.checked "Bezugswert ohne diesen Mangel" [comparisonSource] fun expected =>
        v.actualValue.checked "Wirklicher Wert mit diesem Mangel" [comparisonSource] fun actual =>
          .check "Der gesicherte Mangelzeitraum hat einen positiven Preisanteil und einen Minderwert" (0 < price && actual < expected)]

def AffectedPeriod.usableReduction (p : AffectedPeriod) (v : ValueComparison) (n : NoticeReview)
    (b : Booking) (t : Trip) : Guard := .all [p.priceReduced v b t,n.rightsUsable p b]

structure PaymentReview where
  contract : String
  period : String
  totalPaidOnThisPortion : Datum Nat
  allocatedToThisPortionAndCompleteThroughReview : Evidence := .unknown
  deriving Repr

def PaymentReview.excessOwed (e : PaymentReview) (p : AffectedPeriod) (v : ValueComparison) (n : NoticeReview)
    (b : Booking) (t : Trip) : Guard := .all [
  p.usableReduction v n b t,
  .check "Zahlungskonto betrifft denselben Vertrag und gerade die geminderte Preisposition"
    (e.contract == b.contractId && e.period == p.id),
  fact refundSource "Der tatsächlich bereits gezahlte Betrag auf diese Position ist vollständig und überschneidungsfrei zugeordnet"
    e.allocatedToThisPortionAndCompleteThroughReview,
  e.totalPaidOnThisPortion.checked "Geleisteter Geldbetrag auf die geminderte Preisposition" [refundSource] fun paid =>
    match v.exactAdjustedCents p.id b t with
    | some owed => .check "Die Zahlungen übersteigen den geminderten Preis" (decide (owed < cents paid))
    | none => gap refundSource "Geminderter Preis ist für Prüfung des tatsächlich gezahlten Mehrbetrags ermittelt"]

def PaymentReview.refund (e : PaymentReview) (p : AffectedPeriod) (v : ValueComparison) (n : NoticeReview)
    (b : Booking) (t : Trip) : Option Rat := do
  if !(e.excessOwed p v n b t).established then none else
    let paid ← e.totalPaidOnThisPortion.value?
    let owed ← v.exactAdjustedCents p.id b t
    return cents paid - owed

structure ActualUses where
  contract : String
  period : String
  benefit : String
  obtainedByTheOrganiserFromThisOverpayment : Evidence := .unknown
  deriving Repr

def ActualUses.toSurrender (u : ActualUses) (e : PaymentReview) (p : AffectedPeriod) (v : ValueComparison)
    (n : NoticeReview) (b : Booking) (t : Trip) : Guard := .all [
  e.excessOwed p v n b t,
  .check "Nutzung ist dem zu erstattenden Mehrbetrag dieses Vertrags eindeutig zugeordnet"
    (u.contract == b.contractId && u.period == p.id && !u.benefit.isEmpty),
  fact useSource "Veranstalter hat genau diese Nutzung aus dem Mehrbetrag tatsächlich gezogen"
    u.obtainedByTheOrganiserFromThisOverpayment]

inductive UseCare where
  | properManagement (careRuleAppliesHere : Evidence)
  | careInOwnAffairs (legalPrivilegeCorrespondinglyApplies : Evidence)
  | unknown | disputed
  deriving Repr

def UseCare.established : UseCare → Guard
  | .properManagement applies =>
    fact missedUseSource "Die Regeln ordnungsmäßiger Wirtschaft bestimmen hier den geprüften Maßstab" applies
  | .careInOwnAffairs applies =>
    fact missedUseSource "Der besondere Sorgfaltsmaßstab aus § 347 Abs. 1 Satz 2 findet für diesen Nutzungsschuldner entsprechend Anwendung"
      applies
  | .unknown => gap missedUseSource "Maßgeblicher Sorgfaltsmaßstab der entsprechenden Anwendung von § 347 Abs. 1"
  | .disputed => fact missedUseSource "Sorgfaltsmaßstab der entsprechenden Anwendung ist streitig" .disputed

structure MissedUses where
  contract : String
  period : String
  benefit : String
  legallyPossibleToObtain : Evidence := .unknown
  notObtainedInViolationOfApplicableCare : Evidence := .unknown
  care : UseCare
  replacementValueCents : Datum Nat
  deriving Repr

def MissedUses.compensationOwed (u : MissedUses) (e : PaymentReview) (p : AffectedPeriod) (v : ValueComparison)
    (n : NoticeReview) (b : Booking) (t : Trip) : Guard := .all [
  e.excessOwed p v n b t,
  .check "Unterlassene Nutzung gehört zum erstattungspflichtigen Mehrbetrag genau dieses Vertrags"
    (u.contract == b.contractId && u.period == p.id && !u.benefit.isEmpty),
  u.care.established,
  fact missedUseSource "Genau diese Nutzung wäre für den Veranstalter möglich gewesen" u.legallyPossibleToObtain,
  fact missedUseSource "Der Veranstalter zog die Nutzung pflichtwidrig nicht" u.notObtainedInViolationOfApplicableCare]

def MissedUses.valued (u : MissedUses) (e : PaymentReview) (p : AffectedPeriod) (v : ValueComparison)
    (n : NoticeReview) (b : Booking) (t : Trip) : Guard := .all [
  u.compensationOwed e p v n b t,
  u.replacementValueCents.checked "Rechtlich bestimmter Wertersatz für genau diese unterlassene Nutzung" [missedUseSource]
    (fun amount => .check "Der rechtlich ermittelte Wertersatz ist positiv" (0 < amount))]

end GermanLegalLean.BGB.PackageTravelReduction
