import GermanLegalLean.Statutes.BGB.PackageTravelReplacementServices
import GermanLegalLean.Statutes.BGB.PackageTravelPriceEvidence

namespace GermanLegalLean.BGB.PackageTravelTermination

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking)
open PackageTravelCure (DefectCase SelfCureRoute RemainingDefect TravellerCommunication)
open PackageTravelReplacementServices (ReplacementDuty FollowOnRoute)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev rightSource := "bgb.651l.1.1.traveller-may-terminate-for-substantial-defect"
abbrev periodSource := "bgb.651l.1.2.reasonable-period-expires-without-remedy"
abbrev noPeriodSource := "bgb.651l.1.2.section-651k-two-second-sentence-applies"
abbrev retainedSource := "bgb.651l.2.1.price-remains-for-rendered-and-required-final-services"
abbrev reservedSource := "bgb.651l.2.1.reduction-damages-and-wasted-expenses-unaffected"
abbrev lostSource := "bgb.651l.2.2.price-lost-for-services-no-longer-to-be-rendered"
abbrev refundSource := "bgb.651l.2.2.refund-amounts-paid-for-discontinued-services"
abbrev measuresSource := "bgb.651l.3.1.organiser-must-do-what-ending-the-trip-requires"
abbrev returnSource := "bgb.651l.3.1.organiser-arranges-prompt-return-after-included-transport"
abbrev equivalentSource := "bgb.651l.3.1.means-of-return-must-be-equivalent"
abbrev additionalSource := "bgb.651l.3.2.organiser-bears-additional-return-expense"
abbrev substituteSource := "bgb.651k.3.4.section-651l-two-and-three-without-a-termination-declaration"

structure Termination where
  defect : DefectCase
  deadlineProcedure : SelfCureRoute
  unresolved : RemainingDefect
  communication : TravellerCommunication
  substantialImpairmentOfThePackage : Evidence := .unknown
  declaresTerminationOfThisTrip : Evidence := .unknown
  prematureIssueEffectiveOnLaterReceipt : Evidence := .unknown
  deriving Repr

def Termination.withEffect (z : Termination) (b : Booking) (t : Trip) (check : Tick → Guard) : Guard := .all [
  fact rightSource "Der Reisemangel beeinträchtigt die Pauschalreise erheblich" z.substantialImpairmentOfThePackage,
  fact rightSource "Der Reisende erklärt die Kündigung gerade dieses Pauschalreisevertrags" z.declaresTerminationOfThisTrip,
  z.communication.withReceipt b t rightSource fun when => .all [
    z.defect.established b {t with asOf := when},
    z.unresolved.atTime z.defect b when,
    z.deadlineProcedure.qualifies z.defect b t when,
    .any [z.deadlineProcedure.qualifies z.defect b t z.communication.act.issued.atTime,
      fact periodSource "Eine früher abgegebene Erklärung kann aufgrund eines gesondert bestätigten Rechtsbefunds bei späterem Zugang wirksam werden"
        z.prematureIssueEffectiveOnLaterReceipt],
    check when]]

def Termination.operative (z : Termination) (b : Booking) (t : Trip) : Guard :=
  z.withEffect b t (fun _ => .top)

inductive Closeout where
  | terminated (termination : Termination)
  | replacementWithoutTermination (route : FollowOnRoute) (duty : ReplacementDuty)
  deriving Repr

def Closeout.reference : Closeout → String
  | .terminated z => z.communication.act.issued.name
  | .replacementWithoutTermination .unknown duty => duty.defect.id
  | .replacementWithoutTermination .disputed duty => duty.defect.id
  | .replacementWithoutTermination (.entitledRefusal r ..) _ => r.notice.act.issued.name
  | .replacementWithoutTermination (.impossibleOffer i) _ => i.defect

def Closeout.withEffect (c : Closeout) (b : Booking) (t : Trip) (test : Tick → Guard) : Guard :=
  match c with
  | .terminated z => z.withEffect b t test
  | .replacementWithoutTermination route duty => .all [
    route.section651lTwoAndThree duty b t,
    match route with
    | .entitledRefusal r .. => r.notice.withReceipt b t substituteSource test
    | .impossibleOffer i => i.identifiedAt.checked "Maßgebliche Feststellung der Unmöglichkeit von Ersatzleistungen"
        [substituteSource] test
    | .unknown => gap substituteSource "Zeitpunkt, an dem § 651l Absätze 2 und 3 entsprechend eingreifen"
    | .disputed => fact substituteSource "Zeitpunkt des Beginns der Abwicklungsfolgen ist streitig" .disputed]

def Closeout.effective (c : Closeout) (b : Booking) (t : Trip) : Guard :=
  c.withEffect b t (fun _ => .top)

structure FinishingMeasure where
  contract : String
  closeout : String
  id : String
  necessaryToBringTheTripToAnEnd : Evidence := .unknown
  deriving Repr

def FinishingMeasure.owed (m : FinishingMeasure) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  c.effective b t,
  .check "Abschlussmaßnahme, Reisevertrag und Abwicklungsvorgang bezeichnen denselben Fall"
    (m.contract == b.contractId && m.closeout == c.reference && !m.id.isEmpty),
  fact measuresSource "Die Maßnahme ist infolge der Beendigung des Reisevertrags notwendig" m.necessaryToBringTheTripToAnEnd]

inductive ServiceDisposition where
  | alreadyRendered (event : Occurrence) (actualPerformanceOfThisPortion : Evidence)
  | neededForFinishing (measure : FinishingMeasure)
  | discontinued (confirmedNoLongerToBeProvidedBecauseOfCloseout : Evidence)
  | unknown | disputed
  deriving Repr

structure PricePortion where
  contract : String
  closeout : String
  id : String
  allocatedPriceCents : Datum Nat
  originallyPaidCents : Datum Nat
  bindingAllocationOfThisPartOfTheAgreedPrice : Evidence := .unknown
  completeAllocatedPaymentsForThisPart : Evidence := .unknown
  disposition : ServiceDisposition
  deriving Repr

def PricePortion.assigned (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) (source : String) : Guard := .all [
  c.effective b t,
  .check "Preisposition und Vertragsbeendigung gehören genau zu diesem Pauschalreisevertrag"
    (p.contract == b.contractId && p.closeout == c.reference && !p.id.isEmpty),
  fact source "Die Teilposition ist verbindlich und ohne Doppelzählung dem vereinbarten Reisepreis zugeordnet"
    p.bindingAllocationOfThisPartOfTheAgreedPrice,
  PackageTravelPriceEvidence.withinKnownTotal p.allocatedPriceCents b t source]

def PricePortion.remainsOwed (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  p.assigned c b t retainedSource,
  match p.disposition with
  | .alreadyRendered occurred assigned => .all [
    fact retainedSource "Erbrachte Leistung ist als tatsächliche Leistung gerade dieser Preisposition belegt" assigned,
    occurred.observed t.asOf "Die zugeordnete Reiseleistung wurde erbracht" [retainedSource],
    c.withEffect b t (fun when => .check "Erbrachte Leistung liegt bei oder vor dem maßgeblichen Abwicklungsvorgang"
      (!occurred.name.isEmpty && occurred.atTime ≤ when))]
  | .neededForFinishing measure => measure.owed c b t
  | .discontinued confirmed => fact retainedSource "Die Reiseleistung ist weiter zu erbringen oder bereits erbracht"
      (absentEvidence confirmed)
  | .unknown => gap retainedSource "Erbrachte, für die Beendigung erforderliche oder entfallene Leistung"
  | .disputed => fact retainedSource "Tatsächliche und rechtliche Leistungszuordnung ist streitig" .disputed]

def PricePortion.reductionAndDamageRightsPreserved (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) : Guard :=
  p.remainsOwed c b t

def PricePortion.priceLost (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  p.assigned c b t lostSource,
  match p.disposition with
  | .discontinued confirmed => fact lostSource "Diese Reiseleistung ist wegen der Vertragsbeendigung nicht mehr zu erbringen" confirmed
  | .alreadyRendered .. | .neededForFinishing _ =>
    if (p.remainsOwed c b t).established then
      fact lostSource "Die nachweislich erbrachte oder zur Beendigung erforderliche Leistung entfällt" .no
    else gap lostSource "Verbleib oder Entfallen dieser nicht als erbracht oder erforderlich bestätigten Leistung"
  | .unknown => gap lostSource "Beleg, dass gerade diese Reiseleistung nicht mehr zu erbringen ist"
  | .disputed => fact lostSource "Entfall dieser Reiseleistung ist streitig" .disputed]

def PricePortion.refundOwed (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  p.priceLost c b t,
  fact refundSource "Sämtliche zugeordnete Zahlungen auf genau diese Preisposition bis zur Bewertung sind bestimmt"
    p.completeAllocatedPaymentsForThisPart,
  p.originallyPaidCents.checked "Vorab auf diese entfallene Leistung gezahlter Centbetrag" [refundSource] fun paid =>
    p.allocatedPriceCents.checked "Vereinbarter Preisanteil der entfallenen Leistung" [lostSource] fun price =>
      if price < paid then fact refundSource "Auf genau diese Preisposition gebuchte Zahlungen überschreiten ihren vereinbarten Umfang" .disputed
      else .check "Auf die entfallene Leistung wurde ein positiver Betrag gezahlt" (0 < paid)]

def PricePortion.refundCents (p : PricePortion) (c : Closeout) (b : Booking) (t : Trip) : Option Nat :=
  if (p.refundOwed c b t).established then p.originallyPaidCents.value? else none

structure ReturnArrangements where
  measure : FinishingMeasure
  traveller : String
  transportOfThisPersonIncludedInTheContract : Evidence := .unknown
  arranged : Datum Occurrence
  arrangedWithoutUndueDelay : Evidence := .unknown
  meansEquivalentToWhatWasAgreed : Evidence := .unknown
  identifiedMeansForThisArrangement : Datum String := .unknown
  deriving Repr

def ReturnArrangements.owed (r : ReturnArrangements) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  r.measure.owed c b t,
  .check "Die Heimreise betrifft den Reisenden dieses Pauschalreisevertrags" (r.traveller == t.traveller),
  fact returnSource "Der Vertrag umfasste die Beförderung genau dieses Reisenden" r.transportOfThisPersonIncludedInTheContract]

def ReturnArrangements.implemented (r : ReturnArrangements) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  r.owed c b t,
  r.arranged.checked "Für dieselbe Rückbeförderung ist eine konkrete Maßnahme belegt" [returnSource] fun pursued => .all [
    pursued.observed t.asOf "Der Veranstalter hat die Rückbeförderung veranlasst" [returnSource],
    c.withEffect b t fun when =>
      .check "Die selbständige Abschlussmaßnahme wird beim oder nach dem Abwicklungsvorgang getroffen"
        (!pursued.name.isEmpty && pursued.name != c.reference && when ≤ pursued.atTime)]]

def ReturnArrangements.prompt (r : ReturnArrangements) (c : Closeout) (b : Booking) (t : Trip) : Guard := .all [
  r.implemented c b t,
  fact returnSource "Die nach der Vertragsbeendigung notwendige Rückbeförderung wurde rechtlich unverzüglich veranlasst"
    r.arrangedWithoutUndueDelay]

def ReturnArrangements.equivalent (r : ReturnArrangements) (c : Closeout) (b : Booking) (t : Trip) : Guard :=
  .all [r.implemented c b t,
    r.identifiedMeansForThisArrangement.checked "Beförderungsmittel für genau diese Rückbeförderung" [equivalentSource]
      (fun description => .check "Das Mittel der konkret veranlassten Rückbeförderung ist bezeichnet" !description.isEmpty),
    fact equivalentSource "Das eingesetzte Beförderungsmittel ist dem ursprünglich vereinbarten gleichwertig"
      r.meansEquivalentToWhatWasAgreed]

structure AdditionalReturnCost where
  contract : String
  closeout : String
  measure : String
  item : String
  actualExtraCents : Datum Nat
  incurredDueToTheNecessaryReturnOfThisTraveller : Evidence := .unknown
  deriving Repr

def AdditionalReturnCost.organiserBears (p : AdditionalReturnCost) (r : ReturnArrangements) (c : Closeout)
    (b : Booking) (t : Trip) : Guard := .all [
  r.owed c b t,
  .check "Die Mehrkosten sind der konkret zugewiesenen Rückbeförderung und Abwicklung zugeordnet"
    (p.contract == b.contractId && p.closeout == c.reference && p.measure == r.measure.id && !p.item.isEmpty),
  fact additionalSource "Gerade die notwendige Rückbeförderung dieses Reisenden hat die Mehrkosten verursacht"
    p.incurredDueToTheNecessaryReturnOfThisTraveller,
  p.actualExtraCents.checked "Tatsächlich entstandene Mehrkosten der Rückbeförderung in Cent" [additionalSource] fun cents =>
    .check "Die Mehrkostenposition ist positiv" (0 < cents)]

end GermanLegalLean.BGB.PackageTravelTermination
