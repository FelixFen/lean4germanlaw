import GermanLegalLean.Statutes.BGB.PackageTravelDefects
import GermanLegalLean.Statutes.BGB.Limitation

namespace GermanLegalLean.BGB.PackageTravelLimitation

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking)
open PackageTravelDefects (Assessment)
open Obligations (Datum)
open Deadlines (Date Holidays Purpose Result)

abbrev durationSource := "bgb.651j.1.two-year-limitation-for-section-651i-three-claims"
abbrev startSource := "bgb.651j.2.period-starts-with-contractually-scheduled-end-of-package"

inductive ClaimKind where
  | cure
  | reimbursementForSelfRemedy
  | replacementServices
  | necessaryAccommodationCosts
  | reimbursementAfterPriceReduction
  | damages
  | wastedExpenses
  | powerToTerminate
  | reductionByOperationOfLaw
  | claimRelatedToTermination (fallsUnderTheSpecialReference : Evidence)
  | other | unknown | disputed
  deriving Repr

def ClaimKind.relevant : ClaimKind → Guard
  | .cure | .reimbursementForSelfRemedy | .replacementServices | .necessaryAccommodationCosts
  | .reimbursementAfterPriceReduction | .damages | .wastedExpenses =>
    fact durationSource "Es handelt sich um einen Anspruch aus einer in § 651i Abs. 3 bezeichneten Mängelregelung" .yes
  | .powerToTerminate | .reductionByOperationOfLaw =>
    fact durationSource "Die geprüfte Frage betrifft ein verjährbares Leistungs- oder Unterlassungsrecht nach § 194 Abs. 1" .no
  | .claimRelatedToTermination scope =>
    fact durationSource "Der konkret bezeichnete Leistungsanspruch aus einer Kündigung fällt rechtlich unter die besondere Verweisung" scope
  | .other => fact durationSource "Anspruch fällt unter die besondere Bezugnahme auf § 651i Abs. 3" .no
  | .unknown => gap durationSource "Der Anspruch und seine gesetzliche Zuordnung sind bestimmt"
  | .disputed => fact durationSource "Rechtliche Zuordnung des Anspruchs zur Sonderverjährung ist streitig" .disputed

structure Claim where
  contract : String
  id : String
  defect : Assessment
  kind : ClaimKind
  actuallyArisesForThisDefect : Evidence := .unknown
  deriving Repr

def Claim.specialPeriodApplies (c : Claim) (b : Booking) (t : Trip) : Guard := .all [
  .check "Geprüfter Anspruch ist bestimmt und demselben Pauschalreisevertrag zugeordnet"
    (!c.id.isEmpty && c.contract == b.contractId),
  c.defect.isDefective b t,c.kind.relevant,
  fact durationSource "Der Anspruch aus der bezeichneten Folgevorschrift ist wegen dieses Mangels rechtlich entstanden"
    c.actuallyArisesForThisDefect]

def durationYears : Nat := 2

inductive StartReading where
  | endDayExcluded
  | endDayCountedFromStart
  | openBasis
  deriving Repr

structure Calendar where
  contract : String
  scheduledFinalDay : Datum Date
  dateIsEndAgreedForThisContract : Evidence := .unknown
  dayOfAssessment : Datum Date
  assessmentDayLegallyMappedToReferenceTime : Evidence := .unknown
  startReading : StartReading := .openBasis
  workingDayTreatment : Purpose := .unknown
  holidays : Holidays := []
  deriving Repr

def Calendar.bound (c : Calendar) (b : Booking) : Guard := .all [
  .check "Fristenakte gehört zu demselben Vertrag" (c.contract == b.contractId),
  fact startSource "Der bezeichnete Kalendertag ist das vertraglich geschuldete Reiseende"
    c.dateIsEndAgreedForThisContract]

def Calendar.withAssessmentDay (c : Calendar) (evaluate : Date → Guard) : Guard := .all [
  fact startSource "Bewertungstag entspricht dem rechtlichen Kalendertag des Bewertungszeitpunkts"
    c.assessmentDayLegallyMappedToReferenceTime,
  c.dayOfAssessment.checked "Rechtlicher Bezugstag der Verjährungsprüfung" [startSource] evaluate]

def Calendar.deadline (c : Calendar) (last : Date) (basis : Deadlines.StartBasis) : Result :=
  Deadlines.evaluate .statute (.period last basis (.years durationYears) c.workingDayTreatment) c.holidays

def Calendar.regularFirstDayAfter (c : Calendar) (last : Date) : Option Date :=
  match c.startReading with
  | .endDayExcluded => (c.deadline last .event).firstAfter?
  | .endDayCountedFromStart => (c.deadline last .dayStart).firstAfter?
  | .openBasis =>
    match (c.deadline last .event).firstAfter?,(c.deadline last .dayStart).firstAfter? with
    | some later,some earlier => if later = earlier then some later else none
    | _,_ => none

def Calendar.startDayIdentified (c : Calendar) (b : Booking) : Guard := .all [
  c.bound b,
  c.scheduledFinalDay.checked "Vertragliches Reiseende ist als Ausgangstag der Sonderfrist bestimmt" [startSource]
    (fun _ => .top)]

private def reached (asOf boundary : Date) : Bool := compare asOf boundary != .lt

def Calendar.regularElapsed (c : Calendar) (b : Booking) : Guard := .all [
  c.startDayIdentified b,
  c.scheduledFinalDay.checked "Vertraglicher Rückreisetag oder vereinbarter letzter Tag" [startSource] fun last =>
    c.withAssessmentDay fun asOf =>
      match c.regularFirstDayAfter last with
      | some boundary => .check "Die gesetzliche Zweijahresfrist ist mit der rechtlich bestimmten Tagesgrenze abgelaufen"
          (reached asOf boundary)
      | none =>
        match c.startReading,(c.deadline last .event).firstAfter?,(c.deadline last .dayStart).firstAfter? with
        | .openBasis,some ifExcluded,some ifCounted =>
          if reached asOf ifExcluded == reached asOf ifCounted then
            .check "Der Ablaufstatus ist unter beiden Berechnungsannahmen zum Anfangstag derselbe"
              (reached asOf ifExcluded)
          else .atom ⟨"Tagesgrenze liegt zwischen den Berechnungen nach § 187 Abs. 1 und Abs. 2. Der Rechtsbefund ist offen.",
              .unknown,.interpretation,[startSource,Deadlines.eventSource,Deadlines.dayStartSource]⟩
        | _,_,_ => gap startSource "Rechtlicher Beginn und gegebenenfalls Werktagsverschiebung der Zweijahresfrist sind bestimmt"]

inductive Adjustments where
  | regularEndUnchanged (noRelevantSuspensionRestartOrOtherChange : Evidence)
  | assessedModifiedBoundary (exclusivelyAfter : Datum Date) (legallyDeterminedForClaim : Evidence)
  | unknown | disputed
  deriving Repr

def Claim.elapsed (r : Claim) (c : Calendar) (a : Adjustments) (b : Booking) (t : Trip) : Guard := .all [
  r.specialPeriodApplies b t,c.startDayIdentified b,
  match a with
  | .regularEndUnchanged closed => .all [
      fact durationSource "Gesondert geprüft sind Hemmung, Neubeginn, Übergangsrecht und sonstige Änderung der konkreten Frist" closed,
      c.regularElapsed b]
  | .assessedModifiedBoundary boundary determined => .all [
      fact durationSource "Die abweichende Ablaufgrenze ist für genau diesen Anspruch rechtlich festgestellt" determined,
      c.withAssessmentDay fun asOf =>
        boundary.checked "Rechtlich bestimmte exklusive Ablaufgrenze" [durationSource] fun adjusted =>
          c.scheduledFinalDay.checked "Ausgangstag der gesetzlichen Zweijahresfrist" [startSource] fun last =>
            if reached last adjusted then fact durationSource "Die modifizierte Ablaufgrenze liegt spätestens beim vertraglichen Ausgangstag"
              .disputed
            else .check "Die modifizierte Frist ist abgelaufen" (reached asOf adjusted)]
  | .unknown => gap durationSource "Mögliche Änderungen der Frist und ihr Umfang für diesen Anspruch sind geprüft"
  | .disputed => fact durationSource "Auswirkung friständernder Ereignisse ist streitig" .disputed]

end GermanLegalLean.BGB.PackageTravelLimitation
