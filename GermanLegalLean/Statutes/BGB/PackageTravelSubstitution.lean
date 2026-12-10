import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelSubstitution

open PackageTravelContracts (Trip fact gap)
open LinkedOnlineTravel (PackageBasis)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PackageTravelInformationContents (DurableDelivery)
open PackageTravelChangeEvidence (Booking LinkedTerms orderedAfter)

abbrev declarationSource := "bgb.651e.1.1.traveller-can-declare-substitution-before-travel-on-durable-medium"
abbrev sevenDaySource := "bgb.651e.1.2.receipt-at-least-seven-days-before-travel-always-timely"
abbrev objectionSource := "bgb.651e.2.1.organiser-may-object-if-substitute-misses-travel-requirements"
abbrev jointPriceSource := "bgb.651e.3.1.joint-liability-for-the-travel-price"
abbrev jointCostsSource := "bgb.651e.3.1.joint-liability-for-additional-substitution-costs"
abbrev recoverySource := "bgb.651e.3.2.only-reasonable-and-actually-incurred-costs-recoverable"
abbrev proofSource := "bgb.651e.4.1.organiser-must-provide-evidence-of-additional-costs"

structure TravelSchedule where
  contract : String
  begins : Datum Tick
  sevenDaySafeBoundary : Datum Tick
  deadlineIsLegallyCalculatedForThisTrip : Evidence := .unknown
  deriving Repr

def TravelSchedule.beforeStart (s : TravelSchedule) (b : PackageBasis) (atTime : Tick) : Guard := .all [
  .check "Reisebeginn ist demselben Vertrag zugeordnet" (s.contract == b.contractId),
  s.begins.checked "Vertraglicher Reisebeginn ist festgestellt" [declarationSource] fun start =>
    .check "Erklärung geht vor Reisebeginn zu" (atTime < start)]

def TravelSchedule.withinSafeBoundary (s : TravelSchedule) (b : PackageBasis) (atTime : Tick) : Guard := .all [
  s.beforeStart b atTime,
  fact sevenDaySource "Der Siebentage-Stichtag wurde für genau diesen Reisebeginn rechtlich ermittelt"
    s.deadlineIsLegallyCalculatedForThisTrip,
  s.sevenDaySafeBoundary.checked "Letzter stets rechtzeitiger Zugang nach der Siebentageregel" [sevenDaySource]
    fun boundary => s.begins.checked "Der für die Frist maßgebliche Reisebeginn" [sevenDaySource] fun start =>
      if !(boundary < start) then
        fact sevenDaySource "Der Siebentage-Stichtag widerspricht dem zugeordneten Reisebeginn" .disputed
      else .check "Der Zugang erfolgt spätestens zum bestätigten Siebentage-Stichtag" (atTime ≤ boundary)]

structure Declaration where
  contract : String
  originalTraveller : String
  substitute : String
  recipient : String
  issued : Occurrence
  access : Option Access
  medium : DurableDelivery
  declaresEntryInRightsAndObligationsOfThisContract : Evidence := .unknown
  issuedByTheTravellerOrLegallyAttributed : Evidence := .unknown
  participantAcceptanceOtherwiseLegallyEffective : Evidence := .unknown
  legallyReasonableIfUnderSevenDays : Evidence := .unknown
  issuedAfterConclusionAtEqualMark : Evidence := .unknown
  linkedTerms : LinkedTerms := {}
  deriving Repr

def Declaration.receipt (d : Declaration) (b : PackageBasis) (t : Trip) : Guard × Option Tick :=
  let (accessed,time) := Access.recorded d.access d.issued.name d.recipient t.asOf declarationSource
  let stamp := match d.access with
    | some (.assessed external) =>
      if external.declaration == d.issued.name && external.addressee == d.recipient then some external.stamp else none
    | some (.fromReceipt original) => original.toStamp? d.issued.name d.recipient
    | none => none
  let delivery := match stamp with
    | some legal =>
      if legal.madeAt != d.issued.atTime then
        fact declarationSource "Konkret zugeordneter Zugangsbeleg und Abgabezeit sind widersprüchlich" .disputed
      else .top
    | none => .top
  let bound := Guard.all [
    (Booking.mk b d.linkedTerms).withConclusion t declarationSource (fun concluded =>
      orderedAfter declarationSource "Die Übertragung des konkreten Vertrags wird nach dessen Abschluss erklärt"
        concluded d.issued d.issuedAfterConclusionAtEqualMark),
    .check "Eindeutige Erklärung bezeichnet denselben Vertrag, Veranstalter, Reisenden und einen anderen Reisenden"
      (d.contract == b.contractId && d.originalTraveller == t.traveller && d.recipient == b.organiser &&
        !d.issued.name.isEmpty && !d.substitute.isEmpty && d.substitute != d.originalTraveller && d.substitute != d.recipient),
    d.issued.observed t.asOf "Die konkrete Übertragungserklärung ist abgegeben" [declarationSource],
    d.medium.medium declarationSource,accessed,delivery,
    fact declarationSource "Die Erklärung ist dem ursprünglichen Reisenden selbst oder rechtlich zugerechnet"
      d.issuedByTheTravellerOrLegallyAttributed,
    fact declarationSource "Die Erklärung zielt gerade auf einen Eintritt in die Rechte und Pflichten aus diesem Vertrag"
      d.declaresEntryInRightsAndObligationsOfThisContract]
  (bound,if bound.established then time else none)

def Declaration.alwaysTimely (d : Declaration) (b : PackageBasis) (s : TravelSchedule) (t : Trip) : Guard :=
  let (bound,accessAt) := d.receipt b t
  .all [bound,match accessAt with
    | some received => s.withinSafeBoundary b received
    | none => gap sevenDaySource "Zugang der bezeichneten Erklärung ist im Verhältnis zur Frist bestimmt"]

def Declaration.timely (d : Declaration) (b : PackageBasis) (s : TravelSchedule) (t : Trip) : Guard :=
  let (bound,accessAt) := d.receipt b t
  .all [bound,match accessAt with
    | some received => .all [s.beforeStart b received,.any [
      s.withinSafeBoundary b received,
      fact declarationSource "Die Erklärung wahrt nach rechtlicher Beurteilung die angemessene Frist vor Reisebeginn"
        d.legallyReasonableIfUnderSevenDays]]
    | none => gap declarationSource "Zugang vor der Reise und angemessene Frist sind zeitlich zugeordnet"]

structure Requirements where
  contract : String
  traveller : String
  meetsContractualRequirements : Evidence := .unknown
  deriving Repr

def Requirements.groundForObjection (r : Requirements) (b : PackageBasis) (d : Declaration) (t : Trip) : Guard := .all [
  b.applies t,
  .check "Die vertraglichen Reiseerfordernisse werden für genau diesen eintrittswilligen Dritten geprüft"
    (r.contract == b.contractId && r.contract == d.contract && r.traveller == d.substitute),
  .deny (fact objectionSource "Der Dritte erfüllt die vertraglichen Reiseerfordernisse"
    r.meetsContractualRequirements)]

structure Objection where
  contract : String
  sender : String
  originalTraveller : String
  substitute : String
  respondsTo : String
  communicated : Occurrence
  effectiveForThisEntry : Evidence := .unknown
  deriving Repr

def Objection.operative (o : Objection) (r : Requirements) (b : PackageBasis) (d : Declaration) (t : Trip)
    (relevantAt : Tick) : Guard := .all [
  r.groundForObjection b d t,
  .check "Widerspruch stammt vom Veranstalter und betrifft genau diesen Eintrittsvorgang"
    (o.contract == d.contract && !o.communicated.name.isEmpty && o.respondsTo == d.issued.name &&
      o.communicated.name != d.issued.name && o.sender == b.organiser &&
      o.originalTraveller == d.originalTraveller && o.substitute == d.substitute),
  o.communicated.observed t.asOf "Rechtlich zugeordneter Widerspruch wurde erklärt" [objectionSource],
  .check "Widerspruch ist spätestens zum rechtlich maßgeblichen Zeitpunkt festgestellt"
    (o.communicated.atTime ≤ relevantAt),
  fact objectionSource "Der Widerspruch ist für diese Übertragung formell und materiell wirksam" o.effectiveForThisEntry]

inductive ObjectionFile where
  | recorded (statement : Objection) (otherObjectionsExcluded : Evidence)
  | absentAfterReview (completeThroughRelevantTime : Evidence)
  | unknown | disputed
  deriving Repr

def ObjectionFile.blocks (o : ObjectionFile) (r : Requirements) (b : PackageBasis) (d : Declaration) (t : Trip)
    (relevantAt : Tick) : Guard := .all [r.groundForObjection b d t,
  match o with
  | .recorded statement otherExcluded => .any [
    statement.operative r b d t relevantAt,
    fact objectionSource "Ein weiterer wirksamer Widerspruch liegt vor" (absentEvidence otherExcluded)]
  | .absentAfterReview closed =>
    fact objectionSource "Ein wirksamer Widerspruch wurde im vollständigen Vorgang festgestellt" (absentEvidence closed)
  | .unknown => gap objectionSource "Widerspruch und Wirksamkeit für diese Übertragung sind festgestellt"
  | .disputed => fact objectionSource "Wirksamer Widerspruch ist streitig" .disputed]

structure Entry where
  declaration : Declaration
  schedule : TravelSchedule
  requirements : Requirements
  objections : ObjectionFile
  relevantAt : Datum Tick
  legallyDeterminedEntryReviewTime : Evidence := .unknown
  deriving Repr

def Entry.operative (e : Entry) (b : PackageBasis) (t : Trip) : Guard := .all [
  e.declaration.timely b e.schedule t,
  fact declarationSource "Sonstige notwendige Teilnahme des Eintretenden ist rechtlich wirksam festgestellt"
    e.declaration.participantAcceptanceOtherwiseLegallyEffective,
  fact objectionSource "Dieser Zeitpunkt ist für den Eintritt und die Wirkung eines Widerspruchs rechtlich bestimmt"
    e.legallyDeterminedEntryReviewTime,
  e.relevantAt.checked "Der rechtlich bestimmte Prüfzeitpunkt für den Eintritt" [objectionSource] fun atTime =>
    .all [
      (match (e.declaration.receipt b t).2 with
       | some access => .check "Übergangsprüfung liegt bei oder nach Zugang und bis zur Bewertung"
           (access ≤ atTime && atTime ≤ t.asOf)
       | none => gap declarationSource "Erklärungszugang ist dem Zeitpunkt der Übergangsprüfung zugeordnet"),
      .deny (e.objections.blocks e.requirements b e.declaration t atTime)]]

def Entry.jointlyLiableForPrice (e : Entry) (b : PackageBasis) (t : Trip) : Guard := e.operative b t

structure SubstitutionCost where
  contract : String
  declaration : String
  id : String
  incurred : Occurrence
  actualCents : Datum Nat
  legallyReasonableCents : Datum Nat
  specificallyCausedByEntry : Evidence := .unknown
  factuallyIncurredByOrganiser : Evidence := .unknown
  deriving Repr

def SubstitutionCost.attributed (c : SubstitutionCost) (e : Entry) (b : PackageBasis) (t : Trip) : Guard := .all [
  e.operative b t,
  .check "Mehrkostenposition ist demselben Vertrag und Eintrittsvorgang zugeordnet"
    (c.contract == b.contractId && c.declaration == e.declaration.issued.name && !c.id.isEmpty &&
      !c.incurred.name.isEmpty),
  c.incurred.observed t.asOf "Aufwand des Reiseveranstalters ist entstanden" [jointCostsSource],
  fact jointCostsSource "Diese zusätzlichen Kosten sind gerade durch den Eintritt der anderen Person entstanden"
    c.specificallyCausedByEntry,
  fact recoverySource "Dieser Aufwand ist dem Veranstalter tatsächlich entstanden" c.factuallyIncurredByOrganiser]

def SubstitutionCost.recoverable (c : SubstitutionCost) (e : Entry) (b : PackageBasis) (t : Trip) : Guard := .all [
  c.attributed e b t,
  c.actualCents.checked "Tatsächlich entstandene positionale Mehrkosten in Cent" [recoverySource] fun actual =>
    c.legallyReasonableCents.checked "Rechtlich angemessener Teil dieser Mehrkosten in Cent" [recoverySource] fun reasonable =>
      .check "Für diese Position ist ein positiver Betrag entstanden und angemessen" (0 < min actual reasonable)]

def SubstitutionCost.maximumCents (c : SubstitutionCost) (e : Entry) (b : PackageBasis) (t : Trip) : Option Nat := do
  if !(c.recoverable e b t).established then none else
    let actual ← c.actualCents.value?
    let adequate ← c.legallyReasonableCents.value?
    return min actual adequate

structure CostProof where
  contract : String
  declaration : String
  issuer : String
  providedTo : String
  notice : Occurrence
  statementOfActualCents : Datum Nat
  proofMatchesTheActualSubstitutionExpense : Evidence := .unknown
  deriving Repr

def CostProof.owed (e : Entry) (b : PackageBasis) (t : Trip) : Guard := e.operative b t

def CostProof.provided (p : CostProof) (e : Entry) (b : PackageBasis) (t : Trip) : Guard := .all [
  CostProof.owed e b t,
  .check "Nachweis des Veranstalters ist demselben Vertrag, Eintritt und ursprünglich Reisenden zugeordnet"
    (p.contract == b.contractId && p.declaration == e.declaration.issued.name && p.issuer == b.organiser &&
      p.providedTo == t.traveller && !p.notice.name.isEmpty),
  p.notice.observed t.asOf "Beleg zur Höhe der durch den Eintritt ausgelösten tatsächlichen Mehrkosten erhalten" [proofSource],
  p.statementOfActualCents.checked "Höhe der tatsächlich entstandenen Mehrkosten in Cent" [proofSource] (fun _ => .top),
  fact proofSource "Der Nachweis bezieht sich auf die tatsächlichen, durch den Eintritt entstandenen Mehrkosten"
    p.proofMatchesTheActualSubstitutionExpense]

end GermanLegalLean.BGB.PackageTravelSubstitution
