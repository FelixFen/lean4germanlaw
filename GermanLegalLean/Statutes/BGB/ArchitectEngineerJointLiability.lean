import GermanLegalLean.Statutes.BGB.ArchitectEngineerContracts

namespace GermanLegalLean.BGB.ArchitectEngineerJointLiability

open ArchitectEngineerContracts (Project)
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open WorkContracts (Review WorkRef fact gap)

abbrev refusalSource := "bgb.650t.1.refusal-while-no-unsuccessful-adequate-cure-period-against-executing-contractor"

structure Defect where
  site : String
  id : String
  component : String
  deriving Repr, BEq

inductive ErrorKind where
  | supervision | planningOnly | other | unknown | disputed
  deriving Repr

structure Claim where
  contract : WorkRef
  defect : Defect
  demand : String
  raised : Observation
  kind : ErrorKind
  actualDefectOfThisBuildingOrOutdoorInstallation : Evidence := .unknown
  errorCausedThisDefect : Evidence := .unknown
  pursuesLegalClaimForThisError : Evidence := .unknown
  deriving Repr

def Claim.qualifies (a : Claim) (p : Project) : Guard := .all [
  p.applies,
  .check "Inanspruchnahme betrifft diesen Planungsvertrag, das konkrete Vorhaben und den bezeichneten Baumangel"
    (a.contract == p.review.ref && a.defect.site == p.site.id && !a.demand.isEmpty &&
      !a.defect.id.isEmpty && !a.defect.component.isEmpty),
  a.raised.seen p.review.asOf "Besteller nimmt den Unternehmer in Anspruch" [refusalSource],
  p.review.onOrAfterConclusion a.raised refusalSource,
  fact refusalSource "Am zugeordneten Bauwerk oder an der Außenanlage ist genau dieser Mangel eingetreten"
    a.actualDefectOfThisBuildingOrOutdoorInstallation,
  (match a.kind with
   | .supervision => .top
   | .planningOnly | .other => fact refusalSource "Die Inanspruchnahme beruht auf einem Überwachungsfehler" .no
   | .unknown => gap refusalSource "Überwachungsfehler oder andere Art des geltend gemachten Fehlers"
   | .disputed => fact refusalSource "Einordnung des geltend gemachten Fehlers ist streitig" .disputed),
  fact refusalSource "Gerade dieser Überwachungsfehler hat den bezeichneten Mangel verursacht" a.errorCausedThisDefect,
  fact refusalSource "Der Besteller nimmt den Planer rechtlich wegen genau dieses Überwachungsfehlers in Anspruch"
    a.pursuesLegalClaimForThisError]

structure ExecutingLiability where
  construction : Review
  defect : Defect
  asOf : Moment
  isExecutingContractorForThisComponent : Evidence := .unknown
  isLiableForThisSameDefect : Evidence := .unknown
  liabilityCoversThisClaimantDespiteDifferentConstructionCustomer : Evidence := .unknown
  deriving Repr

def ExecutingLiability.qualified (l : ExecutingLiability) (a : Claim) (p : Project) : Guard := .all [
  l.construction.scope refusalSource,
  .check "Baumängelhaftung betrifft einen anderen Vertrag, den ausführenden Unternehmer und denselben Mangel"
    (l.defect == a.defect && l.construction.ref != p.review.ref &&
      l.construction.ref.contractor != p.review.ref.contractor),
  (if l.construction.ref.customer == p.review.ref.customer then
     .check "Bauausführung und Planungsvertrag haben denselben Besteller" true
   else fact refusalSource "Die Haftung aus dem Fremdvertrag ist dem konkreten Anspruchsteller aufgrund eines besonderen Rechtsbezugs zugeordnet"
     l.liabilityCoversThisClaimantDespiteDifferentConstructionCustomer),
  .check "Haftungsprüfung betrifft den maßgeblichen Bewertungszeitpunkt"
    (l.asOf.noLaterThan p.review.asOf && p.review.asOf.noLaterThan l.asOf &&
      l.asOf.noLaterThan l.construction.asOf && l.construction.asOf.noLaterThan l.asOf),
  fact refusalSource "Der bezeichnete Bauunternehmer hat gerade den betroffenen Gebäudeteil ausgeführt"
    l.isExecutingContractorForThisComponent,
  fact refusalSource "Der ausführende Bauunternehmer haftet gegenüber dem Besteller für genau diesen Mangel"
    l.isLiableForThisSameDefect]

structure CureAttempt where
  contract : WorkRef
  defect : Defect
  id : String
  sentBy : String
  receivedBy : String
  received : Observation
  lastTimely : Datum Moment
  effectiveRequestAndReasonablePeriodForThisDefect : Evidence := .unknown
  noSufficientCureByThisDeadline : Evidence := .unknown
  deriving Repr

def CureAttempt.unsuccessful (c : CureAttempt) (l : ExecutingLiability) (p : Project) : Guard := .all [
  .check "Nacherfüllungsfrist wurde dem für denselben Mangel haftenden ausführenden Unternehmer gesetzt"
    (c.contract == l.construction.ref && c.defect == l.defect && !c.id.isEmpty &&
      c.sentBy == p.review.ref.customer && c.receivedBy == l.construction.ref.contractor),
  c.received.seen p.review.asOf "Fristsetzung zur Nacherfüllung ist dem Bauunternehmer zugegangen" [refusalSource],
  l.construction.onOrAfterConclusion c.received refusalSource,
  fact refusalSource "Fristsetzung ist wirksam, angemessen und betrifft die Nacherfüllung gerade dieses Mangels"
    c.effectiveRequestAndReasonablePeriodForThisDefect,
  c.lastTimely.checked "Letzter rechtzeitiger Zeitpunkt der Nacherfüllung" [refusalSource] fun deadline =>
    .all [
      ServiceContractDuration.dates c.received (.occurred deadline) ServiceContractDuration.earlier refusalSource
        "Die Nacherfüllungsfrist endet nach Zugang des Verlangens",
      .check "Der letzte rechtzeitige Zeitpunkt der Nacherfüllung ist verstrichen"
        (ServiceContractDuration.earlier deadline p.review.asOf),
      fact refusalSource "Die zugeordnete Nacherfüllungsfrist ist ohne ausreichende Nacherfüllung verstrichen"
        c.noSufficientCureByThisDeadline]]

structure CureHistory where
  contract : WorkRef
  defect : Defect
  assessedAt : Moment
  attempts : List CureAttempt
  completeForThisDefectThroughReview : Evidence := .unknown
  deriving Repr

def CureHistory.failed (h : CureHistory) (l : ExecutingLiability) (p : Project) : Guard :=
  if h.contract != l.construction.ref || h.defect != l.defect || !h.assessedAt.noLaterThan p.review.asOf ||
      !p.review.asOf.noLaterThan h.assessedAt then
    gap refusalSource "Nacherfüllungsakte ist dem ausführenden Unternehmer, diesem Mangel und dem Bewertungszeitpunkt zugeordnet"
  else if !(h.attempts.map (·.id)).Nodup then
    fact refusalSource "Nacherfüllungsakte enthält mehrfach denselben Vorgang" .disputed
  else .any (h.attempts.map (·.unsuccessful l p) ++ [
    fact refusalSource "Eine weitere erfolglos verstrichene angemessene Nacherfüllungsfrist ist dokumentiert"
      (absentEvidence h.completeForThisDefectThroughReview)])

def mayRefuse (a : Claim) (l : ExecutingLiability) (h : CureHistory) (p : Project) : Guard :=
  .all [a.qualifies p,l.qualified a p,.deny (h.failed l p)]

end GermanLegalLean.BGB.ArchitectEngineerJointLiability
