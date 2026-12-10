import GermanLegalLean.Statutes.BGB.OtherCuratorshipGrounds
import GermanLegalLean.Statutes.BGB.EstateInterimAdministration
import GermanLegalLean.Statutes.BGB.DeathDeclarationReliance

namespace GermanLegalLean.BGB.OtherCuratorshipOffice

open OtherCuratorshipGrounds (CaseKey Scope SubjectReview GroundEvidence GroundKind)
open PaidBusinessManagement (chronology fact gap ordered)
open EstateInterimAdministration
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev Subject := OtherCuratorshipGrounds.Context

abbrev appointmentSource := "bgb.1885.0.1.court-orders-selects-and-appoints-after-readiness"
abbrev restoredSource := "bgb.1886.1.1.1.absence-curatorship-must-be-lifted-when-management-again-possible"
abbrev deathSource := "bgb.1886.1.1.2.absence-curatorship-must-be-lifted-on-actual-death"
abbrev lossSource := "bgb.1886.2.1.other-curatorships-must-be-lifted-when-the-ground-ceases"
abbrev finalitySource := "bgb.1887.1.1.absence-curatorship-ends-with-final-death-determination"
abbrev settledSource := "bgb.1887.2.1.single-matter-curatorship-ends-on-its-completion"
abbrev probateBasisSource := "bgb.1960.2.1.security-measures-and-curator"
abbrev probateRequestSource := "bgb.1961.1.curator-on-creditor-request"

inductive OfficeKind where
  | uncertainParticipant | futureSuccessor | collectedProperty
  | absence (absentee : String)
  | estate (estate : String)
  | anotherStatutoryCuratorship (sourceOfOrder : String)
  deriving BEq, Repr

def OfficeKind.absentee : OfficeKind → Option String
  | .absence person => some person
  | _ => none

inductive CourtRole where | supervisory | probate
  deriving BEq, Repr

def OfficeKind.courtRole : OfficeKind → CourtRole
  | .estate _ => .probate
  | _ => .supervisory

def GroundEvidence.officeKind : GroundEvidence → OfficeKind
  | .participant _ => .uncertainParticipant
  | .future _ => .futureSuccessor
  | .collected _ => .collectedProperty
  | .absent a _ | .precaution a _ _ => .absence a.person

structure Venue where
  subject : SubjectReview
  court : String
  role : CourtRole
  competentUnderTheApplicableVenueRules : Evidence := .unknown
  deriving Repr

def Venue.authorizes (v : Venue) (c : Subject) (kind : OfficeKind) : Guard :=
  if v.subject.caseKey != c.key || v.subject.scope != c.scope || v.subject.atTime != c.assessedAt then
    gap appointmentSource "Zuständigkeitsakte für diese Angelegenheit und diesen Zeitpunkt"
  else .all [
    c.identified appointmentSource,
    .check "Handelndes Gericht ist identifiziert" !v.court.isEmpty,
    .check "Betreuungsgericht, bei Nachlasspflegschaft Nachlassgericht" (v.role == kind.courtRole),
    fact appointmentSource "Örtliche Zuständigkeit im konkreten FamFG-Verfahren, einschließlich besonderer oder konkurrierender Zuständigkeit, ist geprüft"
      v.competentUnderTheApplicableVenueRules]

inductive Ground where
  | ordinary (evidence : GroundEvidence)
  | protectiveEstate (facts : Security.Facts)
  | estateCreditor (facts : Security.Facts) (request : Security.Application)
  deriving Repr

def Ground.kind : Ground → OfficeKind
  | .ordinary evidence => GroundEvidence.officeKind evidence
  | .protectiveEstate e | .estateCreditor e _ => .estate e.context.estate

def Ground.qualified (b : Ground) (c : Subject) (v : Venue) : Guard := .all [
  v.authorizes c b.kind,
  match b with
  | .ordinary evidence => evidence.conditions c
  | .protectiveEstate f => .all [
      .check "Nachlasssicherung betrifft das bezeichnete Verfahren und die Bestellung eines Pflegers"
        (f.context.id == c.key.docket && f.context.estate == c.key.interest && f.court.id == v.court &&
         f.chosenMeasure == .appointCurator), f.measureGuard c.assessedAt]
  | .estateCreditor f request => .all [
      .check "Nachlass, Antrag und Verfahren betreffen die gerichtliche Bestellung für denselben Gegenstand"
        (f.context.id == c.key.docket && f.context.estate == c.key.interest && f.court.id == v.court &&
         f.context.asOf == c.assessedAt && f.chosenMeasure == .appointCurator),
      f.requestGuard request]]

def witnessed (e : Occurrence) (byTime : Tick) (source label : String) : Guard := .all [
  .check "Der konkrete Vorgang ist bezeichnet" !e.name.isEmpty, e.observed byTime label [source]]

structure OfficeKey where
  caseKey : CaseKey
  scope : Scope
  order : String
  curator : String
  orderingCourt : String
  deriving BEq, Repr

structure Decision where
  key : OfficeKey
  classification : OfficeKind
  appointment : Occurrence
  effective : Occurrence
  establishedByProperCourt : Evidence := .unknown
  legallyOperativeUnderTheApplicableRules : Evidence := .unknown
  originalCause : Option String := none
  deriving Repr

def Decision.forMatter (d : Decision) (c : Subject) (source : String) : Guard :=
  if d.key.caseKey != c.key || d.key.scope != c.scope then
    gap source "Die amtliche Bestellungsakte ist der konkreten Pflegschaft zuzuordnen"
  else .all [c.identified source,
    .check "Bestellungsurkunde, bestellte Person und Gericht sind bezeichnet"
      (!d.key.order.isEmpty && !d.key.curator.isEmpty && !d.key.orderingCourt.isEmpty)]

def Decision.operates (d : Decision) (c : Subject) (source : String) : Guard := .all [
  d.forMatter c source,
  witnessed d.appointment c.assessedAt source "Bestellung des Pflegers durch das Gericht",
  witnessed d.effective c.assessedAt source "Beleg des rechtlichen Wirksamwerdens dieser Bestellung",
  chronology source [d.appointment,d.effective],
  .check "Gerichtliche Bestellung liegt spätestens am Wirksamkeitszeitpunkt" (d.appointment.atTime ≤ d.effective.atTime),
  fact source "Diese Pflegschaft ist vom zuständigen Gericht für den bezeichneten Umfang angeordnet" d.establishedByProperCourt,
  fact source "Die verfahrensrechtliche Wirksamkeit dieser Bestellung ist konkret geklärt"
    d.legallyOperativeUnderTheApplicableRules]

structure Selection where
  key : OfficeKey
  selected : Occurrence
  appearedSuitableForTheSpecificTask : Evidence := .unknown
  deriving Repr

structure Readiness where
  key : OfficeKey
  expressed : Occurrence
  willingToAssumeThisExactOffice : Evidence := .unknown
  beforeAppointmentAtSharedMark : Evidence := .unknown
  deriving Repr

structure AppointmentReview where
  subject : Subject
  basis : Ground
  venue : Venue
  decision : Decision
  selection : Option Selection := none
  readiness : Option Readiness := none
  deriving Repr

def AppointmentReview.choice (a : AppointmentReview) : Guard := match a.selection with
  | none => gap appointmentSource "Tatsächliche gerichtliche Auswahl der geeigneten Person und ihr Umfang"
  | some s =>
    if s.key != a.decision.key then gap appointmentSource "Auswahl und Geeignetheit für exakt diese Bestellung"
    else .all [
      witnessed s.selected a.subject.assessedAt appointmentSource "Das Gericht hat diese Person tatsächlich ausgewählt",
      fact appointmentSource "Die konkret ausgewählte Person eignet sich für diesen Wirkungskreis" s.appearedSuitableForTheSpecificTask]

def AppointmentReview.acceptedBeforeAppointment (a : AppointmentReview) : Guard := match a.readiness with
  | none => gap appointmentSource "Bereitschaftserklärung der ausgewählten Person für genau dieses Amt"
  | some r =>
    if r.key != a.decision.key then gap appointmentSource "Bereitschaft derselben Person für genau diese gerichtliche Bestellung"
    else .all [
      witnessed r.expressed a.subject.assessedAt appointmentSource "Die Person hat die Übernahme dieses Amts tatsächlich angeboten",
      witnessed a.decision.appointment a.subject.assessedAt appointmentSource "Bestellung des Pflegers durch das Gericht",
      ordered appointmentSource "Bereitschaft geht der Bestellung voraus" r.expressed a.decision.appointment
        r.beforeAppointmentAtSharedMark,
      fact appointmentSource "Bereitschaft erfasst genau das bestimmte Amt" r.willingToAssumeThisExactOffice]

def AppointmentReview.satisfies (a : AppointmentReview) : Guard :=
  let d := a.decision
  let events := [d.appointment,d.effective] ++
    (a.selection.filter (fun s => s.key == d.key)).toList.map (·.selected) ++
    (a.readiness.filter (fun r => r.key == d.key)).toList.map (·.expressed)
  let evaluationAtOrder := {a.subject with assessedAt := d.appointment.atTime}
  .all [
    d.operates a.subject appointmentSource,
    .check "Bestellungsurkunde, angeordnete Pflegschaftsart und zuständige Stelle gehören zusammen"
      (d.key.orderingCourt == a.venue.court && d.classification == a.basis.kind),
    a.basis.qualified evaluationAtOrder a.venue, a.choice, a.acceptedBeforeAppointment,
    chronology appointmentSource events,
    match a.selection with
    | some s => if s.key != d.key then .top else
        .check "Auswahl ist spätestens in der konkreten Bestellung dokumentiert"
          (s.selected.atTime ≤ d.appointment.atTime)
    | none => .top]

/-- Diese Aussage gilt für den belegt bestehenden Amtszustand unmittelbar vor einem
    späteren Rechtsvorgang. Sie legt keinen automatischen Fortbestand aus einer alten Bestellung fest. -/
structure AtTrigger where
  key : OfficeKey
  trigger : Occurrence
  legallyStillInOfficeImmediatelyBeforeThisEvent : Evidence := .unknown
  afterEffectiveAppointmentAtSharedMark : Evidence := .unknown
  deriving Repr

def AtTrigger.applies (t : AtTrigger) (d : Decision) (c : Subject) (source : String) : Guard := .all [
  d.operates c source,
  (if t.key == d.key then .top else gap source "Zeitpunkt und Amtswirksamkeit für die identische Bestellung"),
  witnessed t.trigger c.assessedAt source "Der neue Rechtsvorgang ist bis zum Bewertungsstichtag belegt",
  chronology source [d.appointment,d.effective,t.trigger],
  ordered source "Der Rechtsvorgang folgt auf die wirksame Bestellung" d.effective t.trigger t.afterEffectiveAppointmentAtSharedMark,
  fact source "Genau dieses Amt bestand unmittelbar vor dem geprüften Vorgang"
    t.legallyStillInOfficeImmediatelyBeforeThisEvent]

inductive LiftingGround where
  | regainedManagement (absentee : String) (thisPersonAgainManagesTheAffectedPropertyAffairs : Evidence)
  | actualDeath (absentee : String) (theIdentifiedPersonActuallyDied : Evidence)
  | lostCause (originalCause : String) (exactCauseLegallyCeasedAndNoLiveOrderBasisRemains : Evidence)
  deriving Repr

def LiftingGround.source : LiftingGround → String
  | .regainedManagement _ _ => restoredSource
  | .actualDeath _ _ => deathSource
  | .lostCause _ _ => lossSource

def LiftingGround.requiresLifting (g : LiftingGround) (atTrigger : AtTrigger) (d : Decision) (c : Subject) : Guard :=
  let s := g.source
  .all [atTrigger.applies d c s,
    match g with
    | .regainedManagement who evidence => .all [
        .check "Abwesenheitspflegschaft betrifft genau diese Person" (!who.isEmpty && d.classification.absentee == some who),
        fact s "Die genau erfassten Vermögensangelegenheiten können wieder von der abwesenden Person besorgt werden" evidence]
    | .actualDeath who evidence => .all [
        .check "Abwesenheitspflegschaft betrifft genau die tatsächlich verstorbene Person"
          (!who.isEmpty && d.classification.absentee == some who),
        fact s "Tatsächlicher Tod der abwesenden Person ist festgestellt" evidence]
    | .lostCause original evidence => .all [
        .check "Die übrige Pflegschaft ist keine Abwesenheitspflegschaft" d.classification.absentee.isNone,
        (match d.originalCause with
         | some recorded => .check "Wegfall betrifft den konkret bezeichneten ursprünglichen Rechtsgrund"
             (!original.isEmpty && recorded == original)
         | none => gap s "Die Bestellungsurkunde muss den ursprünglichen Anordnungsgrund des Wegfallbefunds tragen"),
        fact s "Genau der ursprüngliche Anordnungsgrund ist rechtlich weggefallen und die gegenwärtige Anordnung hat keinen verbleibenden Grund" evidence]]

structure LiftingOrder where
  atTrigger : AtTrigger
  issued : Occurrence
  court : String
  resolution : String
  effectiveOrderEndsThisOffice : Evidence := .unknown
  issuedBeforeEffectAtSharedMark : Evidence := .unknown
  deriving Repr

def LiftingOrder.endsOffice (l : LiftingOrder) (d : Decision) (c : Subject) (g : LiftingGround) : Guard :=
  let s := g.source
  .all [l.atTrigger.applies d c s,
    .check "Die Aufhebungsentscheidung und das dafür zuständige Gericht sind bezeichnet"
      (!l.resolution.isEmpty && !l.court.isEmpty),
    witnessed l.issued c.assessedAt s "Konkreter Aufhebungsbeschluss ist erlassen",
    ordered s "Wirksamwerden des Aufhebungsbeschlusses folgt dem Erlass" l.issued l.atTrigger.trigger
      l.issuedBeforeEffectAtSharedMark,
    chronology s [d.appointment,d.effective,l.issued,l.atTrigger.trigger],
    fact s "Die wirksame Aufhebungsentscheidung beendet die konkret bezeichnete Pflegschaft" l.effectiveOrderEndsThisOffice]

structure DeathDecision where
  atFinality : AtTrigger
  person : String
  court : String
  file : String
  resolution : String
  kind : DeathDeclarationReliance.DecisionKind
  deathTimeFoundByCourt : Tick
  issued : Occurrence
  operativeDeathDecisionUnderVerschG : Evidence := .unknown
  thisExactDecisionIsFormallyFinalAtTheTrigger : Evidence := .unknown
  issuedBeforeFinalityAtSharedMark : Evidence := .unknown
  deriving Repr

def DeathDecision.endsOffice (e : DeathDecision) (d : Decision) (c : Subject) : Guard :=
  let s := finalitySource
  .all [
    e.atFinality.applies d c s,
    .check "Die konkret bezeichnete VerschG-Entscheidung betrifft den Abwesenden dieser Pflegschaft"
      (!e.person.isEmpty && !e.court.isEmpty && !e.file.isEmpty && !e.resolution.isEmpty &&
        d.classification.absentee == some e.person),
    witnessed e.issued c.assessedAt s ("Gerichtlicher Beschluss zur " ++ e.kind.label),
    ordered s "Rechtskraft des Beschlusses folgt seinem Erlass" e.issued e.atFinality.trigger e.issuedBeforeFinalityAtSharedMark,
    chronology s [d.appointment,d.effective,e.issued,e.atFinality.trigger],
    .check "Die gerichtlich festgestellte Todeszeit liegt spätestens beim Erlass des Beschlusses"
      (e.deathTimeFoundByCourt ≤ e.issued.atTime),
    fact s "Der Beschluss ist als die konkret festgestellte Entscheidung nach dem Verschollenheitsgesetz wirksam"
      e.operativeDeathDecisionUnderVerschG,
    fact s "Rechtskraft genau dieses gerichtlichen Beschlusses ist am angegebenen Tag eingetreten"
      e.thisExactDecisionIsFormallyFinalAtTheTrigger]

/-- Ein inhaltlich enger Wirkungskreis ist für § 1887 II gesondert zu qualifizieren.
    Sammlung oder Vermögensfürsorge werden durch eine einzelne Handlung nicht pauschal erledigt. -/
inductive AssignmentExtent where
  | singleAffair (matter : String) (legallyTheOnlyAssignedMatter : Evidence)
  | broader (legallySeveralMattersAreIncluded : Evidence)
  | unknown | disputed
  deriving Repr

structure Completion where
  atCompletion : AtTrigger
  extent : AssignmentExtent
  completedMatter : String
  legallyCompletelySettledThisMatter : Evidence := .unknown
  deriving Repr

def Completion.endsOffice (e : Completion) (d : Decision) (c : Subject) : Guard :=
  let s := settledSource
  .all [e.atCompletion.applies d c s,
    match e.extent with
    | .singleAffair matter evidence => .all [
      .check "Die genau erledigte Angelegenheit bildet den gesamten bezeichneten Wirkungskreis"
        (!matter.isEmpty && e.completedMatter == matter &&
        (match c.scope with | .propertyAffair _ tasks => tasks == matter | _ => c.scope.subject == matter)),
      fact s "Die wirksame Bestellung erfasst belegt nur diese einzelne Angelegenheit" evidence,
      fact s "Die eine Angelegenheit ist rechtlich vollständig erledigt" e.legallyCompletelySettledThisMatter]
    | .broader evidence =>
      if evidence == .yes then fact s "Die Pflegschaft erfasst nach Prüfung mehrere Angelegenheiten" .no
      else if evidence == .disputed then fact s "Der Umfang des amtlichen Wirkungskreises ist widersprüchlich" .disputed
      else gap s "Für das Ende ist die genau bestimmte einzelne Angelegenheit positiv festzustellen"
    | .unknown => gap s "Der konkrete amtliche Wirkungskreis ist auf nur eine Angelegenheit beschränkt"
    | .disputed => fact s "Der Umfang des amtlichen Wirkungskreises ist widersprüchlich" .disputed]

structure EndReview where
  subject : Subject
  decision : Decision
  liftingDuty : Option (LiftingGround × AtTrigger) := none
  liftingOrder : Option LiftingOrder := none
  finalDeathDecision : Option DeathDecision := none
  completion : Option Completion := none
  deriving Repr

private structure CandidateEffect where
  source : String
  message : String
  conditions : Guard
  trigger : AtTrigger
  endsOffice : Bool

private def EndReview.candidates (r : EndReview) : List CandidateEffect :=
  let lifting := r.liftingDuty.toList.flatMap fun (g,t) =>
    [⟨g.source,"Die bestehende Pflegschaft ist gerichtlich aufzuheben.",g.requiresLifting t r.decision r.subject,t,false⟩] ++
    r.liftingOrder.toList.map (fun l =>
      ⟨g.source,"Der dokumentierte wirksame Aufhebungsbeschluss hat das Amt beendet.",
        l.endsOffice r.decision r.subject g,l.atTrigger,true⟩)
  lifting ++
    r.finalDeathDecision.toList.map (fun d =>
      ⟨finalitySource,"Die Abwesenheitspflegschaft endet kraft Gesetzes mit der Rechtskraft des Beschlusses zur " ++ d.kind.label ++ ".",
        d.endsOffice r.decision r.subject,d.atFinality,true⟩) ++
    r.completion.toList.map (fun e =>
      ⟨settledSource,"Die Pflegschaft zur Besorgung dieser einzelnen Angelegenheit endet kraft Gesetzes durch vollständige Erledigung.",
        e.endsOffice r.decision r.subject,e.atCompletion,true⟩)

/-- Ein bereits belegtes Ende und ein behaupteter späterer Fortbestand desselben
    Amts sind gemeinsam prüfbar. Bloß offene frühere Gründe entscheiden nichts. -/
def EndReview.effects (r : EndReview) : List (String × String × Guard × Tick) :=
  let candidates := r.candidates
  candidates.map fun e =>
    let when := e.trigger.trigger.atTime
    let earlierEnd := candidates.find? fun other =>
      other.trigger.key == e.trigger.key && other.endsOffice && other.conditions.established &&
        other.trigger.trigger.atTime < when
    let conditions := match earlierEnd with
      | some former =>
        if e.trigger.trigger.name == former.trigger.trigger.name then .all [
          e.conditions,fact e.source "Dasselbe Ereignis ist beim Amtsende mit zwei Zeiten belegt" .disputed]
        else .all [e.conditions,
          .fact s!"Derselbe Amtsbestand bei t={when} widerspricht dem belegten Ende bei t={former.trigger.trigger.atTime}"
            .disputed [e.source,former.source]]
      | none => e.conditions
    (e.source,e.message,conditions,when)

end GermanLegalLean.BGB.OtherCuratorshipOffice
