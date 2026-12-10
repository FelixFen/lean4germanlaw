import GermanLegalLean.Statutes.HGB.FormerHolderAfterLiability

namespace GermanLegalLean.HGB.HeirBusinessLiability

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Span)
open AcquirerLiabilityOnFirmContinuation (BusinessTakeover BusinessObligation RegisteredAgreement PartyNotification SpecialUndertaking)
open FormerHolderAfterLiability (occurredBeforeDay)

abbrev liabilitySource := "hgb.27.1.1.apply-section-25-to-heirs-continuing-business"
abbrev cessationSource := "hgb.27.2.1.cease-business-within-three-months-from-knowledge"
abbrev capacitySource := "hgb.27.2.2.capacity-and-representation-minimum"
abbrev disclaimerSource := "hgb.27.2.3.open-disclaimer-period-extends-cessation-deadline"

inductive Operator where
  | heirPersonally
  | authorisedOperator (actsForHeir : Evidence) (authority : Evidence)
  | other | unresolved
  deriving Repr

def Operator.attributable : Operator → Guard
  | .heirPersonally => .top
  | .authorisedOperator forHeir authority => .all [
    .fact "Die handelnde Person führt das Geschäft für den betroffenen Erben" forHeir [liabilitySource],
    .fact "Der Erbe hat die Fortführung ausdrücklich oder stillschweigend bevollmächtigt" authority [liabilitySource]]
  | .other => .bottom
  | .unresolved => .fact "Zurechnung der tatsächlichen Fortführung zum Erben" .unknown [liabilitySource]

structure EstateContinuation where
  takeover : BusinessTakeover
  estateIncludesBusiness : Evidence := .unknown
  acquiredAsHeir : Evidence := .unknown
  operator : Operator := .unresolved
  continuedAt : Observation := .unknown
  deriving Repr

def EstateContinuation.operates (a : EstateContinuation) : Guard :=
  let t := a.takeover
  .all [
    t.assessment.scope liabilitySource,
    .check "Handelsgeschäft, Erblasser und betroffener Erbe sind bestimmt"
      (!t.business.isEmpty && !t.oldHolder.isEmpty && !t.newHolder.isEmpty && t.oldHolder != t.newHolder),
    .fact "Das Handelsgeschäft gehört zum Nachlass" a.estateIncludesBusiness [liabilitySource],
    .fact "Der Betroffene ist Erbe dieses Nachlasses" a.acquiredAsHeir [liabilitySource],
    .fact "Der Betrieb des Handelsgeschäfts wird tatsächlich im Kern fortgeführt" t.continuedOperatingCore [liabilitySource],
    .fact "Der übernommene Betrieb war ein Handelsgeschäft" t.commercialBusiness [liabilitySource],
    t.takeoverAt.seen t.assessment.asOf "Der Nachlass ist dem Erben angefallen" [liabilitySource],
    a.continuedAt.seen t.assessment.asOf "Der Betrieb wurde nach dem Erbfall fortgeführt" [liabilitySource],
    match t.takeoverAt.when?, a.continuedAt.when? with
    | some devolved, some operated => .check "Die Fortführung hat nach dem Erbanfall begonnen" (devolved.noLaterThan operated)
    | _, _ => .fact "Zeitliche Zuordnung von Erbanfall und Fortführung" .unknown [liabilitySource],
    a.operator.attributable]

inductive ExclusionView where
  | unilateralDeclarationPermitted
  | authorityFromDeceasedRequired (authority : Evidence)
  | unresolved
  deriving Repr

def ExclusionView.permits : ExclusionView → Guard
  | .unilateralDeclarationPermitted => .top
  | .authorityFromDeceasedRequired authority =>
    .fact "Die gewählte Auslegung verlangt und findet eine Ermächtigung des Erblassers" authority [liabilitySource]
  | .unresolved =>
    .fact "Rechtliche Möglichkeit des konkret erklärten Haftungsausschlusses ist streitig" .disputed [liabilitySource]

structure HeirExclusion where
  id : String
  estateBusiness : String
  declarant : String
  coversObligation : Evidence := .unknown
  effectiveDeclaration : Evidence := .unknown
  view : ExclusionView := .unresolved
  register : Option RegisteredAgreement := none
  notice : Option PartyNotification := none
  deriving Repr

def HeirExclusion.opposable (e : HeirExclusion) (a : EstateContinuation) (o : BusinessObligation) : Guard :=
  let t := a.takeover
  .all [
    .check "Erklärung betrifft genau das Geschäft und stammt vom betroffenen Erben"
      (!e.id.isEmpty && e.estateBusiness == t.business && e.declarant == t.newHolder),
    .fact "Erklärung erfasst die hier geprüfte Altverbindlichkeit" e.coversObligation [liabilitySource],
    .fact "Der Erbe hat einen wirksamen Haftungsausschluss erklärt" e.effectiveDeclaration [liabilitySource],
    e.view.permits,
    .any [
      match e.register with
      | none => .bottom
      | some proof => proof.discloses e.id e.declarant t.assessment.asOf liabilitySource,
      match e.notice with
      | none => .bottom
      | some message => .all [
        .check "Die Mitteilung stammt vom betroffenen Erben" (message.sender == e.declarant),
        message.deliveredFor e.id o.counterparty t.assessment.asOf liabilitySource]]]

inductive CapacityReview where
  | ordinary
  | assess (state : BGB.LimitationEffects.CapacityState) (withoutRepresentative proceduralCapacity : Evidence)
      (becameFullyCapable representativeAppointed : BGB.LimitationEffects.DayFact)
  | unresolved
  deriving Repr

def CapacityReview.adjusted (c : CapacityReview) (claim : String) (asOf baseline : Date) : Option Date :=
  match c with
  | .ordinary => some baseline
  | .assess state unrepresented procedural attained appointed =>
    let cause := BGB.LimitationEffects.MinimumCause.capacity state unrepresented procedural attained appointed
    let floor := BGB.LimitationEffects.minimumRule ⟨claim,asOf,cause,.shorter (.months 3) .yes,.yes,.yes⟩
    if floor.guard.established false then some baseline
    else if floor.supported then
      match floor.outcome with
      | .minimum (some lastDay) => some (BGB.Limitation.later baseline (lastDay.addDays 1))
      | _ => none
    else none
  | .unresolved => none

inductive DisclaimerRight where
  | noLongerAvailableAtDeadline
  | openAtDeadline (expiresOn : Date) (statutoryEndProved : Evidence)
  | unresolved
  deriving Repr

def DisclaimerRight.adjusted (d : DisclaimerRight) (afterCapacity : Date) : Option Date :=
  match d with
  | .noLongerAvailableAtDeadline => some afterCapacity
  | .openAtDeadline lastDay .yes =>
    if compare lastDay afterCapacity |>.isGE then some (lastDay.addDays 1) else none
  | _ => none

structure CessationWindow where
  knowledgeOfDevolution : Observation := .unknown
  stoppedAt : Observation := .unknown
  continuedInOtherCapacity : Evidence := .unknown
  permanentCessation : Evidence := .unknown
  capacity : CapacityReview := .unresolved
  disclaimer : DisclaimerRight := .unresolved
  deriving Repr

def CessationWindow.ordinaryBoundary (w : CessationWindow) (a : EstateContinuation) : Option Date := do
  let knowledge ← w.knowledgeOfDevolution.when?
  let devolved ← a.takeover.takeoverAt.when?
  if !devolved.noLaterThan knowledge || !knowledge.noLaterThan a.takeover.assessment.asOf then none
  else (BGB.Deadlines.periodEnd knowledge.day .event (.months 3)).toOption.map (·.lastDay.addDays 1)

def CessationWindow.capacityBoundary (w : CessationWindow) (a : EstateContinuation) : Option Date := do
  let ordinary ← w.ordinaryBoundary a
  w.capacity.adjusted a.takeover.business a.takeover.assessment.asOf.day ordinary

def CessationWindow.finalBoundary (w : CessationWindow) (a : EstateContinuation) : Option Date := do
  let beforeDisclaimer ← w.capacityBoundary a
  w.disclaimer.adjusted beforeDisclaimer

def laterBoundary (earlier later : Option Date) (label source : String) : Guard :=
  match earlier, later with
  | some first, some second => .check label (compare first second == .lt)
  | _, _ => .fact label .unknown [source]

def CessationWindow.capacityExtends (w : CessationWindow) (a : EstateContinuation) : Guard :=
  laterBoundary (w.ordinaryBoundary a) (w.capacityBoundary a) "§ 210 BGB verlängert die Einstellungsfrist" capacitySource

def CessationWindow.disclaimerExtends (w : CessationWindow) (a : EstateContinuation) : Guard :=
  laterBoundary (w.capacityBoundary a) (w.finalBoundary a) "Fortbestehendes Ausschlagungsrecht verlängert die Einstellungsfrist" disclaimerSource

def CessationWindow.timely (w : CessationWindow) (a : EstateContinuation) : Guard :=
  let assessment := a.takeover.assessment
  .all [
    .fact "Der Betrieb wurde endgültig eingestellt" w.permanentCessation [cessationSource],
    .deny (.fact "Der Erbe führt das Geschäft in anderer Eigenschaft tatsächlich fort"
      w.continuedInOtherCapacity [cessationSource]),
    match a.continuedAt.when?, w.stoppedAt.when? with
    | some began, some stopped => .check "Die Einstellung folgt der Fortführung" (began.noLaterThan stopped)
    | _, _ => .fact "Zeitliche Reihenfolge von Fortführung und Einstellung" .unknown [cessationSource],
    match w.finalBoundary a with
    | some boundary => occurredBeforeDay w.stoppedAt assessment.asOf boundary "Die Fortführung ist eingestellt" cessationSource
    | none => .any [
      match (w.capacityBoundary a).orElse (fun _ => w.ordinaryBoundary a) with
      | some knownMinimum =>
        .all [occurredBeforeDay w.stoppedAt assessment.asOf knownMinimum "Die Fortführung ist eingestellt" cessationSource]
      | none => .bottom,
      .fact "Fristende für die Einstellung ist noch nicht abschließend geklärt" .unknown [cessationSource]]]

def CessationWindow.closed (w : CessationWindow) (a : EstateContinuation) : Guard :=
  match w.finalBoundary a with
  | some boundary => .check "Die Einstellungsfrist ist abgelaufen"
      ((compare boundary a.takeover.assessment.asOf.day).isLE)
  | none => .fact "Ablauf der Einstellungsfrist" .unknown [cessationSource]

def basicDebtLiability (a : EstateContinuation) (o : BusinessObligation) : Guard := .all [
  a.operates,
  o.legacy a.takeover .owedByFormerHolder liabilitySource,
  a.takeover.continuesFirm liabilitySource]

def liableUnrestricted (a : EstateContinuation) (o : BusinessObligation) (w : CessationWindow)
    (exclusion : Option HeirExclusion) (exclusionsResolved : Evidence) : Guard := .all [
  basicDebtLiability a o,
  w.closed a,
  .deny (w.timely a),
  .deny (match exclusion with
    | some e => e.opposable a o
    | none => if exclusionsResolved == .yes then .bottom
      else .fact "Wirksame Haftungsausschlüsse sind abschließend geklärt" .unknown [liabilitySource])]

def liableOnSpecialGround (a : EstateContinuation) (o : BusinessObligation) (u : SpecialUndertaking) : Guard := .all [
  a.operates,
  o.legacy a.takeover .owedByFormerHolder liabilitySource,
  .deny (a.takeover.continuesFirm liabilitySource),
  u.applies a.takeover o]

end GermanLegalLean.HGB.HeirBusinessLiability
