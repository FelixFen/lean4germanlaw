import GermanLegalLean.Statutes.BGB.ArchitectEngineerApplicableLaw
import GermanLegalLean.Statutes.BGB.ConstructionTerminationForm

namespace GermanLegalLean.BGB.ArchitectEngineerTermination

open ArchitectEngineerContracts (Project Preliminary Presentation)
open ArchitectEngineerApplicableLaw (Correspondence)
open AvoidanceGrounds (Moment Observation)
open ConstructionTerminationForm (Document)
open Obligations (Datum)
open WorkContracts (WorkRef fact gap)
open WorkTermination (Notice)

abbrev customerSource := "bgb.650r.1.1.customer-may-terminate-after-qualified-documents"
abbrev lapseSource := "bgb.650r.1.2.two-week-expiry"
abbrev adviceSource := "bgb.650r.1.2.consumer-notice-in-text-form-for-expiry"
abbrev timeSource := "bgb.650r.2.1.reasonable-period-for-approval"
abbrev refusalSource := "bgb.650r.2.2.termination-after-refusal-of-approval"
abbrev silenceSource := "bgb.650r.2.2.termination-after-silence-by-the-deadline"
abbrev feeSource := "bgb.650r.3.1.remuneration-only-for-services-rendered-before-termination"

structure Advice where
  contract : WorkRef
  submission : String
  sender : String
  recipient : String
  received : Observation
  form : Form.DeclarationFacts
  explainsSpecialRight : Evidence := .unknown
  explainsExercisePeriod : Evidence := .unknown
  explainsLegalConsequences : Evidence := .unknown
  linkedToTheActualSubmission : Evidence := .unknown
  deriving Repr

def Advice.qualifies (a : Advice) (b : Presentation) (p : Project) : Guard := .all [
  .check "Unterrichtung stammt vom Unternehmer und betrifft dieselbe Vorlage an denselben Besteller"
    (a.contract == p.review.ref && a.submission == b.id && a.sender == b.sender && a.recipient == b.recipient),
  a.received.seen p.review.asOf "Unterrichtung bei Vorlage ist dem Besteller zugegangen" [adviceSource],
  ServiceContractDuration.dates b.provided a.received (fun x y => x.noLaterThan y && y.noLaterThan x)
    adviceSource "Unterrichtung ging bei Vorlage dieser Unterlagen zu",
  fact adviceSource "Die Unterrichtung gehört nach den Umständen zu diesem Vorlagevorgang" a.linkedToTheActualSubmission,
  Form.textForm {declarations := .single a.form},
  fact adviceSource "Unterrichtung erläutert das besondere Kündigungsrecht" a.explainsSpecialRight,
  fact adviceSource "Unterrichtung erläutert die Frist zur Ausübung" a.explainsExercisePeriod,
  fact adviceSource "Unterrichtung erläutert die Rechtsfolgen der Kündigung" a.explainsLegalConsequences]

inductive AdviceRecord where
  | provided (advice : Advice) (absenceOfAnotherQualifyingAdviceEstablished : Evidence)
  | absentAfterReview (relevantSubmissionFileComplete : Evidence)
  | unknown | disputed
  deriving Repr

def AdviceRecord.qualifies (a : AdviceRecord) (b : Presentation) (p : Project) : Guard :=
  match a with
  | .provided qualified otherExcluded => .any [
    qualified.qualifies b p,
    fact adviceSource "Eine weitere im Vorlagevorgang qualifizierte Unterrichtung ist festgestellt" (absentEvidence otherExcluded)]
  | .absentAfterReview closed =>
    fact adviceSource "Im vollständigen Vorlagevorgang erfolgte eine qualifizierte Unterrichtung" (absentEvidence closed)
  | .unknown => gap adviceSource "Unterrichtung des Verbrauchers bei dieser Vorlage"
  | .disputed => fact adviceSource "Unterrichtung des Verbrauchers bei dieser Vorlage ist streitig" .disputed

structure Calendar where
  submission : String
  place : String
  section193Applicable : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

private def Calendar.boundary (c : Calendar) (b : Presentation) (purpose : Deadlines.Purpose) : Option Tick := do
  if c.submission != b.id then none else
    let received ← b.provided.when?
    match Deadlines.evaluate .statute (.period received.day .event (.weeks 2) purpose) c.holidays with
    | .calendar result =>
      let endDay ← result.exclusiveBoundary
      Moment.tick? ⟨endDay,0⟩
    | _ => none

def Calendar.firstAfter (c : Calendar) (b : Presentation) : Option Tick :=
  match c.section193Applicable with
  | .yes => if c.place.isEmpty then none else c.boundary b (.declaration (some c.place))
  | .no => c.boundary b .other
  | _ => none

def Calendar.earliestPossible (c : Calendar) (b : Presentation) : Option Tick :=
  c.boundary b .other

structure CustomerRight where
  contract : WorkRef
  preliminary : Preliminary
  submission : Presentation
  consumerInThisContract : Evidence := .unknown
  advice : AdviceRecord
  calendar : Calendar
  deriving Repr

def CustomerRight.afterSubmission (d : CustomerRight) (p : Project) (atTime : Tick) : Guard := .all [
  .check "Kündigungsrecht wird für den Vorlagestand dieses Bestellers und Vertrags geprüft" (d.contract == p.review.ref),
  d.submission.qualified d.preliminary p,
  match d.submission.provided.when?.bind Moment.tick?, p.review.asOf.tick? with
  | some submitted,some now => .check "Vorlage ist zum geprüften Zeitpunkt erfolgt und der Prüfzeitpunkt erfasst ihn"
      (submitted ≤ atTime && atTime ≤ now)
  | _,_ => gap customerSource "Vorlage und Ausübungs- oder Prüfzeitpunkt sind zeitlich zugeordnet"]

def CustomerRight.withinScopeOfExpiry (d : CustomerRight) (p : Project) : Guard := .any [
  .deny (fact adviceSource "Der Besteller ist in diesem Vertrag Verbraucher" d.consumerInThisContract),
  d.advice.qualifies d.submission p]

def CustomerRight.expired (d : CustomerRight) (p : Project) (atTime : Tick) : Guard := .all [
  d.afterSubmission p atTime,d.withinScopeOfExpiry p,
  match d.calendar.firstAfter d.submission with
  | some first => .check s!"Erster Zeitpunkt nach Ablauf der Zweiwochenfrist t={first} ist erreicht" (first ≤ atTime)
  | none =>
    let uncertainty := gap lapseSource "Zweiwochenfrist nach Vorlage ist mit Orts- und Feiertagslage bestimmt"
    match d.calendar.earliestPossible d.submission with
    | some first => .all [
      .check s!"Frühestmöglicher Ablauf der Zweiwochenfrist t={first} ist erreicht" (first ≤ atTime),uncertainty]
    | none => uncertainty]

def CustomerRight.available (d : CustomerRight) (p : Project) (atTime : Tick) : Guard :=
  .all [d.afterSubmission p atTime,.deny (d.expired p atTime)]

structure ConsentOpportunity where
  contract : WorkRef
  submission : String
  demandId : String
  issuer : String
  recipient : String
  delivered : Observation
  lastTimely : Datum Tick
  requiresConsentToTheseDocuments : Evidence := .unknown
  legallyReasonableAndEffective : Evidence := .unknown
  deriving Repr

def ConsentOpportunity.given (a : ConsentOpportunity) (n : Preliminary) (b : Presentation) (p : Project) : Guard := .all [
  b.qualified n p,
  .check "Fristsetzung durch den Unternehmer ist diesem Besteller und diesen Unterlagen zugeordnet"
    (a.contract == p.review.ref && a.submission == b.id && !a.demandId.isEmpty &&
      a.issuer == p.review.ref.contractor && a.recipient == p.review.ref.customer),
  a.delivered.seen p.review.asOf "Aufforderung zur Zustimmung mit Frist ist dem Besteller zugegangen" [timeSource],
  (if a.demandId != b.id then .top
   else match b.provided.when?,a.delivered.when? with
   | some submission,some demand =>
     if submission.noLaterThan demand && demand.noLaterThan submission then .top
     else fact timeSource "Die gemeinsame Kennung für Vorlage und Fristsetzung trägt verschiedene Zeitpunkte" .disputed
   | _,_ => gap timeSource "Für die gemeinsame Kennung sind Vorlage und Fristsetzung zeitlich zugeordnet"),
  ServiceContractDuration.dates b.provided a.delivered Moment.noLaterThan timeSource
    "Aufforderung betrifft die vorgelegten Unterlagen",
  fact timeSource "Der Unternehmer hat gerade für die Zustimmung zu diesen Unterlagen eine Frist gesetzt"
    a.requiresConsentToTheseDocuments,
  fact timeSource "Die Frist wurde für eine Zustimmung zu diesen Unterlagen rechtlich wirksam und angemessen bestimmt"
    a.legallyReasonableAndEffective,
  a.lastTimely.checked "Letzter Zeitpunkt, zu dem die Erklärung rechtzeitig ist" [timeSource] fun endAt =>
    match a.delivered.when?.bind Moment.tick? with
    | some received => .check "Die Frist endet nach Zugang der Aufforderung" (received < endAt)
    | none => gap timeSource "Zugang und Fristende sind zeitlich verknüpft"]

inductive ResponseKind where
  | rejects | approves | otherDeclaration | unknown | disputed
  deriving Repr

structure Reply where
  contract : WorkRef
  submission : String
  id : String
  sender : String
  recipient : String
  delivered : Observation
  kind : ResponseKind
  concerningThisProposal : Evidence := .unknown
  definitiveRefusalForThisReview : Evidence := .unknown
  deriving Repr

def Reply.timely (a : Reply) (b : Presentation) (p : Project) (endAt : Tick) (source : String) : Guard := .all [
  (if a.submission.isEmpty || a.id.isEmpty then gap source "Die Erklärung und ihr Unterlagensatz sind identifiziert"
   else .check "Erklärung gehört zu diesem Vertrag, dieser Vorlage, dem Besteller und dem Unternehmer"
    (a.contract == p.review.ref && a.submission == b.id &&
      a.sender == p.review.ref.customer && a.recipient == p.review.ref.contractor)),
  (if a.id == b.id then fact source
    "Die Vorlage des Unternehmers und die Erklärung des Bestellers tragen dieselbe Vorgangskennung" .disputed
   else .top),
  a.delivered.seen p.review.asOf "Erklärung des Bestellers zu den Unterlagen ist zugegangen" [source],
  ServiceContractDuration.dates b.provided a.delivered Moment.noLaterThan source "Die Erklärung folgt auf die Unterlagen",
  fact source "Die Erklärung betrifft tatsächlich die vorgelegten Unterlagen" a.concerningThisProposal,
  match a.delivered.when?.bind Moment.tick? with
  | some receipt => .check "Die zugeordnete Erklärung ist spätestens zur geprüften Zeit zugegangen" (receipt ≤ endAt)
  | none => gap source "Wirklicher Zugang der Erklärung ist zeitlich festgestellt"]

def Reply.refused (a : Reply) (b : Presentation) (p : Project) (atTime : Tick) : Guard := .all [
  a.timely b p atTime refusalSource,
  match a.kind with
  | .rejects => fact refusalSource "Es handelt sich zum Prüfzeitpunkt um eine rechtlich maßgebliche Verweigerung der Zustimmung"
      a.definitiveRefusalForThisReview
  | .disputed => fact refusalSource "Inhalt der Antwort zu den Unterlagen ist streitig" .disputed
  | .unknown => gap refusalSource "Rechtlicher Inhalt der Antwort ist festgestellt"
  | _ => fact refusalSource "Der Besteller verweigert die Zustimmung zu dieser Vorlage" .no]

structure ResponseFile where
  contract : WorkRef
  submission : String
  replies : List Reply
  closedThrough : Datum Tick
  containsAllResponsesThroughBoundary : Evidence := .unknown
  deriving Repr

def ResponseFile.bound (h : ResponseFile) (b : Presentation) (p : Project) : Guard := .all [
  .check "Erklärungsakte betrifft diesen Besteller und denselben Unterlagensatz" (h.contract == p.review.ref && h.submission == b.id),
  if (h.replies.map (·.id)).Nodup then .top
  else fact silenceSource "Mehrere erfasste Erklärungen tragen dieselbe Kennung" .disputed]

def ResponseFile.noTimelyReply (h : ResponseFile) (b : Presentation) (p : Project) (endAt : Tick) : Guard :=
  let closure := h.closedThrough.checked "Vollständigkeit der Akte reicht bis zur Fristgrenze" [silenceSource] fun checked =>
    match p.review.asOf.tick? with
    | some now =>
      if endAt ≤ checked && checked ≤ now then
        fact silenceSource "Eine weitere fristgerechte Erklärung ist zugegangen"
          (absentEvidence h.containsAllResponsesThroughBoundary)
      else gap silenceSource "Die vollständige Erklärungsakte reicht bis zur Fristgrenze"
    | none => gap silenceSource "Prüfzeit der abgeschlossenen Erklärungsakte ist festgestellt"
  .all [h.bound b p,.deny (.any (h.replies.map (·.timely b p endAt silenceSource) ++ [closure]))]

structure ContractorRight where
  preliminary : Preliminary
  submission : Presentation
  response : ResponseFile
  opportunity : ConsentOpportunity
  deriving Repr

def ContractorRight.canSetPeriod (c : ContractorRight) (p : Project) : Guard :=
  c.submission.qualified c.preliminary p

def ContractorRight.distinctNoticeAndReply (c : ContractorRight) (p : Project) : Guard :=
  let demand := c.opportunity
  let identifiesActualDemand :=
    demand.contract == p.review.ref && demand.submission == c.submission.id &&
    demand.issuer == p.review.ref.contractor && demand.recipient == p.review.ref.customer &&
    !demand.demandId.isEmpty &&
    (demand.delivered.seen p.review.asOf "Zugeordnete Fristsetzung" [timeSource]).established
  let denotesReply (a : Reply) :=
    a.contract == p.review.ref && a.submission == c.submission.id &&
    a.sender == p.review.ref.customer && a.recipient == p.review.ref.contractor && a.id == demand.demandId &&
    (a.delivered.seen p.review.asOf "Zugeordnete Antwort des Bestellers" [refusalSource]).established
  if identifiesActualDemand && c.response.replies.any denotesReply then
    fact refusalSource "Die Fristsetzung des Unternehmers und die Erklärung des Bestellers tragen dieselbe Kennung" .disputed
  else .top

def ContractorRight.afterRefusal (c : ContractorRight) (p : Project) (atTime : Tick) : Guard := .all [
  c.canSetPeriod p,c.response.bound c.submission p,c.distinctNoticeAndReply p,
  .any (c.response.replies.map (·.refused c.submission p atTime) ++ [
    c.response.closedThrough.checked "Erklärungsakte bis zur Prüfung der Verweigerung ist vollständig" [refusalSource] fun checked =>
      match p.review.asOf.tick? with
      | some now =>
        if atTime ≤ checked && checked ≤ now then
          fact refusalSource "Die vollständige Erklärungsakte enthält eine weitere Verweigerung"
            (absentEvidence c.response.containsAllResponsesThroughBoundary)
        else gap refusalSource "Die Erklärungsakte reicht bis zur Kündigung"
      | none => gap refusalSource "Prüfzeit der Erklärungsakte ist festgestellt"])]

def ContractorRight.afterSilence (c : ContractorRight) (p : Project) (atTime : Tick) : Guard := .all [
  c.opportunity.given c.preliminary c.submission p,c.distinctNoticeAndReply p,
  c.opportunity.lastTimely.checked "Ablauf der Zustimmungsfrist" [silenceSource] fun endAt =>
    .all [.check "Bei Zugang der Kündigung ist die Frist abgelaufen" (endAt < atTime),
      c.response.noTimelyReply c.submission p endAt]]

inductive Entitlement where
  | customer (right : CustomerRight)
  | contractor (right : ContractorRight)
  deriving Repr

def Entitlement.appliesTo (h : Entitlement) (p : Project) (sender : String) (atTime : Tick) : Guard :=
  match h with
  | .customer right =>
    .all [.check "Die Kündigung stammt vom Besteller" (sender == p.review.ref.customer),right.available p atTime]
  | .contractor right => .all [.check "Die Kündigung stammt vom Unternehmer" (sender == p.review.ref.contractor),
      .any [right.afterRefusal p atTime,right.afterSilence p atTime]]

structure SpecialTermination where
  notice : Notice
  document : Document
  entitlement : Entitlement
  forForm : Correspondence
  usesThisSpecialRight : Evidence := .unknown
  deriving Repr

def SpecialTermination.operative (k : SpecialTermination) (p : Project) : Guard := .all [
  p.applies,
  .check "Die geprüfte Sonderkündigung erfasst den bezeichneten Vertrag" (k.notice.key.part == .whole),
  fact feeSource "Die Erklärung übt gerade dieses Sonderkündigungsrecht aus" k.usesThisSpecialRight,
  .check "Die zugeordnete gesetzliche Schriftform wird über § 650h geprüft" (k.forForm.provision.number == "650h"),
  k.forForm.applies p,
  k.document.forNotice k.notice (.architecture p.review.ref p.site.id .yes p.contractCoversPlanningOrSupervisionForThisSite)
    p.review,
  (k.notice.effect p.review feeSource).1,
  match (k.notice.receipt p.review feeSource).2 with
  | some received => k.entitlement.appliesTo p k.notice.sender received
  | none => gap customerSource "Kündigungszugang zur Prüfung des Sonderkündigungsrechts ist festgestellt"]

structure RenderedFee where
  contract : WorkRef
  termination : String
  fee : String
  cessation : Tick
  contractFeeForServicesRendered : Datum Nat
  amountsCoverOnlyPerformanceUntilCessation : Evidence := .unknown
  deriving Repr

def RenderedFee.limited (f : RenderedFee) (k : SpecialTermination) (p : Project) : Guard := .all [
  k.operative p,
  .check "Vergütung wird für dieselbe Kündigung und ihren tatsächlichen Beendigungszeitpunkt geprüft"
    (f.contract == p.review.ref && f.termination == k.notice.id && !f.fee.isEmpty &&
      (k.notice.effect p.review feeSource).2 == some f.cessation)]

def RenderedFee.amount (f : RenderedFee) (k : SpecialTermination) (p : Project) : Option Nat :=
  if (f.limited k p).established && f.amountsCoverOnlyPerformanceUntilCessation == .yes then
    f.contractFeeForServicesRendered.value?
  else none

end GermanLegalLean.BGB.ArchitectEngineerTermination
