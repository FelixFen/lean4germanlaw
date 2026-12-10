import GermanLegalLean.Statutes.BGB.ServiceNoticePeriods

namespace GermanLegalLean.BGB.ExtraordinaryServiceTermination

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open ServiceContractDuration (Review Notice dates fact gap)
open ServiceNoticePeriods (EmploymentFormReview)

abbrev importantSource := "bgb.626.1.1.immediate-termination-after-balancing-important-cause"
abbrev deadlineSource := "bgb.626.2.1.exercise-within-two-weeks"
abbrev knowledgeSource := "bgb.626.2.2.earliest-relevant-knowledge-starts-period"
abbrev reasonsSource := "bgb.626.2.3.give-reasons-in-writing-without-delay-on-request"
abbrev trustSource := "bgb.627.1.1.ending-confidential-higher-level-service-without-important-cause"
abbrev substituteSource := "bgb.627.2.1.leave-time-to-replace-services"
abbrev untimelyCauseSource := "bgb.627.2.1.important-cause-for-ill-timed-termination"
abbrev illTimedLossSource := "bgb.627.2.2.damages-for-unjustified-ill-timed-termination"

structure TerminationKey where
  ref : ServiceRef
  noticeId : String
  actor : String
  deriving Repr, BEq

structure TerminationReview where
  relationship : Review
  notice : Notice
  received : Moment
  otherNamedSpecialRestrictionsResolved : Evidence := .unknown
  agreedFormForOtherServicesObserved : Evidence := .unknown
  deriving Repr

def TerminationReview.key (r : TerminationReview) : TerminationKey :=
  ⟨r.relationship.agreement.ref,r.notice.id,r.notice.sender⟩

def TerminationReview.inScope (r : TerminationReview) (source : String) : Guard :=
  let (access,tick) := r.notice.accessed r.relationship source
  .all [access,
    .check "Es geht um die bezeichnete einseitige Kündigung" (r.notice.form == .termination),
    match tick,r.received.tick? with
    | some actual,some file =>
      if actual == file then .top else fact source "Zugangszeit ist für dieselbe Kündigung widersprüchlich" .disputed
    | _,_ => gap source "Zugang der konkreten Kündigung ist zeitlich eingeordnet"]

def TerminationReview.formSatisfied (r : TerminationReview) (source : String) : Guard :=
  let employment : EmploymentFormReview := ⟨r.relationship,r.notice⟩
  .any [employment.writingObserved,
    .all [r.relationship.otherService source,
      fact source "Für dieses andere Dienstverhältnis maßgebliche Formanforderungen sind erfüllt"
        r.agreedFormForOtherServicesObserved]]

def TerminationReview.otherConditions (r : TerminationReview) (source : String) : Guard :=
  .all [r.formSatisfied source,
    fact source "Gesondert einschlägige Kündigungsbeschränkungen sind für den konkreten Vorgang geprüft"
      r.otherNamedSpecialRestrictionsResolved]

inductive ContinuationHorizon where
  | ordinaryNoticeEnds (firstAfter : Moment) (legallyControlling : Evidence)
  | agreedEnd (firstAfter : Moment) (legallyControlling : Evidence)
  | unknown | disputed
  deriving Repr

def ContinuationHorizon.qualifies (h : ContinuationHorizon) (r : TerminationReview) : Guard :=
  let start := r.received
  match h with
  | .ordinaryNoticeEnds ending factually => .all [
      fact importantSource "Der rechtlich maßgebliche Ablauf der ordentlichen Kündigungsfrist ist bestimmt" factually,
      .check "Der Vergleich betrifft eine Fortsetzung über den Zugang der Kündigung hinaus" (ServiceContractDuration.earlier start ending)]
  | .agreedEnd ending factually => .all [
      fact importantSource "Das rechtlich maßgebliche vereinbarte Dienstende ist bestimmt" factually,
      .check "Der Vergleich betrifft eine Fortsetzung über den Zugang der Kündigung hinaus" (ServiceContractDuration.earlier start ending)]
  | .unknown => gap importantSource "Fallbezogener Zeitraum einer zumutbaren Fortsetzung ist bestimmt"
  | .disputed => fact importantSource "Der maßgebliche Fortsetzungszeitraum ist streitig" .disputed

structure CauseReview where
  key : TerminationKey
  matter : String
  decisiveFactsObserved : Observation
  factsSupportAnImportantCause : Evidence := .unknown
  fullCaseCircumstancesAssessed : Evidence := .unknown
  balancedInterestsOfBothParties : Evidence := .unknown
  continuationNotReasonablyPossible : Evidence := .unknown
  horizon : ContinuationHorizon := .unknown
  deriving Repr

def CauseReview.supported (c : CauseReview) (r : TerminationReview) : Guard :=
  if c.key != r.key then gap importantSource "Kündigungsgrund betrifft dieselbe Erklärung und den Kündigenden"
  else .all [r.inScope importantSource,
    .check "Die kündigungsrechtlich zu beurteilenden Tatsachen sind konkret bezeichnet" !c.matter.isEmpty,
    c.decisiveFactsObserved.seen r.relationship.agreement.asOf "Kündigungstatsachen sind eingetreten" [importantSource],
    dates c.decisiveFactsObserved (.occurred r.received) Moment.noLaterThan importantSource
      "Die zugeordneten Tatsachen liegen spätestens bei Zugang der Kündigung vor",
    c.horizon.qualifies r,
    fact importantSource "Die bezeichneten Tatsachen kommen rechtlich als wichtiger Grund in Betracht" c.factsSupportAnImportantCause,
    fact importantSource "Alle rechtlich bedeutsamen Umstände dieses Einzelfalls sind berücksichtigt" c.fullCaseCircumstancesAssessed,
    fact importantSource "Die Interessen beider Parteien sind bezogen auf den einschlägigen Zeitraum abgewogen" c.balancedInterestsOfBothParties,
    fact importantSource "Die Fortsetzung bis zu diesem ordentlichen oder vereinbarten Ende ist der kündigenden Partei unzumutbar"
      c.continuationNotReasonablyPossible]

structure KnowledgeFile where
  key : TerminationKey
  matter : String
  knownBy : String
  earliestSufficientKnowledge : Observation
  genuinelyAllDecisiveFactsKnown : Evidence := .unknown
  firstRelevantKnowledgeEstablished : Evidence := .unknown
  place : String
  correctPlaceForDeadline : Evidence := .unknown
  calendar : Deadlines.Holidays := []
  deriving Repr

def KnowledgeFile.anchors (k : KnowledgeFile) (c : CauseReview) (r : TerminationReview) : Guard :=
  if k.key != r.key || k.key != c.key || k.matter != c.matter then
    gap knowledgeSource "Kenntnisbefund betrifft dieselbe Kündigung und dieselben maßgeblichen Tatsachen"
  else .all [r.inScope knowledgeSource,
    .check "Der Kündigungsberechtigte ist die Person, der die Kenntnis zugeordnet ist" (k.knownBy == r.notice.sender),
    k.earliestSufficientKnowledge.seen r.relationship.agreement.asOf
      "Die kündigende Partei hat hinreichende Kenntnis erlangt" [knowledgeSource],
    dates c.decisiveFactsObserved k.earliestSufficientKnowledge Moment.noLaterThan knowledgeSource
      "Rechtlich ausreichende Kenntnis bezieht sich auf feststehende maßgebende Tatsachen",
    fact knowledgeSource "Kenntnis deckt die rechtlich kündigungsmaßgeblichen Tatsachen" k.genuinelyAllDecisiveFactsKnown,
    fact knowledgeSource "Der früheste rechtlich maßgebliche Kenntniszeitpunkt ist bestimmt" k.firstRelevantKnowledgeEstablished]

def KnowledgeFile.firstAfter (k : KnowledgeFile) (c : CauseReview) (r : TerminationReview) : Option Moment := do
  if !(k.anchors c r).established || k.place.isEmpty || k.correctPlaceForDeadline != .yes then none
  else do
    let know ← k.earliestSufficientKnowledge.when?
    let day ← (Deadlines.evaluate .statute
      (.period know.day .event (.weeks 2) (.declaration (some k.place))) k.calendar).firstAfter?
    return ⟨day,0⟩

def KnowledgeFile.unshiftedFirstAfter (k : KnowledgeFile) : Option Moment := do
  let know ← k.earliestSufficientKnowledge.when?
  let endDay ← (Deadlines.periodEnd know.day .event (.weeks 2)).toOption
  return ⟨endDay.lastDay.addDays 1,0⟩

def KnowledgeFile.within (k : KnowledgeFile) (c : CauseReview) (r : TerminationReview) : Guard :=
  .all [k.anchors c r,
    dates k.earliestSufficientKnowledge (.occurred r.received) Moment.noLaterThan deadlineSource
      "Die Kündigung liegt seit dem frühesten maßgeblichen Kenntniszeitpunkt",
    match k.firstAfter c r with
    | some boundary => .check s!"Kündigungszugang liegt vor der ersten Zeit nach Fristablauf {boundary.display}"
        (ServiceContractDuration.earlier r.received boundary)
    | none =>
      if k.unshiftedFirstAfter.any (ServiceContractDuration.earlier r.received) then
        .check "Der Zugang liegt bereits innerhalb der unverschobenen Zweiwochenfrist" true
      else gap deadlineSource "Für den Grenzfall ist der örtliche Kalender des rechtlich maßgeblichen Fristendes geklärt"]

structure ForCause where
  review : TerminationReview
  cause : CauseReview
  timeLimit : KnowledgeFile
  deriving Repr

def ForCause.core (x : ForCause) : Guard :=
  .all [x.cause.supported x.review,x.timeLimit.within x.cause x.review]

def ForCause.effect (x : ForCause) : Guard :=
  .all [x.core,x.review.otherConditions importantSource]

structure ReasonDemand where
  key : TerminationKey
  id : String
  demander : String
  addressedTo : String
  received : Observation
  asksTheGroundForThisTermination : Evidence := .unknown
  deriving Repr

def ReasonDemand.requiresResponse (d : ReasonDemand) (x : ForCause) : Guard :=
  let r := x.review
  if d.key != r.key || d.addressedTo != r.notice.sender || d.demander != r.notice.recipient then
    gap reasonsSource "Verlangen gehört zu dieser Kündigung und den konkreten Parteien"
  else .all [r.inScope reasonsSource,
    .check "Bezeichnetes Verlangen bezieht sich auf die geprüfte Kündigung" !d.id.isEmpty,
    d.received.seen r.relationship.agreement.asOf "Das Verlangen ist der kündigenden Partei zugegangen" [reasonsSource],
    fact reasonsSource "Das konkrete Verlangen bezieht sich auf den Kündigungsgrund" d.asksTheGroundForThisTermination]

structure ReasonResponse where
  key : TerminationKey
  demandId : String
  byPerson : String
  toPerson : String
  received : Observation
  contentStatesActualReason : Evidence := .unknown
  promptlyGivenAfterDemand : Evidence := .unknown
  written : Form.Facts := {}
  deriving Repr

def ReasonResponse.complies (p : ReasonResponse) (d : ReasonDemand) (x : ForCause) : Guard :=
  let r := x.review
  if p.key != d.key || p.demandId != d.id || p.byPerson != d.addressedTo || p.toPerson != d.demander then
    gap reasonsSource "Auskunft gehört genau zu diesem Verlangen und den bezeichneten Beteiligten"
  else .all [d.requiresResponse x,
    p.received.seen r.relationship.agreement.asOf "Die schriftliche Angabe des Grundes ist zugegangen" [reasonsSource],
    dates d.received p.received Moment.noLaterThan reasonsSource "Angabe des Kündigungsgrunds folgt dem Verlangen",
    .check "Geprüft wird die Form der einseitigen Mitteilung" (!p.written.declarations.isContract),
    Form.writtenForm p.written,
    fact reasonsSource "Der nachgewiesen einschlägige Kündigungsgrund wurde mitgeteilt" p.contentStatesActualReason,
    fact reasonsSource "Die Mitteilung erfolgte bezogen auf das Verlangen unverzüglich" p.promptlyGivenAfterDemand]

structure HighTrustService where
  key : TerminationKey
  review : TerminationReview
  higherCategoryOfServices : Evidence := .unknown
  usuallyEntrustedBySpecialConfidence : Evidence := .unknown
  permanent : Evidence := .unknown
  fixedPayments : Evidence := .unknown
  deriving Repr

def HighTrustService.inScope (x : HighTrustService) : Guard :=
  if x.key != x.review.key then gap trustSource "Dienstleistungs- und Vertrauensbefund gehört zu dieser Kündigung"
  else .all [x.review.inScope trustSource,x.review.relationship.otherService trustSource,
    fact trustSource "Die versprochenen konkreten Dienste sind höherer Art" x.higherCategoryOfServices,
    fact trustSource "Solche Dienste werden typischerweise aufgrund besonderen Vertrauens übertragen" x.usuallyEntrustedBySpecialConfidence,
    .deny (.all [fact trustSource "Das maßgebliche Dienstverhältnis ist dauernd" x.permanent,
      fact trustSource "Die Person hat im maßgeblichen Dienstverhältnis feste Bezüge" x.fixedPayments])]

def HighTrustService.exercised (x : HighTrustService) : Guard :=
  .all [x.inScope,x.review.otherConditions trustSource]

structure ReplacementAccess where
  key : TerminationKey
  recipientCanActuallySecureOtherServices : Evidence := .unknown
  importantGroundEvenForIllTiming : Evidence := .unknown
  deriving Repr

def ReplacementAccess.scope (d : ReplacementAccess) (x : HighTrustService) (source : String) : Guard :=
  if d.key != x.key then gap source "Anderweitige Beschaffung gehört zur konkret erklärten Kündigung"
  else .all [x.exercised,
    .check "Die Beschränkung betrifft eine Kündigung durch die dienstverpflichtete Partei"
      (x.review.notice.sender == x.review.relationship.agreement.ref.provider)]

def ReplacementAccess.canSecure (d : ReplacementAccess) : Guard :=
  fact substituteSource "Der Dienstberechtigte kann rechtzeitig anderweitig Dienste erhalten" d.recipientCanActuallySecureOtherServices

def ReplacementAccess.excuses (d : ReplacementAccess) : Guard :=
  fact untimelyCauseSource "Ein wichtiger Grund rechtfertigt gerade die Kündigung zur Unzeit" d.importantGroundEvenForIllTiming

def ReplacementAccess.permitted (d : ReplacementAccess) (x : HighTrustService) : Guard :=
  .all [d.scope x substituteSource,.any [d.canSecure,d.excuses]]

def ReplacementAccess.unjustifiedIllTiming (d : ReplacementAccess) (x : HighTrustService) : Guard :=
  .all [d.scope x illTimedLossSource,.deny d.canSecure,.deny d.excuses]

structure IllTimedLoss where
  key : TerminationKey
  claimant : String
  event : Observation
  legallyAttributableLossFromIllTiming : Evidence := .unknown
  deriving Repr

def IllTimedLoss.mustCompensate (loss : IllTimedLoss) (x : HighTrustService) (d : ReplacementAccess) : Guard :=
  let r := x.review
  if loss.key != x.key || loss.claimant != r.relationship.agreement.ref.recipient then
    gap illTimedLossSource "Geltend gemachter Schaden gehört zum betroffenen Dienstberechtigten und zur bezeichneten Kündigung"
  else .all [d.unjustifiedIllTiming x,
    loss.event.seen r.relationship.agreement.asOf "Der konkrete Schaden ist tatsächlich eingetreten" [illTimedLossSource],
    dates (.occurred r.received) loss.event Moment.noLaterThan illTimedLossSource
      "Der geltend gemachte Schaden liegt nach Zugang der Kündigung",
    fact illTimedLossSource "Gerade die unzeitige Kündigung war für den geltend gemachten Schaden ursächlich"
      loss.legallyAttributableLossFromIllTiming]

end GermanLegalLean.BGB.ExtraordinaryServiceTermination
