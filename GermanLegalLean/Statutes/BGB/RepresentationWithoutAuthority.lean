import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Contracts

namespace GermanLegalLean.BGB.RepresentationWithoutAuthority

private def proofId := "bgb.174.1.document-rejection"
private def noticeId := "bgb.174.2.prior-notification"
private def returnId := "bgb.175.1.return-and-no-retention"
private def publicationId := "bgb.176.1.1.publication"
private def monthId := "bgb.176.1.2.one-month"
private def publicationCourtId := "bgb.176.2.1.publication-court"
private def noRevocationId := "bgb.176.3.1.not-revocable"
private def ratificationId := "bgb.177.1.1.approval-dependency"
private def requestId := "bgb.177.2.1.request-and-recipients"
private def deadlineId := "bgb.177.2.2.two-weeks-and-refusal"
private def withdrawalId := "bgb.178.1.counterparty-withdrawal"
private def withdrawalRecipientId := "bgb.178.2.withdrawal-recipient"
private def choiceId := "bgb.179.1.1.performance-or-damages"
private def relianceId := "bgb.179.2.1.reliance-damages-and-cap"
private def knowledgeId := "bgb.179.3.1.counterparty-knowledge"
private def minorId := "bgb.179.3.2.limited-representative"
private def outgoingId := "bgb.180.1.unilateral-prohibition"
private def outgoingExceptionsId := "bgb.180.2.outgoing-exceptions"
private def incomingExceptionId := "bgb.180.3.incoming-exception"
private def selfDealingId := "bgb.181.1.self-dealing-and-exceptions"
private def consentRecipientId := "bgb.182.1.1.consent-recipients"
private def consentFormId := "bgb.182.2.1.no-same-form"
private def unilateralProofId := "bgb.182.3.1.rejection-cross-reference"
private def revocabilityId := "bgb.183.1.prior-consent-and-revocation"
private def revocationRecipientId := "bgb.183.2.revocation-recipients"
private def retroactivityId := "bgb.184.1.1.later-approval-and-retroactivity"
private def protectedDispositionId := "bgb.184.2.1.protected-dispositions"
private def priorOwnerConsentId := "bgb.185.1.1.authorized-disposition-by-consent"
private def curesId := "bgb.185.2.1.ratification-acquisition-inheritance"
private def earlierDispositionId := "bgb.185.2.2.earlier-incompatible-disposition"

structure Context where
  id : String
  description : String
  subject : String
  asOf : Tick
  applicableText : Evidence := .unknown
  deriving Repr

def Context.guard (c : Context) : Guard := .all [
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText,
  .check "Ausgewählter Gegenstand ist eindeutig bezeichnet" (!c.subject.isEmpty)]

def Context.branch (c : Context) (id : String) (refs : List String) (outcome : String)
    (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨id, refs, c.subject, outcome, .all [c.guard, guard], eventAt⟩

def Context.asCase (c : Context) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap fun b => b.guard.premises).eraseDups
  let issues := issues ++ if premises.any (fun p => p.evidence == .disputed) then
    ["Mindestens ein Merkmal ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

structure Occurrence where
  time : Option Tick := none
  occurred : Evidence := .unknown
  deriving Repr

def Occurrence.known (t : Tick) : Occurrence := ⟨some t, .yes⟩
def Occurrence.absent : Occurrence := ⟨none, .no⟩

def Occurrence.by (o : Occurrence) (time : Tick) (label : String) (refs : List String) : Guard :=
  .all [.fact label o.occurred refs,
    match o.time with
    | some t => .check s!"{label} bei t={t} bis t={time}" (t ≤ time)
    | none => .fact (label ++ " zeitlich festgestellt") .unknown refs]

/-- `actor` ist in den Vollmachts- und Vertretungsfällen der Vollmachtgeber
    beziehungsweise Vertretene. Der Empfänger eines einseitigen Geschäfts wird fallbezogen bestimmt. -/
structure ScopedMessage where
  subject : String
  message : Communication
  deriving Repr

def ScopedMessage.guard (m : ScopedMessage) (subject label : String) (cutoff : Tick)
    (refs : List String) : Guard := .all [
  m.message.stamp.guard (label ++ " " ++ m.message.id) cutoff,
  .check (label ++ " betrifft den ausgewählten Gegenstand") (m.subject == subject && !m.message.id.isEmpty),
  .fact (label ++ " durch einen in seiner Rolle befugten Absender") m.message.actorAuthorized refs]

private def omission (label : String) (closed : Evidence) (refs : List String) : Guard :=
  .fact label (absentEvidence closed) refs

namespace Document

structure Facts where
  context : Context
  powerId : String
  actAt : Tick
  unilateralToOther : Evidence := .unknown
  authorizedAgent : Evidence := .unknown
  documentShown : Evidence := .unknown
  rejection : Option ScopedMessage := none
  rejectionClosed : Evidence := .unknown
  rejectionWithoutCulpableDelay : Evidence := .unknown
  rejectionBasedOnMissingDocument : Evidence := .unknown
  principalNotice : Option ScopedMessage := none
  noticeClosed : Evidence := .unknown
  lateNoticeEligible : Evidence := .unknown
  deriving Repr

def Facts.act (f : Facts) : Guard := .all [
  .check "Betrachtete Vollmacht bezeichnet" (!f.powerId.isEmpty),
  .check s!"Vornahme des Rechtsgeschäfts bei t={f.actAt} bis zum Bezugspunkt" (f.actAt ≤ f.context.asOf),
  .fact "Einseitiges Rechtsgeschäft gegenüber einem anderen" f.unilateralToOther [proofId],
  .fact "Handelnder ist Bevollmächtigter für dieses Geschäft" f.authorizedAgent [proofId]]

def Facts.rejectionGuard (f : Facts) : Guard := match f.rejection with
  | none => omission "Zurückweisung wegen fehlender Urkunde" f.rejectionClosed [proofId]
  | some r => .all [
    r.guard f.context.subject "Zurückweisung" f.context.asOf [proofId],
    .check "Empfänger des Geschäfts weist gegenüber dem Bevollmächtigten oder Vollmachtgeber zurück"
      (r.message.fromRole == .counterparty && (r.message.toRole == .representative || r.message.toRole == .actor)),
    .check "Zurückweisung nach oder bei Vornahme" (f.actAt ≤ r.message.stamp.time),
    .fact "Zurückweisung gerade wegen fehlender Urkunde" f.rejectionBasedOnMissingDocument [proofId],
    .fact "Zurückweisung unverzüglich" f.rejectionWithoutCulpableDelay [proofId, "bgb.121.1.1.unverzueglich"]]

def Facts.priorNotice (f : Facts) : Guard := match f.principalNotice with
  | none => omission "Vollmachtgeber hat die Empfängerperson zuvor in Kenntnis gesetzt" f.noticeClosed [noticeId]
  | some m =>
    let rejectionAt := (f.rejection.map (·.message.stamp.time)).getD f.context.asOf
    .all [m.guard f.powerId "Kenntnissetzung über die ausgewählte Vollmacht" rejectionAt [noticeId],
      .check "Kenntnissetzung geht vom Vollmachtgeber an den Empfänger des Geschäfts"
        (m.message.fromRole == .actor && m.message.toRole == .counterparty),
      if f.rejection.isSome && m.message.stamp.time == rejectionAt then
        .fact "Kenntnissetzung liegt vor der gleich datierten Zurückweisung" .unknown [noticeId]
      else .top,
      if m.message.stamp.time ≤ f.actAt then .top else
        .atom ⟨"Kenntnissetzung nach Vornahme trägt den Ausschluss in dieser konkreten Falllage",
          f.lateNoticeEligible, .interpretation, [noticeId]⟩]

def Facts.findings (f : Facts) : List (Branch String) :=
  let missing := Guard.deny (.fact "Einschlägige Vollmachtsurkunde bei Vornahme vorgelegt" f.documentShown [proofId])
  let rejected := Guard.all [f.act, missing, f.rejectionGuard]
  let time := f.rejection.map (·.message.stamp.time)
  [f.context.branch "rejected-for-missing-authority-deed" [proofId, noticeId]
    "Das einseitige Rechtsgeschäft ist durch die einschlägige Zurückweisung unwirksam."
    (.all [rejected, .deny f.priorNotice]) time,
   f.context.branch "prior-notice-bars-rejection" [noticeId, proofId]
    "Kenntnissetzung durch den Vollmachtgeber schließt diese Zurückweisung aus."
    (.all [rejected, f.priorNotice]) time]

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.asCase f.findings

structure ReturnFacts where
  context : Context
  hasAuthorityDeed : Evidence := .unknown
  powerExtinct : Occurrence := {}
  returnedToPrincipal : Occurrence := {}
  deriving Repr

def ReturnFacts.findings (f : ReturnFacts) : List (Branch String) :=
  let premise := Guard.all [
    .fact "Bevollmächtigter erhielt die ausgewählte Vollmachtsurkunde" f.hasAuthorityDeed [returnId],
    f.powerExtinct.by f.context.asOf "Die zugehörige Vollmacht ist erloschen" [returnId]]
  let service := f.returnedToPrincipal.by f.context.asOf "Ausgewählte Urkunde dem Vollmachtgeber zurückgegeben" [returnId]
  [f.context.branch "return-authority-deed" [returnId]
    "Nach Erlöschen besteht die Pflicht zur Rückgabe dieser Vollmachtsurkunde an den Vollmachtgeber."
    premise f.powerExtinct.time,
   f.context.branch "no-right-to-retain-deed" [returnId]
    "Für die Rückgabe der Vollmachtsurkunde steht dem Bevollmächtigten kein Zurückbehaltungsrecht zu."
    premise f.powerExtinct.time,
   f.context.branch "return-observed" [returnId] "Rückgabe der Urkunde ist als Ereignis festgestellt."
    (.all [premise, service]) f.returnedToPrincipal.time]

def ReturnFacts.toPackageCase (f : ReturnFacts) : PackageCase := f.context.asCase f.findings

structure PublicationFacts where
  context : Context
  qualifiedDeed : Evidence := .unknown
  declarationByPrincipal : Evidence := .unknown
  canRevokePower : Evidence := .unknown
  approvingCourt : String := ""
  isAmtsgericht : Evidence := .unknown
  generalForumInSameDistrict : Evidence := .unknown
  returnCourtWithoutAmountLimit : Evidence := .unknown
  courtApproval : Occurrence := {}
  publicationUnderZpo : Evidence := .unknown
  lastInsertion : Occurrence := {}
  firstAfterMonth : Option Tick := none
  monthBoundaryEstablished : Evidence := .unknown
  deriving Repr

def PublicationFacts.venue (f : PublicationFacts) (generalForum : Bool) : Guard := .all [
  .check "Bewilligendes Gericht bezeichnet" (!f.approvingCourt.isEmpty),
  .fact s!"{f.approvingCourt} ist Amtsgericht" f.isAmtsgericht [publicationCourtId],
  if generalForum then
    .fact "Allgemeiner Gerichtsstand des Vollmachtgebers liegt im Bezirk" f.generalForumInSameDistrict [publicationCourtId]
  else
    .fact "Amtsgericht für die Urkundenrückgabeklage ohne Rücksicht auf den Streitwert zuständig"
      f.returnCourtWithoutAmountLimit [publicationCourtId]]

def PublicationFacts.revocability (f : PublicationFacts) : Guard :=
  .fact "Vollmachtgeber kann die der Urkunde zugrunde liegende Vollmacht widerrufen"
    f.canRevokePower [noRevocationId]

def PublicationFacts.publication (f : PublicationFacts) : Guard := .all [
  .fact "Ausgewähltes Dokument ist Vollmachtsurkunde" f.qualifiedDeed [publicationId],
  .fact "Kraftloserklärung stammt vom Vollmachtgeber und betrifft diese Urkunde" f.declarationByPrincipal [publicationId],
  .any [f.venue true, f.venue false],
  f.courtApproval.by f.context.asOf "Veröffentlichung bewilligt" [publicationCourtId],
  .fact "Veröffentlicht nach ZPO-Vorschriften für öffentliche Zustellung einer Ladung"
    f.publicationUnderZpo [publicationId],
  f.lastInsertion.by f.context.asOf "Letzte Einrückung in die öffentlichen Blätter" [publicationId, monthId],
  match f.courtApproval.time, f.lastInsertion.time with
  | some a, some b => .check s!"Bewilligung t={a} vor oder bei letzter Einrückung t={b}" (a ≤ b)
  | _, _ => .fact "Zeitfolge von Bewilligung und Veröffentlichung festgestellt" .unknown [publicationId]]

def PublicationFacts.monthEnded (f : PublicationFacts) : Guard := .all [
  .fact "Erste Marke nach Ablauf eines Monats ab letzter Einrückung rechtlich bestimmt"
    f.monthBoundaryEstablished [monthId],
  match f.lastInsertion.time, f.firstAfterMonth with
  | some last, some endTime => .check s!"Letzte Einrückung t={last} und Monatsablauf t={endTime} bis zum Bezugspunkt"
      (last < endTime ∧ endTime ≤ f.context.asOf)
  | _, _ => .fact "Letzte Einrückung und Monatsende bestimmt" .unknown [monthId]]

def PublicationFacts.invalidationGuard (f : PublicationFacts) : Guard :=
  .all [f.publication, f.revocability, f.monthEnded]

/-- Nur belegte Kraftloserklärung gerade dieser Urkunde kann etwa in die
    Rechtsscheinprüfung nach § 172 übernommen werden. -/
def PublicationFacts.invalidationTime? (f : PublicationFacts) (deed : String) : Option Tick :=
  if f.context.subject == deed && (Guard.all [f.context.guard, f.invalidationGuard]).established then
    f.firstAfterMonth
  else none

theorem PublicationFacts.invalidationTime_sound (f : PublicationFacts) (deed : String) (time : Tick)
    (h : f.invalidationTime? deed = some time) :
    f.context.subject = deed ∧ f.context.guard.Holds true ∧ f.invalidationGuard.Holds true ∧
      f.firstAfterMonth = some time := by
  unfold invalidationTime? at h
  split at h
  · rename_i matched
    have facts : f.context.subject = deed ∧ (Guard.all [f.context.guard, f.invalidationGuard]).Holds true := by
      simpa only [Bool.and_eq_true, beq_iff_eq, Guard.established_iff] using matched
    exact ⟨facts.1, facts.2.1, facts.2.2, h⟩
  · contradiction

def PublicationFacts.findings (f : PublicationFacts) : List (Branch String) :=
  [f.context.branch "publication-venue-forum" [publicationCourtId]
    "Amtsgericht am allgemeinen Gerichtsstand des Vollmachtgebers zuständig."
    (f.venue true),
   f.context.branch "publication-venue-return" [publicationCourtId]
    "Amtsgericht für die Urkundenrückgabeklage unabhängig vom Streitwert zuständig."
    (f.venue false),
   f.context.branch "public-deed-invalidation-available" [publicationId, noRevocationId]
    "Der Vollmachtgeber kann die Urkunde durch öffentliche Bekanntmachung nach dem bezeichneten Verfahren für kraftlos erklären."
    (.all [.fact "Ausgewähltes Dokument ist Vollmachtsurkunde" f.qualifiedDeed [publicationId],
      f.revocability]),
   f.context.branch "deed-publication-completed" [publicationId, publicationCourtId]
    "Kraftloserklärung der Urkunde öffentlich nach dem bezeichneten Verfahren bekannt gemacht."
    f.publication f.lastInsertion.time,
   f.context.branch "authority-deed-declared-void" [publicationId, monthId, noRevocationId]
    "Kraftloserklärung der Urkunde wird mit Ablauf des Monats wirksam."
    f.invalidationGuard f.firstAfterMonth,
   f.context.branch "deed-invalidation-barred" [noRevocationId, publicationId]
    "Kraftloserklärung ist mangels Widerrufbarkeit der Vollmacht unwirksam."
    (.all [.fact "Ausgewähltes Dokument ist Vollmachtsurkunde" f.qualifiedDeed [publicationId],
      .fact "Vollmachtgeber erklärt gerade diese Urkunde für kraftlos" f.declarationByPrincipal [publicationId],
      .deny f.revocability])]

def PublicationFacts.toPackageCase (f : PublicationFacts) : PackageCase := f.context.asCase f.findings

end Document

namespace Deal

inductive Kind where
  | contract | outgoingUnilateral | incomingUnilateral
  deriving BEq, DecidableEq, Repr

inductive EventKind where
  | approves | refuses | withdraws
  deriving BEq, DecidableEq, Repr

structure Event where
  kind : EventKind
  declaration : ScopedMessage
  deriving Repr

def Event.time (e : Event) : Tick := e.declaration.message.stamp.time

structure Request where
  subject : String
  data : ApprovalRequest
  deriving Repr

structure LiabilityFacts where
  authorityProved : Evidence := .unknown
  representativeKnewDefect : Evidence := .unknown
  otherOughtToKnowDefect : Evidence := .unknown
  representativeLimited : Evidence := .unknown
  legalRepresentativeConsent : Evidence := .unknown
  relianceLossCaused : Evidence := .unknown
  relianceLoss : Option Nat := none
  performanceInterest : Option Nat := none
  deriving Repr

structure Facts where
  context : Context
  actAt : Tick
  kind : Kind
  qualifyingAct : Evidence := .unknown
  purportsToRepresent : Evidence := .unknown
  withoutAuthority : Evidence := .unknown
  authorityClaimed : Evidence := .unknown
  recipientObjected : Evidence := .unknown
  recipientAgreedToNoAuthority : Evidence := .unknown
  receiverAgreedToNoAuthority : Evidence := .unknown
  request : Option Request := none
  requestClosed : Evidence := .unknown
  events : List Event := []
  eventsClosed : Evidence := .unknown
  otherKnewDefect : Evidence := .unknown
  liability : LiabilityFacts := {}
  deriving Repr

private def strictlyOrdered : List Event → Bool
  | [] | [_] => true
  | first :: second :: rest => first.time < second.time && strictlyOrdered (second :: rest)

def Facts.chronology (f : Facts) : Bool := strictlyOrdered f.events &&
  f.events.all (fun e => f.actAt ≤ e.time && f.request.all (fun r => r.data.message.stamp.time != e.time))

def Facts.representation (f : Facts) : Guard := .all [
  .check s!"Geschäft bei t={f.actAt} bis zum Bezugspunkt" (f.actAt ≤ f.context.asOf),
  .fact "Vertrag oder bezeichnetes einseitiges Rechtsgeschäft im Übrigen vorgenommen"
    f.qualifyingAct [ratificationId, outgoingId],
  .fact "Handelnder tritt für den Vertretenen in angegebener Abgabe- oder Empfangsrolle auf"
    f.purportsToRepresent [ratificationId, outgoingId, incomingExceptionId],
  .fact "Für genau dieses Geschäft fehlt Vertretungsmacht einschließlich einschlägiger Rechtsscheingründe"
    f.withoutAuthority [ratificationId, outgoingId]]

def Facts.noObjection (f : Facts) : Guard := .all [
  .check "Einseitiges Geschäft wird durch Vertreter gegenüber anderem vorgenommen" (f.kind == .outgoingUnilateral),
  .fact "Vertreter behauptet Vertretungsmacht bei Vornahme" f.authorityClaimed [outgoingExceptionsId],
  .deny (.fact "Empfänger beanstandet die behauptete Vertretungsmacht bei Vornahme"
    f.recipientObjected [outgoingExceptionsId])]

def Facts.agreedOutgoing (f : Facts) : Guard := .all [
  .check "Einseitiges Geschäft wird durch Vertreter vorgenommen" (f.kind == .outgoingUnilateral),
  .fact "Empfänger ist mit Handeln ohne Vertretungsmacht einverstanden" f.recipientAgreedToNoAuthority [outgoingExceptionsId]]

def Facts.agreedIncoming (f : Facts) : Guard := .all [
  .check "Einseitiges Geschäft wird gegenüber Vertreter vorgenommen" (f.kind == .incomingUnilateral),
  .fact "Vertreter ohne Vertretungsmacht stimmt der Vornahme ihm gegenüber zu"
    f.receiverAgreedToNoAuthority [incomingExceptionId]]

def Facts.exception (f : Facts) : Guard := .any [f.noObjection, f.agreedOutgoing, f.agreedIncoming]

def Facts.unilateralRules (f : Facts) : List (Branch String) :=
  let g := f.representation
  [f.context.branch "unilateral-representation-inadmissible" [outgoingId, outgoingExceptionsId, incomingExceptionId]
    "Die Vertretung ohne Vertretungsmacht beim einseitigen Geschäft ist im geprüften Ausschnitt unzulässig."
    (.all [g, .check "Einseitiges Geschäft" (f.kind != .contract), .deny f.exception]) (some f.actAt),
   f.context.branch "unilateral-claimed-power-not-challenged" [outgoingExceptionsId]
    "Die Vorschriften über Verträge gelten entsprechend, weil die behauptete Vertretungsmacht bei Vornahme unbeanstandet blieb."
    (.all [g, f.noObjection]) (some f.actAt),
   f.context.branch "unilateral-outgoing-agreed" [outgoingExceptionsId]
    "Die Vorschriften über Verträge gelten entsprechend, weil der Empfänger mit dem Handeln ohne Vertretungsmacht einverstanden war."
    (.all [g, f.agreedOutgoing]) (some f.actAt),
   f.context.branch "unilateral-incoming-agreed" [incomingExceptionId]
    "Die Vorschriften über Verträge gelten entsprechend, weil der Vertreter der Vornahme ihm gegenüber zustimmte."
    (.all [g, f.agreedIncoming]) (some f.actAt)]

def Facts.initial (f : Facts) : Guard := .all [f.representation,
  .any [.check "Vertrag" (f.kind == .contract), f.exception],
  .check "Ereignisse des Geschäfts zeitlich eindeutig geordnet und nach oder bei Vornahme" f.chronology]

def Facts.requested (f : Facts) (t : Tick) : Guard := match f.request with
  | none => omission "Wirksame Aufforderung an den Vertretenen" f.requestClosed [requestId]
  | some q =>
    let m : ScopedMessage := ⟨q.subject, q.data.message⟩
    .all [m.guard f.context.subject "Aufforderung nach § 177 Abs. 2" t [requestId],
      .check "Der andere Teil fordert den Vertretenen nach Vertragsschluss auf"
        (m.message.fromRole == .counterparty && m.message.toRole == .actor && f.actAt < m.message.stamp.time),
      .fact "Aufforderung ist in dieser konkreten Verfahrenslage anwendbar" q.data.applicable [requestId]]

def Facts.firstAfterDeadline (f : Facts) : Option Tick := f.request.bind (·.data.firstAfterDeadline)

def Facts.deadlinePassed (f : Facts) (t : Tick) : Guard := .all [f.requested t,
  match f.request, f.firstAfterDeadline with
  | some q, some first => .all [
    .fact "Zweiwochenfrist ab Empfang der Aufforderung einschließlich ggf. § 193 rechtlich bestimmt"
      q.data.deadlineEstablished [deadlineId, "bgb.186.1.scope", "bgb.187.1.1.event-day",
        "bgb.188.2.1.weeks-and-months", "bgb.193.1.next-working-day"],
    .check s!"Erste Marke nach Ablauf der Zweiwochenfrist t={first} bis t={t}"
      (q.data.message.stamp.time < first ∧ first ≤ t)]
  | _, _ => .fact "Erstes Fristende nach Empfang der Aufforderung ermittelt" .unknown [deadlineId]]

def Facts.otherKnew (f : Facts) : Guard :=
  .fact "Der andere Teil kennt bei Abschluss den Mangel der Vertretungsmacht" f.otherKnewDefect
    [withdrawalId, knowledgeId]

def Facts.eventGuard (f : Facts) (e : Event) : Guard :=
  let m := e.declaration.message
  .all [e.declaration.guard f.context.subject "Ereignis in der Vertretungsspur" f.context.asOf
      [ratificationId, requestId, withdrawalId],
    match e.kind with
    | .withdraws => .all [.deny f.otherKnew,
      .check "Widerruf durch anderen Teil gegenüber Vertretenem oder Vertreter"
        (m.fromRole == .counterparty && (m.toRole == .actor || m.toRole == .representative))]
    | .approves | .refuses => .all [
      .check "Genehmigung oder Verweigerung stammt vom Vertretenen" (m.fromRole == .actor),
      .any [.check "Erklärung gegenüber dem anderen Teil" (m.toRole == .counterparty),
        .all [.deny (f.requested e.time), .check "Vor Aufforderung Erklärung gegenüber Vertreter"
          (m.toRole == .representative)]]]]

structure Terminal where
  event : Event
  enabled : Guard

def Facts.invalidated (f : Facts) (e : Event) (t : Tick) : Guard := match f.request with
  | none => .bottom
  | some r => .all [
    .check "Frühere Genehmigung oder Verweigerung gegenüber dem Vertreter"
      (e.kind != .withdraws && e.declaration.message.toRole == .representative &&
        e.time < r.data.message.stamp.time),
    f.requested t]

def Facts.live (f : Facts) (turn : Terminal) (t : Tick) : Guard := .all [
  .check s!"Ereignis bei t={turn.event.time} vor oder bei t={t}" (turn.event.time ≤ t),
  turn.enabled, .deny (f.invalidated turn.event t)]

def Facts.noTerminal (f : Facts) (turns : List Terminal) (t : Tick) : Guard := .all [
  .deny (omission "Weitere relevante Entscheidungen oder Widerrufe" f.eventsClosed [ratificationId, deadlineId]),
  .deny (.any (turns.map fun turn => f.live turn t))]

def Facts.replay (f : Facts) : List Terminal := f.events.foldl (fun past e =>
  past ++ [⟨e, .all [f.initial, f.eventGuard e, .deny (f.deadlinePassed e.time), f.noTerminal past e.time]⟩]) []

def Facts.deemedRefusal (f : Facts) (turns : List Terminal) : Guard := .all [f.initial,
  f.deadlinePassed f.context.asOf, f.noTerminal turns f.context.asOf]

def Facts.terminalRules (f : Facts) (turn : Terminal) : List (Branch String) :=
  let e := turn.event
  let names := [ratificationId, requestId, deadlineId, consentRecipientId]
  let id := e.declaration.message.id
  let now := f.live turn f.context.asOf
  let outcome := match e.kind with
    | .approves => f.context.branch ("approval-" ++ id) names
      "Genehmigung trägt die Bindung für und gegen den Vertretenen im geprüften Ausschnitt."
      now (some e.time)
    | .refuses => f.context.branch ("refusal-" ++ id) names
      "Genehmigung ausdrücklich verweigert. Das Geschäft wird für und gegen den Vertretenen aus diesem Weg nicht wirksam."
      now (some e.time)
    | .withdraws => f.context.branch ("withdrawal-" ++ id) [withdrawalId, withdrawalRecipientId]
      "Anderer Teil hat den Vertrag vor Genehmigung wirksam widerrufen."
      now (some e.time)
  if e.kind == .withdraws then [outcome] else
    [outcome, f.context.branch ("invalidated-by-request-" ++ id) [requestId]
      "Zuvor gegenüber dem Vertreter erklärte Entscheidung wird durch die wirksame Aufforderung unwirksam."
      (.all [turn.enabled, f.invalidated e f.context.asOf]) (f.request.map (·.data.message.stamp.time))]

def Facts.dealRules (f : Facts) (turns : List Terminal) : List (Branch String) :=
  let pending := Guard.all [f.initial, .deny (f.deadlinePassed f.context.asOf), f.noTerminal turns f.context.asOf]
  [f.context.branch "approval-pending" [ratificationId, requestId, deadlineId]
    "Wirksamkeit für und gegen den Vertretenen ist am Bezugspunkt von Genehmigung abhängig."
    pending (some f.context.asOf),
   f.context.branch "request-one-recipient" [requestId, deadlineId]
    "Nach Aufforderung des Vertretenen ist die Entscheidung nur gegenüber dem anderen Teil zulässig."
    (.all [f.initial, f.requested f.context.asOf]) (f.request.map (·.data.message.stamp.time)),
   f.context.branch "refusal-by-lapse" [deadlineId]
    "Mangels rechtzeitiger Genehmigung gilt diese mit Ablauf der Zweiwochenfrist als verweigert."
    (f.deemedRefusal turns) f.firstAfterDeadline,
   f.context.branch "withdrawal-available" [withdrawalId, withdrawalRecipientId]
    "Der andere Teil kann in der offenen Genehmigungsphase auch gegenüber dem Vertreter widerrufen."
    (.all [pending, .deny f.otherKnew]) (some f.context.asOf),
   f.context.branch "known-defect-bars-withdrawal" [withdrawalId]
    "Kenntnis des Mangels bei Abschluss schließt das Widerrufsrecht aus."
    (.all [pending, f.otherKnew]) (some f.context.asOf)] ++ turns.flatMap f.terminalRules

def Facts.refusal (f : Facts) (turns : List Terminal) : Guard :=
  .any (f.deemedRefusal turns :: (turns.filter (·.event.kind == .refuses)).map (fun turn => f.live turn f.context.asOf))

def Facts.liabilityRules (f : Facts) (turns : List Terminal) : List (Branch String) :=
  let l := f.liability
  let basis := Guard.all [f.initial, f.refusal turns,
    .deny (.fact "Vertreter hat Vertretungsmacht für dieses Geschäft nachgewiesen" l.authorityProved [choiceId])]
  let otherBadFaith := Guard.any [f.otherKnew,
    .fact "Der andere Teil musste den Mangel bei Abschluss kennen" l.otherOughtToKnowDefect [knowledgeId]]
  let minorExcluded := Guard.all [
    .fact "Vertreter bei Abschluss beschränkt geschäftsfähig" l.representativeLimited [minorId],
    .deny (.fact "Gesetzlicher Vertreter hat seinem Handeln zugestimmt" l.legalRepresentativeConsent [minorId])]
  let knew := Guard.fact "Vertreter kannte den Mangel der Vertretungsmacht bei Abschluss"
    l.representativeKnewDefect [relianceId]
  let liable := Guard.all [basis, .deny otherBadFaith, .deny minorExcluded]
  let limited := Guard.all [liable, .deny knew]
  let baseRules := [f.context.branch "liability-performance-or-damages" [choiceId, relianceId, knowledgeId, minorId]
    "Der Vertreter schuldet nach Wahl des anderen Teils Erfüllung oder Schadensersatz."
    (.all [liable, knew]),
   f.context.branch "liability-reliance-only" [choiceId, relianceId, knowledgeId, minorId]
    "Der Vertreter haftet nur für den Vertrauensschaden bis zum Interesse an der Vertragswirksamkeit."
    limited,
   f.context.branch "liability-barred-by-other-knowledge" [knowledgeId]
    "Kenntnis oder Kennenmüssen des anderen Teils schließt die Vertreterhaftung aus."
    (.all [basis, otherBadFaith]),
   f.context.branch "liability-barred-by-limited-capacity" [minorId]
    "Der beschränkt geschäftsfähige Vertreter haftet ohne Zustimmung seines gesetzlichen Vertreters nicht."
    (.all [basis, minorExcluded])]
  match l.relianceLoss, l.performanceInterest with
  | some loss, some interest => baseRules ++ [f.context.branch "reliance-damages-amount" [relianceId]
    s!"Ersatz in der angegebenen Geldeinheit: {min loss interest}. Vertrauensschaden {loss}, Wirksamkeitsinteresse {interest}."
    (.all [limited, .fact "Schaden beruht auf Vertrauen auf die Vertretungsmacht" l.relianceLossCaused [relianceId]])]
  | _, _ => baseRules

def Facts.findings (f : Facts) : List (Branch String) :=
  let turns := f.replay
  f.unilateralRules ++ f.dealRules turns ++ f.liabilityRules turns

def Facts.toPackageCase (f : Facts) : PackageCase :=
  f.context.asCase f.findings (if f.chronology then [] else
    ["Eingabeproblem: Entscheidung und Aufforderung oder mehrere Vorgänge teilen eine Zeitmarke oder liegen nicht in strikter Folge."])

end Deal

namespace SelfDealing

inductive Kind where
  | ownNameOnOtherSide | representsThirdOnOtherSide | neither
  deriving BEq, DecidableEq, Repr

structure Facts where
  context : Context
  actAt : Tick
  kind : Kind
  representsPrincipal : Evidence := .unknown
  permission : Evidence := .unknown
  exclusivelyPerformance : Evidence := .unknown
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [selfDealingId]
  let act := Guard.all [
    .fact "Handelnder nimmt dieses Geschäft im Namen des Vertretenen vor" f.representsPrincipal refs,
    .check "Geschäft mit sich im eigenen Namen oder als Vertreter eines Dritten" (f.kind != .neither),
    .check "Geschäft bis zum Bezugspunkt vorgenommen" (f.actAt ≤ f.context.asOf)]
  let permitted := Guard.fact "Vertreter ist dieses Insichgeschäft besonders gestattet" f.permission refs
  let performance := Guard.fact "Geschäft besteht ausschließlich in Erfüllung einer Verbindlichkeit"
    f.exclusivelyPerformance refs
  [f.context.branch "self-dealing-barred" refs "Dieses Insichgeschäft ist dem Vertreter nach § 181 untersagt."
    (.all [act, .deny permitted, .deny performance]) (some f.actAt),
   f.context.branch "self-dealing-permitted" refs "Gestattung beseitigt das Hindernis nach § 181 für dieses Geschäft."
    (.all [act, permitted]) (some f.actAt),
   f.context.branch "self-dealing-only-performance" refs
    "Die ausschließliche Erfüllung einer Verbindlichkeit fällt unter die Ausnahme zu § 181."
    (.all [act, performance]) (some f.actAt)]

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.asCase f.findings

end SelfDealing

namespace ThirdParty

inductive ActKind where
  | contract | directedUnilateral | other
  deriving BEq, DecidableEq, Repr

structure LaterDecision where
  received : ScopedMessage
  kind : DecisionKind
  differentEffectTime : Evidence := .unknown
  effectTimeSpecified : Option Tick := none
  deriving Repr

structure Facts where
  context : Context
  actAt : Tick
  kind : ActKind
  consentRequired : Evidence := .unknown
  scopedHistory : Evidence := .unknown
  history : ConsentHistory := {}
  decision : Option LaterDecision := none
  intermediate : List Disposition := []
  deriving Repr

def Facts.dependentAct (f : Facts) : Guard := .all [
  .check "Vertrag oder empfangsbedürftiges einseitiges Rechtsgeschäft" (f.kind != .other),
  .check "Zustimmender Dritter ist weder erster noch anderer Teil"
    (f.history.issuerRole != .actor && f.history.issuerRole != .counterparty),
  .check "Betrachtetes Geschäft bis zum Bezugspunkt vorgenommen" (f.actAt ≤ f.context.asOf),
  .fact "Wirksamkeit des Geschäfts hängt von Zustimmung eines Dritten ab" f.consentRequired [consentRecipientId]]

def Facts.historySelected (f : Facts) : Guard :=
  .fact "Die Einwilligungshistorie und ihre Erklärungen betreffen ausschließlich das gewählte Geschäft"
    f.scopedHistory [consentRecipientId, revocabilityId]

def Facts.prior (f : Facts) : Guard := .all [f.historySelected, f.history.grantGuard f.actAt]

def Facts.unrevokedPrior (f : Facts) : Guard := .all [f.historySelected, f.history.covers f.actAt]

def Facts.priorRules (f : Facts) : List (Branch String) :=
  let granted := f.history.grant.map (·.stamp.time)
  let withdrawn := f.history.revocation.map (·.stamp.time)
  let refs := [revocabilityId, revocationRecipientId]
  let relationship := Guard.fact "Rechtsverhältnis der Einwilligung schließt freien Widerruf aus"
    f.history.irrevocableFromRelationship refs
  let proof := { f.history.proofReview with notificationRole := f.history.issuerRole }
  let unilateral := Guard.all [f.dependentAct, f.unrevokedPrior,
    .check "Einseitiges Geschäft gegenüber einem anderen" (f.kind == .directedUnilateral)]
  [f.context.branch "prior-consent-either-party" [consentRecipientId, revocabilityId]
    "Die ausgewählte Einwilligung wurde vor Vornahme gegenüber einer der Parteien erklärt."
    (.all [f.dependentAct, f.prior]) granted,
   f.context.branch "prior-consent-independent-form" [consentFormId]
    "Die Einwilligung bedarf nicht der für das Hauptgeschäft bestimmten Form."
    (.all [f.dependentAct, f.prior]) granted,
   f.context.branch "prior-consent-revocable" refs
    "Einwilligung ist bis zur Vornahme gegenüber jeder Partei widerruflich."
    (.all [f.dependentAct, f.prior, .deny relationship]) granted,
   f.context.branch "prior-consent-revoked" refs
    "Einwilligung wurde vor Vornahme wirksam gegenüber einem Teil widerrufen."
    (.all [f.dependentAct, f.prior, f.history.revocationGuard f.actAt]) withdrawn,
   f.context.branch "consent-cross-reference" [unilateralProofId, "bgb.111.2.written-proof-and-rejection", "bgb.111.3.notification"]
    "Beim einseitigen Geschäft mit Einwilligung gelten Vorlage, Zurückweisung und Kenntnissetzung nach § 111 Satz 2 und 3 entsprechend."
    unilateral (some f.actAt),
   f.context.branch "consent-qualified-rejection" [unilateralProofId, "bgb.111.2.written-proof-and-rejection", "bgb.111.3.notification"]
    "Das einseitige Geschäft ist wegen einschlägiger Zurückweisung im Zustimmungsmodell unwirksam."
    (.all [unilateral, proof.defeats "Zustimmung eines Dritten" f.actAt f.context.asOf])
    (proof.rejection.map (·.stamp.time)),
   f.context.branch "consent-notification-bars-rejection" [unilateralProofId, "bgb.111.3.notification"]
    "Die einschlägige Kenntnissetzung durch den zustimmenden Dritten schließt die Zurückweisung aus."
    (.all [unilateral, proof.rejectionGuard "Zustimmung eines Dritten" f.actAt f.context.asOf,
      proof.noticeBeforeRejection "Zustimmung eines Dritten" f.context.asOf])
    (proof.rejection.map (·.stamp.time))]

def Facts.validDecision (f : Facts) (d : LaterDecision) : Guard := .all [f.dependentAct,
  d.received.guard f.context.subject "Erteilung oder Verweigerung der Zustimmung" f.context.asOf [consentRecipientId],
  .check "Erklärender ist der für dieses Geschäft zustimmungsberechtigte Dritte"
    (d.received.message.fromRole == f.history.issuerRole),
  statementRecipient d.received.message]

def Facts.laterRules (f : Facts) (d : LaterDecision) : List (Branch String) :=
  let time := d.received.message.stamp.time
  let valid := f.validDecision d
  let approval := Guard.all [valid, .check "Genehmigung nach Vornahme" (f.actAt < time)]
  let special := Guard.fact "Ein anderer Wirkungsbeginn ist bestimmt" d.differentEffectTime [retroactivityId]
  let retro := Guard.all [approval, .deny special]
  match d.kind with
  | .refuses => [f.context.branch "consent-refusal-either-party" [consentRecipientId]
    "Verweigerung der Zustimmung ist gegenüber dem gewählten Teil erklärt."
    valid (some time)]
  | .approves => [
    f.context.branch "approval-either-party" [consentRecipientId]
      "Nachträgliche Zustimmung ist gegenüber dem gewählten Teil erklärt."
      approval (some time),
    f.context.branch "approval-independent-form" [consentFormId]
      "Die Genehmigung bedarf nicht der für das Hauptgeschäft bestimmten Form."
      approval (some time),
    f.context.branch "approval-retroactive" [retroactivityId]
      s!"Genehmigung bei t={time} wirkt auf die Vornahme bei t={f.actAt} zurück."
      retro (some f.actAt),
    f.context.branch "approval-different-effect-time" [retroactivityId]
      "Die nachträgliche Zustimmung wirkt nach der für dieses Geschäft getroffenen abweichenden Bestimmung."
      (.all [approval, special,
        match d.effectTimeSpecified with
        | some t => .check s!"Abweichender Wirkungsbeginn t={t} festgestellt" true
        | none => .fact "Abweichender Wirkungsbeginn konkret festgestellt" .unknown [retroactivityId]])
      d.effectTimeSpecified] ++
    f.intermediate.map fun x =>
      let label := match x.mode with
        | .byApprover => "durch den Genehmigenden"
        | .enforcement => "im Wege der Zwangsvollstreckung"
        | .arrest => "im Wege der Arrestvollziehung"
        | .byInsolvencyAdministrator => "durch den Insolvenzverwalter"
      let b := f.context.branch ("intermediate-protected-" ++ x.id) [protectedDispositionId, retroactivityId]
        s!"Zwischenverfügung {label} wird durch Rückwirkung der Genehmigung nicht unwirksam."
        (.all [retro, .check "Zwischenverfügung bezeichnet" (!x.id.isEmpty),
          x.stamp.guard "Rechtlich beurteilte Zwischenverfügung" f.context.asOf,
          .check "Zwischenverfügung liegt vor der Genehmigung" (x.stamp.time < time),
          .fact "Zwischenverfügung betrifft denselben Gegenstand" x.sameObject [protectedDispositionId],
          .fact s!"Zwischenverfügung {label}" x.protectedMode [protectedDispositionId]]) (some x.stamp.time)
      { b with subject := x.id }

def Facts.findings (f : Facts) : List (Branch String) :=
  f.priorRules ++ f.decision.elim [] f.laterRules

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.asCase f.findings

end ThirdParty

namespace DispositionEffect

structure Ratification where
  received : ScopedMessage
  issuerEntitled : Evidence := .unknown
  deriving Repr

structure Acquisition where
  acquirer : String := ""
  objectId : String := ""
  acquisition : Occurrence := {}
  deriving Repr

structure Succession where
  decedent : String := ""
  heir : String := ""
  inheritance : Occurrence := {}
  heirLiableWithoutLimit : Evidence := .unknown
  deriving Repr

structure Competing where
  id : String
  objectId : String
  time : Tick
  otherwiseQualifies : Evidence := .unknown
  incompatible : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  objectId : String
  disposer : String
  entitled : String
  actAt : Tick
  otherwiseOperative : Evidence := .unknown
  disposerNotEntitled : Evidence := .unknown
  historyForThisAct : Evidence := .unknown
  grantorEntitled : Evidence := .unknown
  consent : ConsentHistory := {}
  ratification : Option Ratification := none
  acquisition : Acquisition := {}
  succession : Succession := {}
  competing : List Competing := []
  competingClosed : Evidence := .unknown
  deriving Repr

def Facts.base (f : Facts) : Guard := .all [
  .check "Verfügender, Berechtigter und Gegenstand eindeutig bezeichnet"
    (!f.objectId.isEmpty && !f.disposer.isEmpty && !f.entitled.isEmpty && f.disposer != f.entitled),
  .check "Verfügung liegt bis zum Bezugspunkt vor" (f.actAt ≤ f.context.asOf),
  .fact "Verfügung über genau diesen Gegenstand im Übrigen wirksam vorgenommen" f.otherwiseOperative
    [priorOwnerConsentId, curesId],
  .fact "Verfügender ist im Zeitpunkt der Verfügung Nichtberechtigter" f.disposerNotEntitled
    [priorOwnerConsentId, curesId]]

def Facts.priorOwnerConsent (f : Facts) : Guard := .all [f.base,
  .fact "Einwilligungshistorie betrifft ausschließlich diese Verfügung" f.historyForThisAct [priorOwnerConsentId],
  .fact "Einwilligung stammt vom zu diesem Zeitpunkt Berechtigten" f.grantorEntitled [priorOwnerConsentId],
  f.consent.covers f.actAt]

def Facts.ratified (f : Facts) : Guard := match f.ratification with
  | none => .fact "Genehmigung des Berechtigten für diese Verfügung festgestellt" .unknown [curesId]
  | some d => .all [f.base,
    d.received.guard f.context.subject "Genehmigung dieser Verfügung" f.context.asOf [curesId],
    statementRecipient d.received.message,
    .fact "Genehmigung stammt vom Berechtigten" d.issuerEntitled [curesId],
    .check "Genehmigung erfolgt nach der Verfügung" (f.actAt < d.received.message.stamp.time)]

def Facts.afterAct (f : Facts) (happening : Occurrence) (label : String) : Guard := .all [
  happening.by f.context.asOf label [curesId],
  match happening.time with
  | some t => .check s!"{label} bei t={t} liegt nach der Verfügung bei t={f.actAt}" (f.actAt < t)
  | none => .fact (label ++ " nach Verfügung belegt") .unknown [curesId]]

def Facts.acquired (f : Facts) : Guard := .all [f.base,
  .fact "Erwerb gerade dieses Gegenstands durch den Verfügenden zugeordnet"
    (if f.acquisition.acquirer.isEmpty || f.acquisition.objectId.isEmpty then .unknown else
      if f.acquisition.acquirer == f.disposer && f.acquisition.objectId == f.objectId then .yes else .no) [curesId],
  f.afterAct f.acquisition.acquisition "Erwerb des Gegenstands"]

def Facts.inheritedByEntitled (f : Facts) : Guard := .all [f.base,
  .fact "Berechtigter beerbt den Verfügenden"
    (if f.succession.heir.isEmpty || f.succession.decedent.isEmpty then .unknown else
      if f.succession.heir == f.entitled && f.succession.decedent == f.disposer then .yes else .no) [curesId],
  f.afterAct f.succession.inheritance "Erbfall",
  .fact "Berechtigter haftet für die Nachlassverbindlichkeiten unbeschränkt"
    f.succession.heirLiableWithoutLimit [curesId]]

def Facts.earlierConflict (f : Facts) (trigger : Occurrence) : Guard :=
  .any (omission "Weitere frühere unvereinbare Verfügungen über denselben Gegenstand"
    f.competingClosed [earlierDispositionId] :: f.competing.map fun p => .all [
      .check "Andere Verfügung betrifft denselben Gegenstand" (!p.id.isEmpty && p.id != f.context.subject && p.objectId == f.objectId),
      .fact "Andere Verfügung ist im Übrigen für denselben Heilungstatbestand qualifiziert" p.otherwiseQualifies [earlierDispositionId],
      .fact "Verfügungen stehen nicht miteinander in Einklang" p.incompatible [earlierDispositionId],
      match trigger.time with
      | some t => .check s!"Konkurrierende Verfügung t={p.time} vor dem Heilungsereignis t={t}" (p.time < t)
      | none => .fact "Konkurrierende Verfügung liegt vor dem Heilungsereignis" .unknown [earlierDispositionId],
      if p.time == f.actAt then
        .fact "Zeitliche Reihenfolge konkurrierender Verfügungen geklärt" .unknown [earlierDispositionId]
      else .check s!"Konkurrierende Verfügung t={p.time} ist früher als die ausgewählte Verfügung t={f.actAt}"
        (p.time < f.actAt)])

def Facts.findings (f : Facts) : List (Branch String) :=
  let gained := f.acquisition.acquisition
  let succeeded := f.succession.inheritance
  let refs := [curesId, earlierDispositionId]
  [f.context.branch "disposition-with-owners-prior-consent" [priorOwnerConsentId, consentRecipientId, revocabilityId]
      "Die Verfügung des Nichtberechtigten ist mit fortbestehender Einwilligung des Berechtigten wirksam."
      f.priorOwnerConsent (some f.actAt),
   f.context.branch "disposition-ratified-by-owner" [curesId]
      "Die Verfügung wird durch Genehmigung des Berechtigten wirksam. Für die rechtliche Rückwirkung gilt § 184 gesondert."
      f.ratified (f.ratification.map (·.received.message.stamp.time)),
   f.context.branch "disposition-cured-by-acquisition" refs
      "Die Verfügung wird durch nachträglichen Erwerb des Gegenstands durch den Verfügenden wirksam."
      (.all [f.acquired, .deny (f.earlierConflict gained)]) gained.time,
   f.context.branch "disposition-cured-by-inheritance" refs
      "Die Verfügung wird durch die Beerbung des Verfügenden durch den unbeschränkt haftenden Berechtigten wirksam."
      (.all [f.inheritedByEntitled, .deny (f.earlierConflict succeeded)]) succeeded.time,
   f.context.branch "earlier-disposition-prevails-on-acquisition" refs
      "Für die Heilung durch Erwerb geht eine frühere unvereinbare Verfügung vor."
      (.all [f.acquired, f.earlierConflict gained]) gained.time,
   f.context.branch "earlier-disposition-prevails-on-inheritance" refs
      "Für die Heilung durch Beerbung geht eine frühere unvereinbare Verfügung vor."
      (.all [f.inheritedByEntitled, f.earlierConflict succeeded]) succeeded.time]

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.asCase f.findings

end DispositionEffect

namespace Examples

private def ctx (id description subject : String) : Context := ⟨id, description, subject, 12, .yes⟩

private def msg (subject id : String) (time : Tick) (sender recipient : Role) : ScopedMessage :=
  ⟨subject, ⟨id, .known time, sender, recipient, .yes⟩⟩

private def rejection : Document.Facts := {
  context := ctx "V174-rejection" "Keine Vollmachtsurkunde bei Vornahme vorgelegt. Empfänger weist das Geschäft unverzüglich gerade deswegen zurück." "Kündigung"
  powerId := "Vollmacht V"
  actAt := 3
  unilateralToOther := .yes
  authorizedAgent := .yes
  documentShown := .no
  rejection := some (msg "Kündigung" "Zurückweisung" 4 .counterparty .representative)
  rejectionClosed := .yes
  rejectionWithoutCulpableDelay := .yes
  rejectionBasedOnMissingDocument := .yes
  noticeClosed := .yes }

private def deedMissingOnly : Document.Facts := { rejection with
  context := ctx "V174-missing-only" "Urkunde fehlt. Eine Zurückweisung hat im vollständig erfassten Verlauf nicht stattgefunden." "Kündigung"
  rejection := none }

private def informed : Document.Facts := { rejection with
  context := ctx "V174-informed" "Vor Vornahme hat der Vollmachtgeber den Empfänger von genau dieser Vollmacht in Kenntnis gesetzt." "Kündigung"
  principalNotice := some (msg "Vollmacht V" "Kenntnissetzung" 2 .actor .counterparty) }

private def informedLate : Document.Facts := { rejection with
  context := ctx "V174-notice-late-open" "Kenntnissetzung durch den Vollmachtgeber erst nach Vornahme und vor der Zurückweisung." "Kündigung"
  rejection := some (msg "Kündigung" "Zurückweisung" 7 .counterparty .representative)
  principalNotice := some (msg "Vollmacht V" "Kenntnissetzung" 5 .actor .counterparty) }

private def informedLateAccepted : Document.Facts := { informedLate with
  context := ctx "V174-notice-late-accepted" "Synthetische Auslegungsprämisse: Diese spätere Kenntnissetzung schließt die Zurückweisung aus." "Kündigung"
  lateNoticeEligible := .yes }

private def informedLateRejected : Document.Facts := { informedLate with
  context := ctx "V174-notice-late-rejected" "Synthetische Auslegungsprämisse: Diese spätere Kenntnissetzung schließt die Zurückweisung nicht aus." "Kündigung"
  lateNoticeEligible := .no }

private def untimelyRejection : Document.Facts := { rejection with
  context := ctx "V174-rejection-delay" "Zurückweisung wegen fehlender Urkunde ist ausdrücklich nicht unverzüglich." "Kündigung"
  rejectionWithoutCulpableDelay := .no }

private def powerEnded : Document.ReturnFacts := {
  context := ctx "V175-return" "Der Bevollmächtigte erhielt die Urkunde. Die zugehörige Vollmacht erlosch bei t=6." "Urkunde U"
  hasAuthorityDeed := .yes
  powerExtinct := .known 6
  returnedToPrincipal := .absent }

private def powerContinuing : Document.ReturnFacts := { powerEnded with
  context := ctx "V175-still-existing" "Die Urkunde wurde ausgehändigt, die Vollmacht ist im untersuchten Verlauf noch nicht erloschen." "Urkunde U"
  powerExtinct := .absent }

private def published : Document.PublicationFacts := {
  context := ctx "V176-after-month" "ZPO-Veröffentlichung beim Amtsgericht am allgemeinen Gerichtsstand. Der rechtlich bestimmte Monat seit letzter Einrückung ist abgelaufen." "Urkunde U"
  qualifiedDeed := .yes
  declarationByPrincipal := .yes
  canRevokePower := .yes
  approvingCourt := "Amtsgericht A"
  isAmtsgericht := .yes
  generalForumInSameDistrict := .yes
  returnCourtWithoutAmountLimit := .no
  courtApproval := .known 2
  publicationUnderZpo := .yes
  lastInsertion := .known 5
  firstAfterMonth := some 10
  monthBoundaryEstablished := .yes }

private def returnVenue : Document.PublicationFacts := { published with
  context := ctx "V176-return-forum" "Bewilligung durch das unabhängig vom Streitwert für die Rückgabeklage zuständige Amtsgericht." "Urkunde U"
  approvingCourt := "Amtsgericht B"
  generalForumInSameDistrict := .no
  returnCourtWithoutAmountLimit := .yes }

private def monthPending : Document.PublicationFacts := { published with
  context := { (ctx "V176-month-pending" "Die letzte Einrückung ist erfolgt. Die rechtlich bestimmte Monatsgrenze liegt noch in der Zukunft." "Urkunde U") with asOf := 9 } }

private def irrevocable : Document.PublicationFacts := { published with
  context := ctx "V176-irrevocable" "Veröffentlichtes Verfahren bei ausdrücklich nicht widerrufbarer Vollmacht." "Urkunde U"
  canRevokePower := .no }

private def monthOpen : Document.PublicationFacts := { published with
  context := ctx "V176-month-open" "Die letzte Einrückung ist festgestellt. Der rechtlich maßgebliche Monatsablauf ist noch ungeklärt." "Urkunde U"
  monthBoundaryEstablished := .unknown }

private def dealContext (id description : String) : Context := ctx id description "Geschäft K"

private def deal : Deal.Facts := {
  context := dealContext "V177-pending" "Vertragsschluss für P ohne Vertretungsmacht. Der abgeschlossene Verlauf enthält noch keine Entscheidung und keinen Widerruf."
  actAt := 3
  kind := .contract
  qualifyingAct := .yes
  purportsToRepresent := .yes
  withoutAuthority := .yes
  requestClosed := .yes
  eventsClosed := .yes
  otherKnewDefect := .no
  liability := {
    authorityProved := .no
    representativeKnewDefect := .yes
    otherOughtToKnowDefect := .no
    representativeLimited := .no
    legalRepresentativeConsent := .no } }

private def request : Deal.Request :=
  ⟨"Geschäft K", ⟨(msg "Geschäft K" "Aufforderung" 6 .counterparty .actor).message, .yes, some 10, .yes⟩⟩

private def approvalTo (id : String) (time : Tick) (recipient : Role) : Deal.Event :=
  ⟨.approves, msg "Geschäft K" id time .actor recipient⟩

private def approvalBeforeToRep : Deal.Facts := { deal with
  context := dealContext "V177-before-request" "Genehmigung dem Vertreter bei t=4 zugegangen. Die Aufforderung ist erst nach dem Bewertungszeitpunkt erfasst."
  request := some request
  events := [approvalTo "frueh" 4 .representative] }

private def approvalSnapshot : Deal.Facts := { approvalBeforeToRep with context := { approvalBeforeToRep.context with asOf := 5 } }

private def invalidatedApproval : Deal.Facts := { approvalBeforeToRep with
  context := dealContext "V177-earlier-invalidated" "Die bei t=4 gegenüber dem Vertreter erklärte Genehmigung wird durch Aufforderung bei t=6 unwirksam. Bis Fristende kommt keine neue Genehmigung hinzu." }

private def invalidatedRefusal : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-earlier-refusal" "Verweigerung gegenüber dem Vertreter vor Aufforderung. Anschließend wird gegenüber dem anderen Teil rechtzeitig genehmigt."
  events := [⟨.refuses, msg "Geschäft K" "frueh" 4 .actor .representative⟩,
    approvalTo "neu" 8 .counterparty] }

private def earlierDirect : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-earlier-other-party" "Bereits vor der Aufforderung gegenüber dem anderen Teil erklärte Genehmigung bleibt bestehen."
  events := [approvalTo "frueh" 4 .counterparty] }

private def wrongAfter : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-wrong-recipient" "Nach der Aufforderung wird nur gegenüber dem Vertreter genehmigt."
  events := [approvalTo "falsch" 8 .representative] }

private def lateApproval : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-late-approval" "Genehmigung gegenüber dem anderen Teil erst auf der ersten Marke nach Fristablauf."
  events := [approvalTo "spaet" 10 .counterparty] }

private def unknownTimeLimit : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-deadline-open" "Wirksame Aufforderung, jedoch ungeklärtes rechtliches Ende der Zweiwochenfrist."
  request := some { request with data := { request.data with deadlineEstablished := .unknown } } }

private def unrelatedRequest : Deal.Facts := { invalidatedApproval with
  context := dealContext "V177-wrong-contract" "Die an P gerichtete Aufforderung bezeichnet ein anderes Geschäft."
  request := some { request with subject := "Anderes Geschäft" } }

private def earlyWithdrawal : Deal.Facts := { deal with
  context := dealContext "V178-to-representative" "Der bei Abschluss nicht informierte andere Teil widerruft gegenüber dem Vertreter vor der Genehmigung."
  events := [⟨.withdraws, msg "Geschäft K" "w" 4 .counterparty .representative⟩,
    approvalTo "g" 5 .counterparty] }

private def actualKnowledge : Deal.Facts := { earlyWithdrawal with
  context := dealContext "V178-known-defect" "Anderer Teil kannte bei Abschluss den Mangel. Sein Widerruf gegenüber dem Vertreter bleibt ohne Wirkung."
  otherKnewDefect := .yes }

private def diligenceOnly : Deal.Facts := { earlyWithdrawal with
  context := dealContext "V178-negligent-ignorance" "Anderer Teil kannte den Mangel nicht, musste ihn aber kennen. Sein Widerruf geht der Genehmigung voraus."
  liability := { earlyWithdrawal.liability with otherOughtToKnowDefect := .yes } }

private def refused : Deal.Facts := { deal with
  context := dealContext "V179-election" "P verweigert die Genehmigung gegenüber dem anderen Teil. Der Vertreter kannte den Mangel; ein Vollmachtsnachweis fehlt ausdrücklich."
  events := [⟨.refuses, msg "Geschäft K" "n" 5 .actor .counterparty⟩] }

private def reliance : Deal.Facts := { refused with
  context := dealContext "V179-reliance" "Vertreter kannte den Mangel nicht. Vertrauensschaden 17 und Interesse an der Wirksamkeit 11 in derselben Geldeinheit."
  liability := { refused.liability with
    representativeKnewDefect := .no
    relianceLossCaused := .yes
    relianceLoss := some 17
    performanceInterest := some 11 } }

private def oughtToKnow : Deal.Facts := { refused with
  context := dealContext "V179-should-know" "Der andere Teil kannte den Mangel nicht, musste ihn aber kennen."
  liability := { refused.liability with otherOughtToKnowDefect := .yes } }

private def limitedAgent : Deal.Facts := { refused with
  context := dealContext "V179-limited" "Vertreter war beschränkt geschäftsfähig; sein gesetzlicher Vertreter hat seinem Handeln nicht zugestimmt."
  liability := { refused.liability with representativeLimited := .yes, legalRepresentativeConsent := .no } }

private def limitedAgentConsented : Deal.Facts := { limitedAgent with
  context := dealContext "V179-limited-consent" "Zustimmung des gesetzlichen Vertreters zum Handeln des beschränkt geschäftsfähigen Vertreters ist festgestellt."
  liability := { limitedAgent.liability with legalRepresentativeConsent := .yes } }

private def limitedAgentConsentOpen : Deal.Facts := { limitedAgent with
  context := dealContext "V179-limited-consent-open" "Aus der Fallakte geht nicht hervor, ob der gesetzliche Vertreter zugestimmt hat."
  liability := { limitedAgent.liability with legalRepresentativeConsent := .unknown } }

private def unilateral : Deal.Facts := { deal with
  context := dealContext "V180-unilateral" "Einseitiges Geschäft nach außen ohne Vertretungsmacht. Keine behauptete Vertretungsmacht und kein Einverständnis."
  kind := .outgoingUnilateral
  authorityClaimed := .no
  recipientObjected := .no
  recipientAgreedToNoAuthority := .no }

private def unchallenged : Deal.Facts := { unilateral with
  context := dealContext "V180-unchallenged" "Der Vertreter behauptet die Vertretungsmacht. Empfänger beanstandet sie bei Vornahme nicht."
  authorityClaimed := .yes }

private def outgoingAgreed : Deal.Facts := { unilateral with
  context := dealContext "V180-outgoing-agreed" "Der Empfänger ist mit dem Handeln ohne Vertretungsmacht einverstanden."
  recipientAgreedToNoAuthority := .yes }

private def incomingAgreed : Deal.Facts := { unilateral with
  context := dealContext "V180-incoming-agreed" "Die Erklärung wird gegenüber dem Vertreter ohne Vertretungsmacht mit dessen Einverständnis vorgenommen."
  kind := .incomingUnilateral
  receiverAgreedToNoAuthority := .yes }

private def outgoingOpen : Deal.Facts := { unchallenged with
  context := dealContext "V180-objection-open" "Behauptete Vertretungsmacht steht fest. Eine Beanstandung bei Vornahme ist ungeklärt."
  recipientObjected := .unknown }

private def dealCases : List Deal.Facts := [deal, approvalSnapshot, invalidatedApproval, invalidatedRefusal,
  earlierDirect, wrongAfter, lateApproval, unknownTimeLimit, unrelatedRequest, earlyWithdrawal, actualKnowledge,
  diligenceOnly, refused, reliance, oughtToKnow, limitedAgent, limitedAgentConsented, limitedAgentConsentOpen,
  unilateral, unchallenged, outgoingAgreed, incomingAgreed, outgoingOpen]

private def selfDeal : SelfDealing.Facts := {
  context := ctx "V181-own-name" "Vertreter schließt für P mit sich selbst. Weder Gestattung noch reine Erfüllung." "Geschäft S"
  actAt := 4
  kind := .ownNameOnOtherSide
  representsPrincipal := .yes
  permission := .no
  exclusivelyPerformance := .no }

private def selfPermission : SelfDealing.Facts := { selfDeal with
  context := ctx "V181-permission" "P gestattet dieses Insichgeschäft ausdrücklich." "Geschäft S"
  permission := .yes }

private def doubleAgent : SelfDealing.Facts := { selfDeal with
  context := ctx "V181-dual-agent" "Vertreter handelt für beide Seiten. Das Geschäft besteht ausschließlich in Erfüllung einer Verbindlichkeit." "Geschäft S"
  kind := .representsThirdOnOtherSide
  exclusivelyPerformance := .yes }

private def selfPermissionOpen : SelfDealing.Facts := { selfDeal with
  context := ctx "V181-permission-open" "Der Vertreter handelt auf beiden Seiten. Gestattung des konkreten Geschäfts bleibt offen." "Geschäft S"
  kind := .representsThirdOnOtherSide
  permission := .unknown }

private def thirdContext (id description : String) : Context := ctx id description "Geschäft D"

private def thirdConsent : ThirdParty.Facts := {
  context := thirdContext "V182-prior-to-party" "Zustimmungsberechtigter Dritter erteilt dem ausgewählten Teil seine Einwilligung vor Vornahme."
  actAt := 4
  kind := .contract
  consentRequired := .yes
  scopedHistory := .yes
  history := {
    issuerRole := .other
    grant := some (msg "Geschäft D" "Einwilligung" 1 .other .actor).message
    grantClosed := .yes
    revocationClosed := .yes
    irrevocableFromRelationship := .no } }

private def decisionRefused : ThirdParty.Facts := { thirdConsent with
  context := thirdContext "V182-refusal-to-other" "Der Dritte verweigert die Zustimmung gegenüber der anderen Partei."
  history := { thirdConsent.history with grant := none }
  decision := some ⟨msg "Geschäft D" "Verweigerung" 5 .other .counterparty, .refuses, .unknown, none⟩ }

private def crossRejection : ThirdParty.Facts := { thirdConsent with
  context := thirdContext "V182-rejection" "Ein einseitiges Rechtsgeschäft wird mit Dritt-Einwilligung vorgenommen, ohne Vorlage und mit einschlägiger unverzüglicher Zurückweisung."
  kind := .directedUnilateral
  history := { thirdConsent.history with proofReview := {
    writtenShown := .no
    noticeClosed := .yes
    rejection := some (msg "Geschäft D" "Zurückweisung" 5 .counterparty .actor).message
    rejectionClosed := .yes
    withoutCulpableDelay := .yes
    becauseOfMissingProof := .yes } } }

private def crossNotification : ThirdParty.Facts := { crossRejection with
  context := thirdContext "V182-notified" "Der zustimmende Dritte informiert den Empfänger vor Vornahme über genau diese Einwilligung."
  history := { crossRejection.history with proofReview := { crossRejection.history.proofReview with
    notice := some (msg "Geschäft D" "Kenntnissetzung" 2 .other .counterparty).message } } }

private def consentRevoked : ThirdParty.Facts := { crossRejection with
  context := thirdContext "V183-revoked" "Der zustimmende Dritte widerruft gegenüber dem anderen Teil nach Einwilligung und vor Vornahme."
  history := { crossRejection.history with
    revocation := some (msg "Geschäft D" "Widerruf" 3 .other .counterparty).message } }

private def consentIrrevocable : ThirdParty.Facts := { consentRevoked with
  context := thirdContext "V183-not-revocable" "Das zugrunde liegende Rechtsverhältnis schließt den Widerruf in dieser Falllage aus."
  history := { consentRevoked.history with irrevocableFromRelationship := .yes } }

private def consentRevokedLate : ThirdParty.Facts := { consentRevoked with
  context := thirdContext "V183-after-act" "Einwilligung wird erst nach Vornahme widerrufen."
  history := { consentRevoked.history with
    revocation := some (msg "Geschäft D" "Widerruf" 6 .other .actor).message } }

private def laterApproval : ThirdParty.Facts := { thirdConsent with
  context := thirdContext "V184-retroactive" "Erst bei t=8 erteilte Genehmigung gegenüber einer der Parteien. Kein abweichender Wirkungsbeginn bestimmt."
  history := { thirdConsent.history with grant := none }
  decision := some ⟨msg "Geschäft D" "Genehmigung" 8 .other .counterparty, .approves, .no, none⟩
  intermediate := [
    ⟨"Z-Genehmigender", .known 5, .yes, .yes, .byApprover⟩,
    ⟨"Z-Vollstreckung", .known 6, .yes, .yes, .enforcement⟩,
    ⟨"Z-Arrest", .known 6, .yes, .yes, .arrest⟩,
    ⟨"Z-Insolvenz", .known 7, .yes, .yes, .byInsolvencyAdministrator⟩,
    ⟨"Z-andere-Sache", .known 7, .no, .yes, .byApprover⟩,
    ⟨"Z-zu-spaet", .known 9, .yes, .yes, .enforcement⟩] }

private def differentTiming : ThirdParty.Facts := { laterApproval with
  context := thirdContext "V184-different" "Genehmigung ist wirksam erteilt. Abweichender Wirkungsbeginn t=9 ist rechtswirksam bestimmt."
  decision := some ⟨msg "Geschäft D" "Genehmigung" 8 .other .actor, .approves, .yes, some 9⟩ }

private def timingOpen : ThirdParty.Facts := { laterApproval with
  context := thirdContext "V184-timing-open" "Genehmigung ist belegt. Ob ein anderer Wirkungsbeginn bestimmt ist, bleibt offen."
  decision := some ⟨msg "Geschäft D" "Genehmigung" 8 .other .actor, .approves, .unknown, none⟩ }

private def dispositionContext (id description : String) : Context := ctx id description "Verfügung V"

private def acquired : DispositionEffect.Facts := {
  context := dispositionContext "V185-acquisition" "Nichtberechtigter N verfügt bei t=4. N erwirbt genau diesen Gegenstand bei t=8."
  objectId := "Gegenstand M"
  disposer := "N"
  entitled := "B"
  actAt := 4
  otherwiseOperative := .yes
  disposerNotEntitled := .yes
  acquisition := ⟨"N", "Gegenstand M", .known 8⟩
  competingClosed := .yes }

private def ownerConsent : DispositionEffect.Facts := { acquired with
  context := dispositionContext "V185-prior-consent" "B hat vor der Verfügung eingewilligt. Der Fallverlauf erfasst keinen Widerruf."
  acquisition := {}
  historyForThisAct := .yes
  grantorEntitled := .yes
  consent := {
    issuerRole := .other
    grant := some (msg "Verfügung V" "Einwilligung" 1 .other .actor).message
    grantClosed := .yes
    revocationClosed := .yes
    irrevocableFromRelationship := .no } }

private def earlierCompeting : DispositionEffect.Facts := { acquired with
  context := dispositionContext "V185-earlier" "Derselbe Verfügende traf bei t=2 eine andere unvereinbare Verfügung, die sich für den Erwerbstatbestand qualifiziert."
  competing := [⟨"Verfügung W", "Gegenstand M", 2, .yes, .yes⟩] }

private def competingOpen : DispositionEffect.Facts := { earlierCompeting with
  context := dispositionContext "V185-order-open" "Zwei unvereinbare Verfügungen mit gleicher, zeitlich nicht auflösbarer Marke."
  competing := [⟨"Verfügung W", "Gegenstand M", 4, .yes, .yes⟩] }

private def laterCompeting : DispositionEffect.Facts := { earlierCompeting with
  context := dispositionContext "V185-later-competing" "Die ausgewählte Verfügung liegt vor der anderen unvereinbaren Verfügung und vor dem Erwerb."
  competing := [⟨"Verfügung W", "Gegenstand M", 5, .yes, .yes⟩] }

private def ratified : DispositionEffect.Facts := { earlierCompeting with
  context := dispositionContext "V185-ratified" "Vor dem Erwerb genehmigt B gerade die ausgewählte Verfügung. Der Erwerbsweg und die Einzelgenehmigung bleiben getrennt."
  ratification := some ⟨msg "Verfügung V" "Genehmigung" 7 .other .counterparty, .yes⟩ }

private def inherited : DispositionEffect.Facts := { acquired with
  context := dispositionContext "V185-inheritance" "Der Berechtigte B beerbt den Verfügenden N und haftet für die Nachlassverbindlichkeiten unbeschränkt."
  acquisition := {}
  succession := ⟨"N", "B", .known 8, .yes⟩ }

private def inheritedWithEarlier : DispositionEffect.Facts := { inherited with
  context := dispositionContext "V185-inheritance-earlier" "B beerbt N mit unbeschränkter Haftung. Eine unvereinbare Verfügung über denselben Gegenstand liegt früher."
  competing := earlierCompeting.competing }

private def inheritedLimit : DispositionEffect.Facts := { inherited with
  context := dispositionContext "V185-inheritance-limited" "B beerbt N, haftet für Nachlassverbindlichkeiten jedoch nicht unbeschränkt."
  succession := { inherited.succession with heirLiableWithoutLimit := .no } }

private def inheritanceReversed : DispositionEffect.Facts := { inherited with
  context := dispositionContext "V185-inheritance-reversed" "N beerbt B statt des für diese Alternative vorgesehenen Erbgangs."
  succession := { inherited.succession with heir := "N", decedent := "B" } }

def cases : List PackageCase :=
  [rejection, deedMissingOnly, informed, informedLate, informedLateAccepted, informedLateRejected,
    untimelyRejection].map Document.Facts.toPackageCase ++
  [powerEnded, powerContinuing].map Document.ReturnFacts.toPackageCase ++
  [published, returnVenue, monthPending, irrevocable, monthOpen].map Document.PublicationFacts.toPackageCase ++
  dealCases.map Deal.Facts.toPackageCase ++
  [selfDeal, selfPermission, doubleAgent, selfPermissionOpen].map SelfDealing.Facts.toPackageCase ++
  [thirdConsent, decisionRefused, crossRejection, crossNotification, consentRevoked, consentIrrevocable,
    consentRevokedLate, laterApproval, differentTiming, timingOpen].map ThirdParty.Facts.toPackageCase ++
  [acquired, ownerConsent, earlierCompeting, competingOpen, laterCompeting, ratified, inherited,
    inheritedWithEarlier, inheritedLimit, inheritanceReversed].map DispositionEffect.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
theorem documentRejectionChecked :
    supported rejection.findings "rejected-for-missing-authority-deed" = true ∧
    refuted deedMissingOnly.findings "rejected-for-missing-authority-deed" = true ∧
    supported informed.findings "prior-notice-bars-rejection" = true ∧
    refuted informed.findings "rejected-for-missing-authority-deed" = true ∧
    unresolved informedLate.findings "rejected-for-missing-authority-deed" = true ∧
    supported informedLateAccepted.findings "prior-notice-bars-rejection" = true ∧
    supported informedLateRejected.findings "rejected-for-missing-authority-deed" = true ∧
    refuted untimelyRejection.findings "rejected-for-missing-authority-deed" = true := by decide

open Examples in
theorem deedReturnChecked :
    supported powerEnded.findings "return-authority-deed" = true ∧
    supported powerEnded.findings "no-right-to-retain-deed" = true ∧
    refuted powerEnded.findings "return-observed" = true ∧
    refuted powerContinuing.findings "return-authority-deed" = true := by decide

open Examples in
theorem deedPublicationChecked :
    supported published.findings "publication-venue-forum" = true ∧
    supported returnVenue.findings "publication-venue-return" = true ∧
    supported published.findings "authority-deed-declared-void" = true ∧
    supported returnVenue.findings "authority-deed-declared-void" = true ∧
    refuted monthPending.findings "authority-deed-declared-void" = true ∧
    supported irrevocable.findings "deed-invalidation-barred" = true ∧
    refuted irrevocable.findings "authority-deed-declared-void" = true ∧
    unresolved monthOpen.findings "authority-deed-declared-void" = true ∧
    published.invalidationTime? "Urkunde U" = some 10 ∧ published.invalidationTime? "Urkunde X" = none := by decide

open Examples in
theorem approvalChronologyChecked :
    supported deal.findings "approval-pending" = true ∧
    supported approvalSnapshot.findings "approval-frueh" = true ∧
    supported invalidatedApproval.findings "invalidated-by-request-frueh" = true ∧
    refuted invalidatedApproval.findings "approval-frueh" = true ∧
    supported invalidatedApproval.findings "refusal-by-lapse" = true ∧
    supported invalidatedRefusal.findings "invalidated-by-request-frueh" = true ∧
    supported invalidatedRefusal.findings "approval-neu" = true ∧
    supported earlierDirect.findings "approval-frueh" = true ∧
    refuted earlierDirect.findings "refusal-by-lapse" = true ∧
    refuted wrongAfter.findings "approval-falsch" = true ∧
    refuted lateApproval.findings "approval-spaet" = true ∧
    unresolved unknownTimeLimit.findings "refusal-by-lapse" = true ∧
    supported unrelatedRequest.findings "approval-frueh" = true := by decide

open Examples in
theorem withdrawalChecked :
    supported deal.findings "withdrawal-available" = true ∧
    supported earlyWithdrawal.findings "withdrawal-w" = true ∧
    refuted earlyWithdrawal.findings "approval-g" = true ∧
    refuted actualKnowledge.findings "withdrawal-w" = true ∧
    supported actualKnowledge.findings "approval-g" = true ∧
    supported diligenceOnly.findings "withdrawal-w" = true := by decide

open Examples in
theorem liabilityChecked :
    refuted deal.findings "liability-performance-or-damages" = true ∧
    supported refused.findings "liability-performance-or-damages" = true ∧
    supported reliance.findings "liability-reliance-only" = true ∧
    (reliance.findings.find? (·.id == "reliance-damages-amount")).any
      (fun b => b.supported && b.outcome == "Ersatz in der angegebenen Geldeinheit: 11. Vertrauensschaden 17, Wirksamkeitsinteresse 11.") = true ∧
    supported oughtToKnow.findings "liability-barred-by-other-knowledge" = true ∧
    supported limitedAgent.findings "liability-barred-by-limited-capacity" = true ∧
    supported limitedAgentConsented.findings "liability-performance-or-damages" = true ∧
    unresolved limitedAgentConsentOpen.findings "liability-performance-or-damages" = true := by decide

open Examples in
theorem unilateralExceptionsChecked :
    supported unilateral.findings "unilateral-representation-inadmissible" = true ∧
    refuted unilateral.findings "approval-pending" = true ∧
    supported unchallenged.findings "unilateral-claimed-power-not-challenged" = true ∧
    supported unchallenged.findings "approval-pending" = true ∧
    supported outgoingAgreed.findings "unilateral-outgoing-agreed" = true ∧
    supported incomingAgreed.findings "unilateral-incoming-agreed" = true ∧
    unresolved outgoingOpen.findings "unilateral-representation-inadmissible" = true := by decide

open Examples in
theorem selfDealingChecked :
    supported selfDeal.findings "self-dealing-barred" = true ∧
    supported selfPermission.findings "self-dealing-permitted" = true ∧
    refuted selfPermission.findings "self-dealing-barred" = true ∧
    supported doubleAgent.findings "self-dealing-only-performance" = true ∧
    unresolved selfPermissionOpen.findings "self-dealing-barred" = true := by decide

open Examples in
theorem consentChecked :
    supported thirdConsent.findings "prior-consent-either-party" = true ∧
    supported thirdConsent.findings "prior-consent-independent-form" = true ∧
    supported decisionRefused.findings "consent-refusal-either-party" = true ∧
    supported crossRejection.findings "consent-qualified-rejection" = true ∧
    supported crossNotification.findings "consent-notification-bars-rejection" = true ∧
    refuted crossNotification.findings "consent-qualified-rejection" = true ∧
    supported consentRevoked.findings "prior-consent-revoked" = true ∧
    refuted consentRevoked.findings "consent-cross-reference" = true ∧
    refuted consentIrrevocable.findings "prior-consent-revoked" = true ∧
    refuted consentRevokedLate.findings "prior-consent-revoked" = true := by decide

open Examples in
theorem retroactivityChecked :
    supported laterApproval.findings "approval-retroactive" = true ∧
    supported laterApproval.findings "intermediate-protected-Z-Genehmigender" = true ∧
    supported laterApproval.findings "intermediate-protected-Z-Vollstreckung" = true ∧
    supported laterApproval.findings "intermediate-protected-Z-Arrest" = true ∧
    supported laterApproval.findings "intermediate-protected-Z-Insolvenz" = true ∧
    refuted laterApproval.findings "intermediate-protected-Z-andere-Sache" = true ∧
    refuted laterApproval.findings "intermediate-protected-Z-zu-spaet" = true ∧
    supported differentTiming.findings "approval-different-effect-time" = true ∧
    refuted differentTiming.findings "intermediate-protected-Z-Arrest" = true ∧
    unresolved timingOpen.findings "approval-retroactive" = true := by decide

open Examples in
theorem unauthorizedDispositionChecked :
    supported ownerConsent.findings "disposition-with-owners-prior-consent" = true ∧
    supported acquired.findings "disposition-cured-by-acquisition" = true ∧
    supported inherited.findings "disposition-cured-by-inheritance" = true ∧
    refuted inheritedLimit.findings "disposition-cured-by-inheritance" = true ∧
    refuted inheritanceReversed.findings "disposition-cured-by-inheritance" = true ∧
    supported earlierCompeting.findings "earlier-disposition-prevails-on-acquisition" = true ∧
    refuted earlierCompeting.findings "disposition-cured-by-acquisition" = true ∧
    supported inheritedWithEarlier.findings "earlier-disposition-prevails-on-inheritance" = true ∧
    supported laterCompeting.findings "disposition-cured-by-acquisition" = true ∧
    unresolved competingOpen.findings "disposition-cured-by-acquisition" = true ∧
    supported ratified.findings "disposition-ratified-by-owner" = true := by decide

def package : Package := ⟨"representation-without-authority",
  "Vollmachtsurkunde, Vertretung ohne Vertretungsmacht, Zustimmung und Verfügungsbefugnis", Examples.cases⟩

end GermanLegalLean.BGB.RepresentationWithoutAuthority
