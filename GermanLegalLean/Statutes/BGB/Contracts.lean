import GermanLegalLean.Statutes.BGB.Consent

namespace GermanLegalLean.BGB

structure ApprovalRequest where
  message : Communication
  applicable : Evidence := .unknown
  /-- Erste Zeitmarke nach Ablauf der rechtlich bestimmten Zweiwochenfrist. -/
  firstAfterDeadline : Option Tick := none
  deadlineEstablished : Evidence := .unknown
  deriving Repr

structure FullCapacityChange where
  time : Tick
  acquired : Evidence := .unknown
  deriving Repr

inductive DecisionKind where
  | approves | refuses
  deriving BEq, DecidableEq, Repr

inductive Retroactivity where
  | statutory
  | prospective
  | undetermined
  deriving BEq, DecidableEq, Repr, Inhabited

structure Decision where
  message : Communication
  kind : DecisionKind
  retroactivity : Retroactivity := .undetermined
  deriving Repr

structure Means where
  intendedForThisPurpose : Evidence := .unknown
  atFreeDisposal : Evidence := .unknown
  fromRepresentative : Evidence := .unknown
  fromThirdPerson : Evidence := .unknown
  representativeAgreedToThirdPartyTransfer : Evidence := .unknown
  deriving Repr

def Means.guard (m : Means) : Guard :=
  let purpose := ["bgb.110.1.means-purpose"]
  let origin := ["bgb.110.1.means-origin"]
  .all [
    .any [
      .fact "Mittel für diesen Zweck überlassen" m.intendedForThisPurpose purpose,
      .fact "Mittel zur freien Verfügung überlassen" m.atFreeDisposal purpose],
    .any [
      .fact "Mittel vom gesetzlichen Vertreter überlassen" m.fromRepresentative origin,
      .all [
        .fact "Mittel von einem Dritten überlassen" m.fromThirdPerson origin,
        .fact "Vertreter stimmte Drittüberlassung zu" m.representativeAgreedToThirdPartyTransfer
          origin]]]

inductive ContractEvent where
  | decision (decision : Decision)
  | withdrawal (message : Communication)
  | performance (performance : Performance) (means : Means)
  deriving Repr

def ContractEvent.time : ContractEvent → Tick
  | .decision d => d.message.stamp.time
  | .withdrawal m => m.stamp.time
  | .performance fulfilled _ => fulfilled.time

def ContractEvent.id : ContractEvent → String
  | .decision d => d.message.id
  | .withdrawal m => m.id
  | .performance fulfilled _ => fulfilled.id

inductive DispositionMode where
  | byApprover | enforcement | arrest | byInsolvencyAdministrator
  deriving Repr

structure Disposition where
  id : String
  stamp : Stamp
  sameObject : Evidence := .unknown
  protectedMode : Evidence := .unknown
  mode : DispositionMode
  deriving Repr

structure ContractHistory where
  request : Option ApprovalRequest := none
  requestClosed : Evidence := .unknown
  capacityChange : Option FullCapacityChange := none
  capacityChangeClosed : Evidence := .unknown
  events : List ContractEvent := []
  eventsClosed : Evidence := .unknown
  knewMinority : Evidence := .unknown
  consentClaimed : Evidence := .unknown
  knewMissingConsent : Evidence := .unknown
  dispositions : List Disposition := []
  otherPartyFulfilled : Evidence := .unknown
  deriving Repr

def ContractHistory.closed : ContractHistory := {
  requestClosed := .yes, capacityChangeClosed := .yes, eventsClosed := .yes }

namespace ContractHistory

def pendingSource := "bgb.108.1.1.pending"
def recipientSource := "bgb.108.2.1.recipient"
def earlierSource := "bgb.108.2.1.earlier-declarations"
def weeksSource := "bgb.108.2.2.two-weeks"
def deemSource := "bgb.108.2.2.deemed-refusal"
def authoritySource := "bgb.108.3.1.new-approval-authority"
def withdrawalSource := "bgb.109.1.1.withdrawal-right"
def minorRecipientSource := "bgb.109.1.2.minor-recipient"
def knowledgeSources := ["bgb.109.2.1.known-minority", "bgb.109.2.1.known-lack"]
def fundsSources := ["bgb.110.1.performance-and-retroactivity",
  "bgb.110.1.means-purpose", "bgb.110.1.means-origin"]
def approvalSources := [pendingSource, recipientSource, earlierSource, weeksSource,
  authoritySource, "bgb.182.1.1.consent-recipients", "bgb.184.1.1.later-approval-and-retroactivity"]

def requested (h : ContractHistory) (s : Situation) (time : Tick) : Guard :=
  match h.request with
  | none => .fact "Wirksame Aufforderung (§ 108 Abs. 2)" (absentEvidence h.requestClosed)
      [recipientSource]
  | some q =>
    let m := q.message
    .all [
      m.guard "Aufforderung § 108 Abs. 2" time,
      .check "Aufforderung nach Vertragsschluss durch anderen Teil an Vertreter"
        (s.actAt < m.stamp.time && m.fromRole == .counterparty && m.toRole == .representative),
      .fact "Aufforderung ist in dieser konkreten Verfahrenslage anwendbar" q.applicable
        [recipientSource, earlierSource]]

def selfApproves (h : ContractHistory) (s : Situation) (time : Tick) : Guard :=
  match h.capacityChange with
  | none =>
    .fact "Späterer Eintritt unbeschränkter Geschäftsfähigkeit"
      (absentEvidence h.capacityChangeClosed) [authoritySource]
  | some change => .all [
    .check s!"Übergang t={change.time} nach Vertragsschluss und bis zum Bezugspunkt"
      (s.actAt < change.time && change.time ≤ time),
    .fact s!"Unbeschränkte Geschäftsfähigkeit bei Übergang t={change.time} belegt"
      change.acquired [authoritySource, "bgb.2.1.adult", "bgb.104.2.persistent-disorder"]]

def deadlineKnown (q : ApprovalRequest) : Guard :=
  .fact "Fristende rechtlich bestimmt (einschließlich §§ 186–188, gegebenenfalls § 193)"
    q.deadlineEstablished [weeksSource, "bgb.186.1.scope", "bgb.187.1.1.event-day",
      "bgb.188.2.1.weeks-and-months", "bgb.193.1.next-working-day"]

def expired (h : ContractHistory) (s : Situation) (time : Tick) : Guard :=
  .all [
    h.requested s time,
    match h.request with
    | none => .fact "Fristende verfügbar" .unknown [weeksSource]
    | some q => match q.firstAfterDeadline with
      | none => .fact "Fristende verfügbar" .unknown [weeksSource]
      | some boundary => .all [
        deadlineKnown q,
        .check s!"Rechtlich vorgegebene Frist abgelaufen (Grenze t={boundary})" (boundary ≤ time)]]

def receiverAllowed (h : ContractHistory) (s : Situation) (m : Communication) : Guard :=
  let time := m.stamp.time
  let request := h.requested s time
  .any [
    .all [.deny request, .any [
      .all [.deny (h.selfApproves s time), statementRecipient m],
      .all [h.selfApproves s time,
        .check "Eigene Genehmigung oder Verweigerung gegenüber dem anderen Teil"
          (m.toRole == .counterparty)]]],
    .all [request, .check "Erklärung nach Aufforderung gegenüber dem anderen Teil"
      (m.toRole == .counterparty)]]

def decisionBase (h : ContractHistory) (s : Situation) (d : Decision) : Guard :=
  let m := d.message
  let own := h.selfApproves s m.stamp.time
  .all [
    m.guard "Genehmigung oder Verweigerung" m.stamp.time,
    .any [
      .all [own, .check "Entscheidung durch nun unbeschränkt geschäftsfähige Person"
        (m.fromRole == .actor)],
      .all [.deny own, .check "Entscheidung durch den gesetzlichen Vertreter"
        (m.fromRole == .representative)]],
    h.receiverAllowed s m]

def permission (h : ContractHistory) : Guard :=
  let knows := Guard.fact "Anderer Teil kannte Minderjährigkeit bei Abschluss"
    h.knewMinority knowledgeSources
  .any [
    .deny knows,
    .all [
      knows,
      .fact "Minderjähriger behauptete bei fehlender Einwilligung ihr Vorliegen"
        h.consentClaimed knowledgeSources,
      .deny (.fact "Anderer Teil kannte Fehlen der Einwilligung bei Abschluss"
        h.knewMissingConsent knowledgeSources)]]

def withdrawalBase (h : ContractHistory) (m : Communication) : Guard :=
  .all [
    h.permission, m.guard "Widerruf § 109" m.stamp.time,
    .check "Widerruf durch anderen Teil gegenüber Minderjährigem oder Vertreter"
      (m.fromRole == .counterparty && (m.toRole == .actor || m.toRole == .representative))]

structure Terminal where
  event : ContractEvent
  eligible : Guard

def Terminal.invalidatedByRequest (terminal : Terminal) (h : ContractHistory)
    (s : Situation) (time : Tick) : Guard :=
  match terminal.event, h.request with
  | .decision d, some q =>
    .all [
      .check "Frühere Entscheidung gegenüber Minderjährigem vor Empfang der Aufforderung"
        (d.message.toRole == .actor && d.message.stamp.time < q.message.stamp.time),
      h.requested s time]
  | _, _ => .bottom

def Terminal.live (terminal : Terminal) (h : ContractHistory) (s : Situation) (time : Tick) : Guard :=
  .all [
    observedTime terminal.event.id terminal.event.time time,
    terminal.eligible,
    .deny (terminal.invalidatedByRequest h s time)]

def completeEvents (h : ContractHistory) : Guard :=
  .fact "Ereignisliste enthält alle einschlägigen Entscheidungen, Widerrufe und §-110-Leistungen bis zum Bezugspunkt"
    (if h.eventsClosed == .no then .unknown else h.eventsClosed) [pendingSource, deemSource, withdrawalSource, "bgb.110.1.performance-and-retroactivity"]

def noTerminal (h : ContractHistory) (s : Situation) (prior : List Terminal) (time : Tick) : Guard :=
  .all [h.completeEvents, .deny (.any (prior.map fun terminal => terminal.live h s time))]

def replay (h : ContractHistory) (s : Situation) (initial : Guard) : List Terminal :=
  h.events.foldl (fun prior e =>
    let legitimacy := match e with
      | .decision d => h.decisionBase s d
      | .withdrawal message => h.withdrawalBase message
      | .performance performance means =>
        .all [performance.guard "Vollständige vertragsmäßige Leistung des Minderjährigen"
          e.time fundsSources, means.guard]
    let eligible := Guard.all [
      initial, .check (e.id ++ ": Ereignis nach oder bei Vertragsschluss") (s.actAt ≤ e.time),
      legitimacy, .deny (h.expired s e.time), h.noTerminal s prior e.time]
    prior ++ [⟨e, eligible⟩]) []

def Terminal.rules (terminal : Terminal) (h : ContractHistory) (s : Situation) : List Rule :=
  let time := terminal.event.time
  let live := terminal.live h s s.asOf
  let subject := Subject.contract s.act
  let observed := some time
  match terminal.event with
  | .decision d =>
    let event := Subject.approval d.message.id
    let invalidated := terminal.invalidatedByRequest h s s.asOf
    let approvalInfo := [mkRule "approval-invalidated-by-request" [earlierSource, recipientSource]
      event .approvalVoided (.all [terminal.eligible, invalidated])
      (h.request.map (·.message.stamp.time)) (h.request.map (·.message.stamp.time))]
    let roleAndProcedure := [mkRule "approval-decision-form" ["bgb.182.2.1.no-same-form"]
      event .consentFormIndependent live observed observed]
    match d.kind with
    | .refuses => approvalInfo ++ roleAndProcedure ++ [
      mkRule "approval-explicit-refusal" approvalSources event .approvalRefused live observed observed,
      mkRule "contract-refusal" approvalSources subject .capacityIneffective live observed observed]
    | .approves =>
      let effectFrom := match d.retroactivity with
        | .statutory => some s.actAt
        | .prospective => observed
        | .undetermined => none
      let timing := Guard.fact "Abweichung oder gesetzliche Rückwirkung nach § 184 Abs. 1 festgestellt"
        (if d.retroactivity == .undetermined then .unknown else .yes)
        ["bgb.184.1.1.later-approval-and-retroactivity"]
      let approvals := approvalInfo ++ roleAndProcedure ++ [
        mkRule "approval-effect-timing" ["bgb.184.1.1.later-approval-and-retroactivity"]
          event .approvalTiming (.all [live, timing]) effectFrom observed,
        mkRule "approval-granted" approvalSources event .approvalGranted live observed observed,
        mkRule "contract-approved" approvalSources subject .capacityEffective live effectFrom observed]
      approvals ++ h.dispositions.map (fun x =>
        let sources := ["bgb.184.2.1.protected-dispositions"]
        mkRule "protected-intermediate-disposition" sources (.disposition x.id) .protectedDisposition
          (.all [
            live, .check "Verfügung vor Genehmigung" (x.stamp.time < time),
            x.stamp.guard "Zwischenverfügung" s.asOf,
            .fact "Zwischenverfügung betrifft Gegenstand des Rechtsgeschäfts" x.sameObject sources,
            .fact ("Geschützter Modus der Verfügung: " ++ reprStr x.mode) x.protectedMode sources,
            .fact "Rückwirkung der Genehmigung nach § 184 Abs. 1"
              (match d.retroactivity with
              | .statutory => .yes | .prospective => .no | .undetermined => .unknown)
              ["bgb.184.1.1.later-approval-and-retroactivity"]]) observed (some x.stamp.time))
  | .withdrawal message =>
    let sources := withdrawalSource :: minorRecipientSource :: knowledgeSources
    [
      mkRule "withdrawal-exercised" sources (.withdrawal message.id) .withdrawalExercised live
        observed observed,
      mkRule "contract-withdrawn" sources subject .capacityIneffective live observed observed
    ]
  | .performance _ _ => [
    mkRule "contract-own-means" fundsSources subject .capacityEffective live s.actAt observed]

def rules (h : ContractHistory) (s : Situation) (initial : Guard) : List Rule :=
  let subject := Subject.contract s.act
  let replayed := h.replay s initial
  let noEnd := h.noTerminal s replayed s.asOf
  let expired := h.expired s s.asOf
  let ordinaryPending := Guard.all [noEnd, .deny expired]
  let fictionalRefusal := Guard.all [initial, noEnd, expired]
  let statusKnown := Guard.any (ordinaryPending :: fictionalRefusal ::
    replayed.map (fun terminal => terminal.live h s s.asOf))
  let entitlementBeforeRestrictions := Guard.all [initial, ordinaryPending]
  let own := h.selfApproves s s.asOf
  let request := h.requested s s.asOf
  let boundary := h.request.bind (·.firstAfterDeadline)
  let requestTime := h.request.map (·.message.stamp.time)
  let priorDeclarationVoided := replayed.any fun terminal =>
    terminal.eligible.established && (terminal.invalidatedByRequest h s s.asOf).established
  let pendingResume := if priorDeclarationVoided then requestTime else none
  let ended := Guard.any (fictionalRefusal :: replayed.map (fun terminal => terminal.live h s s.asOf))
  [
    mkRule "contract-pending" [pendingSource] subject .approvalPending
      (.all [initial, statusKnown]) (pendingResume.orElse fun _ => some s.actAt) pendingResume,
    mkRule "approval-by-representative" [pendingSource, authoritySource] subject .representativeApproves
      (.all [initial, ordinaryPending, .deny own]) s.actAt,
    mkRule "approval-by-person" [authoritySource] subject .personApproves
      (.all [initial, ordinaryPending, own]) (h.capacityChange.map (·.time)),
    mkRule "approval-counterparty-only" [recipientSource] subject .counterpartyOnly
      (.all [initial, request]) requestTime requestTime,
    mkRule "approval-deadline-applies" [recipientSource, weeksSource] subject .deadlineApplies
      (.all [initial, request]) requestTime requestTime,
    mkRule "approval-deemed-refusal" [weeksSource, deemSource] subject .refusalDeemed
      fictionalRefusal boundary,
    mkRule "contract-deemed-refusal" [weeksSource, deemSource] subject .capacityIneffective
      fictionalRefusal boundary,
    mkRule "withdrawal-available" (withdrawalSource :: knowledgeSources) subject .mayWithdraw
      (.all [entitlementBeforeRestrictions, .any [h.permission, .deny h.permission]]) s.actAt,
    mkRule "withdrawal-phase-ended" [withdrawalSource, pendingSource] subject .withdrawalExcluded
      (.all [initial, ended]),
    mkRule "withdrawal-knowledge-bars" knowledgeSources subject .withdrawalExcluded
      (.all [entitlementBeforeRestrictions, .deny h.permission]) s.actAt,
    mkRule "withdrawal-to-minor" (minorRecipientSource :: withdrawalSource :: knowledgeSources)
      subject .minorRecipientPermitted (.all [entitlementBeforeRestrictions, h.permission]) s.actAt
  ] ++ replayed.flatMap (fun terminal => terminal.rules h s)

end ContractHistory

end GermanLegalLean.BGB
