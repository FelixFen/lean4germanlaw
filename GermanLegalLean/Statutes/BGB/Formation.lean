import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.Formation

abbrev bindingSource := "bgb.145.1.binding"
abbrev exclusionSource := "bgb.145.1.binding-exclusion"
abbrev refusalSource := "bgb.146.1.refusal"
abbrev expirySource := "bgb.146.1.deadline-expiry"
abbrev presenceSource := "bgb.147.1.1.immediate"
abbrev liveSource := "bgb.147.1.2.live-communication"
abbrev ordinarySource := "bgb.147.2.1.regular-expectation"
abbrev fixedSource := "bgb.148.1.fixed-period"
abbrev noticeSource := "bgb.149.1.notice-duty"
abbrev priorSource := "bgb.149.1.prior-notice"
abbrev fictionSource := "bgb.149.2.delayed-dispatch-fiction"
abbrev lateSource := "bgb.150.1.1.late-as-offer"
abbrev modificationSource := "bgb.150.2.1.modified-as-refusal-and-offer"

inductive Channel where
  | present | telephone | otherLivePersonToPerson | absent | unknown | disputed
  deriving BEq, Repr

def Channel.matches (channel expected : Channel) : Evidence :=
  match channel with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if channel == expected then .yes else .no

inductive ReplyContent where
  | refuses | unchanged | expanded | restricted | otherwiseChanged | unknown | disputed
  deriving BEq, Repr

def ReplyContent.matches (content expected : ReplyContent) : Evidence :=
  match content with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if content == expected then .yes else .no

/-- Letzte zulässige Zeitmarke einschließlich. Die rechtliche Feststellung
    verwendet die Umstände des Einzelfalls und gegebenenfalls das Fristenrecht. -/
structure Cutoff where
  lastPermitted : Option Tick := none
  assessed : Evidence := .unknown
  deriving Repr

def Cutoff.test (cutoff : Cutoff) (label question : String) (sources : List String)
    (predicate : Tick → Bool) : Guard :=
  .all [
    .fact (label ++ ": rechtlich bestimmt") cutoff.assessed sources,
    match cutoff.lastPermitted with
    | none => .fact (label ++ ": letzte zulässige Zeitmarke fehlt") .unknown sources
    | some last => .check s!"{label}, letzte zulässige Marke t={last}: {question}" (predicate last)]

structure Offer where
  message : Communication
  operativeOffer : Evidence := .unknown
  excludedBinding : Evidence := .unknown
  channel : Channel := .unknown
  specifiedPeriod : Evidence := .unknown
  fixedCutoff : Cutoff := {}
  immediateCutoff : Cutoff := {}
  expectedCutoff : Cutoff := {}
  deriving Repr

structure Reply where
  message : Communication
  addressesThisOffer : Evidence := .unknown
  otherwiseOperative : Evidence := .unknown
  content : ReplyContent := .unknown
  timelyWithRegularTransport : Evidence := .unknown
  proposerOughtToRecognize : Evidence := .unknown
  deriving Repr

/-- Absendung der Anzeige und ihr Zugang sind verschiedene Fallmerkmale. -/
structure Notice where
  id : String
  fromRole : Role
  toRole : Role
  sentAt : Tick
  dispatched : Evidence := .unknown
  attributable : Evidence := .unknown
  addressesThisDelay : Evidence := .unknown
  receiptAt : Option Tick := none
  legalReceipt : Evidence := .unknown
  deriving Repr

/-- Eine bezeichnete Antragsspur mit höchstens einer maßgeblichen Antwort und
    einer ausgewählten Anzeige. Abschluss eines Ereignisbestands ist ein Beleg. -/
structure Facts where
  offer : Offer
  reply : Option Reply := none
  notice : Option Notice := none
  asOf : Tick
  normApplicable : Evidence := .unknown
  ordinaryScope : Evidence := .unknown
  repliesClosed : Evidence := .unknown
  noticesClosed : Evidence := .unknown
  noticeCutoff : Cutoff := {}
  deriving Repr

inductive Effect where
  | bindingAtOffer | bindingExcluded | extinctByRefusalBound | extinctionByLapse
  | immediateWindow | telephoneWindow | otherLiveWindow | expectedWindow | fixedWindow
  | unchangedInTime | delayNoticeDuty | delayPreviouslyNotified | deemedNotLate
  | lateNewOffer | modifiedRefusal | modifiedNewOffer
  deriving BEq, Repr

def Effect.render : Effect → String
  | .bindingAtOffer => "Bindung bei wirksamem Antrag nach § 145, bezogen auf Abgabe und Zugang"
  | .bindingExcluded => "Bindung nach § 145 durch Ausschluss der Gebundenheit ausgenommen"
  | .extinctByRefusalBound =>
    "Der Antrag ist spätestens seit wirksamer Ablehnung erloschen (§ 146)"
  | .extinctionByLapse => "Erlöschen durch Ablauf der Annahmefrist (§ 146)"
  | .immediateWindow => "Sofortige Annahme unter Anwesenden (§ 147 Abs. 1 Satz 1)"
  | .telephoneWindow => "Sofortige Annahme im Fernsprechgespräch (§ 147 Abs. 1 Satz 2)"
  | .otherLiveWindow =>
    "Sofortige Annahme bei sonstiger technischer Kommunikation von Person zu Person (§ 147 Abs. 1 Satz 2)"
  | .expectedWindow => "Nach regelmäßigen Umständen erwartbarer Zugang der Antwort (§ 147 Abs. 2)"
  | .fixedWindow => "Vom Antragenden bestimmte Annahmefrist (§ 148)"
  | .unchangedInTime => "Inhaltlich unveränderte Annahmeerklärung rechtzeitig zugegangen"
  | .delayNoticeDuty => "Pflicht zur unverzüglichen Verzögerungsanzeige bei Empfang (§ 149 Satz 1)"
  | .delayPreviouslyNotified => "Frühere Verzögerungsanzeige schließt erneute Anzeigepflicht aus (§ 149 Satz 1)"
  | .deemedNotLate => "Tatsächlich verspätete Annahme gilt als nicht verspätet (§ 149 Satz 2)"
  | .lateNewOffer => "Verspätete Annahme gilt als neuer Antrag (§ 150 Abs. 1)"
  | .modifiedRefusal => "Inhaltlich abgeänderte Annahme gilt als Ablehnung (§ 150 Abs. 2)"
  | .modifiedNewOffer => "Inhaltlich abgeänderte Annahme gilt zugleich als neuer Antrag (§ 150 Abs. 2)"

/-- §§ 130–131 und die sonstige Wirksamkeit der Erklärungen sind Fallprämissen. -/
def directedAt (message : Communication) (label : String) (asOf : Tick)
    (sender recipient : Role) : Guard :=
  .all [
    message.stamp.guard (label ++ " " ++ message.id) asOf,
    .check (label ++ ": richtiger Erklärender und richtiger Empfänger")
      (message.fromRole == sender && message.toRole == recipient),
    .fact (label ++ ": Erklärung rechtlich zur angegebenen Rolle zurechenbar") message.actorAuthorized]

def Offer.active (offer : Offer) (asOf : Tick) : Guard :=
  .all [
    directedAt offer.message "Antrag" asOf .actor .counterparty,
    .fact "Wirksamer Antrag auf Abschluss gerade des untersuchten Vertrags" offer.operativeOffer
      [bindingSource]]

def Facts.base (facts : Facts) : Guard :=
  .all [
    .fact "Anwendung der gepinnten BGB-Fassung auf diese Antragsspur" facts.normApplicable,
    .fact "Zugangsabhängiger Standardfall ohne Sonderregel oder andere Beendigung des Antrags"
      facts.ordinaryScope,
    facts.offer.active facts.asOf]

def Facts.bindingRules (facts : Facts) : List (Branch Effect) :=
  let offer := facts.offer
  let excluded := Guard.fact "Antragender hat die Bindung ausgeschlossen"
    offer.excludedBinding [exclusionSource]
  [⟨"binding-at-offer", [bindingSource, exclusionSource], offer.message.id, .bindingAtOffer,
      .all [facts.base, .deny excluded], some offer.message.stamp.time⟩,
   ⟨"binding-excluded", [exclusionSource], offer.message.id, .bindingExcluded,
      .all [facts.base, excluded], some offer.message.stamp.time⟩]

structure DeadlineBranch where
  id : String
  sources : List String
  label : String
  effect : Effect
  applies : Guard
  cutoff : Cutoff

def DeadlineBranch.test (window : DeadlineBranch) (offerAt : Tick)
    (question : String) (predicate : Tick → Bool) : Guard :=
  .all [window.applies,
    window.cutoff.test window.label question window.sources
      (fun last => offerAt ≤ last && predicate last)]

def Offer.deadlines (offer : Offer) : List DeadlineBranch :=
  let specified := Guard.fact "Antragender hat eine bestimmte Annahmefrist gesetzt"
    offer.specifiedPeriod [fixedSource]
  let ordinaryChannel := fun label channel sources =>
    Guard.all [.deny specified, .fact label (offer.channel.matches channel) sources]
  [⟨"window-present", [presenceSource], "Sofort unter Anwesenden", .immediateWindow,
     ordinaryChannel "Antrag unter Anwesenden" .present [presenceSource], offer.immediateCutoff⟩,
   ⟨"window-telephone", [presenceSource, liveSource], "Sofort im Fernsprechgespräch", .telephoneWindow,
     ordinaryChannel "Antrag im Fernsprechgespräch von Person zu Person" .telephone [liveSource],
     offer.immediateCutoff⟩,
   ⟨"window-other-live", [presenceSource, liveSource], "Sofort bei sonstiger technischer Einrichtung",
     .otherLiveWindow, ordinaryChannel "Sonstige technische Einrichtung von Person zu Person"
       .otherLivePersonToPerson [liveSource], offer.immediateCutoff⟩,
   ⟨"window-absent", [ordinarySource], "Erwartbarer Antwortzugang unter regelmäßigen Umständen",
     .expectedWindow, ordinaryChannel "Antrag unter Abwesenden" .absent [ordinarySource],
     offer.expectedCutoff⟩,
   ⟨"window-fixed", [fixedSource], "Vom Antragenden bestimmte Frist", .fixedWindow,
     specified, offer.fixedCutoff⟩]

def Facts.deadlineRules (facts : Facts) : List (Branch Effect) :=
  let offer := facts.offer
  offer.deadlines.map fun branch =>
    ⟨branch.id, branch.sources, offer.message.id, branch.effect,
      .all [facts.base, branch.test offer.message.stamp.time "Grenze liegt nach oder bei Zugang des Antrags"
        (fun _ => true)], some offer.message.stamp.time⟩

def Facts.testDeadline (facts : Facts) (label : String) (test : Tick → Bool) : Guard :=
  .any (facts.offer.deadlines.map fun branch => branch.test facts.offer.message.stamp.time label test)

def Facts.withinDeadline (facts : Facts) (label : String) (time : Tick) : Guard :=
  facts.testDeadline s!"{label} t={time} innerhalb der Frist" (time ≤ ·)

def Facts.afterDeadline (facts : Facts) (label : String) (time : Tick) : Guard :=
  facts.testDeadline s!"{label} t={time} nach Ablauf der Frist" (· < time)

def Reply.qualifiesAt (reply : Reply) (offer : Offer) (asOf : Tick) : Guard :=
  .all [
    directedAt reply.message "Antwort" asOf .counterparty .actor,
    .check "Abgabe der Antwort nach oder bei Zugang des Antrags"
      (offer.message.stamp.time ≤ reply.message.stamp.madeAt),
    .fact "Antwort bezieht sich auf den bezeichneten Antrag" reply.addressesThisOffer,
    .fact "Antwort erfüllt die übrigen Anforderungen an die Erklärung im untersuchten Ausschnitt"
      reply.otherwiseOperative]

def Reply.unchanged (reply : Reply) : Guard :=
  .fact "Antwort ist Annahme ohne Inhaltsänderung" (reply.content.matches .unchanged)

def Reply.modified (reply : Reply) : Guard :=
  .any [
    .fact "Erweiterung gegenüber dem Antrag" (reply.content.matches .expanded) [modificationSource],
    .fact "Einschränkung gegenüber dem Antrag" (reply.content.matches .restricted) [modificationSource],
    .fact "Sonstige Änderung gegenüber dem Antrag" (reply.content.matches .otherwiseChanged)
      [modificationSource]]

def Facts.unchangedLate (facts : Facts) (reply : Reply) : Guard :=
  .all [facts.base, reply.qualifiesAt facts.offer facts.asOf, reply.unchanged,
    facts.afterDeadline "Zugang der Antwort" reply.message.stamp.time]

def Facts.regularTransport (facts : Facts) (reply : Reply) : Guard :=
  .all [
    facts.withinDeadline "Absendung der Antwort" reply.message.stamp.madeAt,
    .fact "Bei regelmäßiger Beförderung wäre diese Antwort rechtzeitig zugegangen"
      reply.timelyWithRegularTransport [noticeSource],
    .fact "Der Antragende musste die hypothetische Rechtzeitigkeit erkennen"
      reply.proposerOughtToRecognize [noticeSource]]

def Notice.dispatchGuard (notice : Notice) (asOf : Tick) : Guard :=
  .all [
    .check s!"Anzeige {notice.id}: Absendung t={notice.sentAt} bis zum Bezugspunkt" (notice.sentAt ≤ asOf),
    .check s!"Anzeige {notice.id}: vom Antragenden an den Annehmenden"
      (notice.fromRole == .actor && notice.toRole == .counterparty),
    .fact s!"Anzeige {notice.id}: Absendung" notice.dispatched [noticeSource],
    .fact s!"Anzeige {notice.id}: dem Antragenden zurechenbar" notice.attributable [noticeSource],
    .fact s!"Anzeige {notice.id}: teilt gerade diese Verzögerung mit" notice.addressesThisDelay
      [noticeSource]]

def Notice.priorGuard (notice : Notice) (replyAt asOf : Tick) : Guard :=
  .all [
    notice.dispatchGuard (min replyAt asOf),
    .check s!"Anzeige {notice.id}: Absendung vor Empfang der Annahmeerklärung"
      (notice.sentAt < replyAt),
    .fact s!"Anzeige {notice.id}: rechtlich wirksamer Zugang" notice.legalReceipt [priorSource],
    match notice.receiptAt with
    | none => .fact s!"Anzeige {notice.id}: Zeitpunkt eines etwaigen Zugangs fehlt" .unknown [priorSource]
    | some time => .check s!"Anzeige {notice.id}: Zugang t={time} vor Empfang der Annahmeerklärung und bis zum Bezugspunkt"
        (notice.sentAt ≤ time && time < replyAt && time ≤ asOf)]

def Facts.inNotices (facts : Facts) (label : String) (sources : List String)
    (test : Notice → Guard) : Guard :=
  let other := Guard.fact (label ++ ": anderes einschlägiges Ereignis")
    (absentEvidence facts.noticesClosed) sources
  match facts.notice with
  | none => other
  | some notice => .any [test notice, other]

def Facts.priorNotice (facts : Facts) (reply : Reply) : Guard :=
  facts.inNotices "Frühere Verzögerungsanzeige" [priorSource]
    (·.priorGuard reply.message.stamp.time facts.asOf)

def Facts.testNoticeCutoff (facts : Facts) (reply : Reply) (question : String)
    (test : Tick → Bool) : Guard :=
  facts.noticeCutoff.test "Unverzügliche Absendung der Verzögerungsanzeige" question
    [noticeSource, fictionSource] (fun last => reply.message.stamp.time ≤ last && test last)

def Facts.promptDispatch (facts : Facts) (reply : Reply) : Guard :=
  facts.inNotices "Rechtzeitige Absendung einer Verzögerungsanzeige" [noticeSource, fictionSource]
    (fun notice => .all [notice.dispatchGuard facts.asOf, .any [
      .check "Absendung spätestens bei Empfang der Annahmeerklärung"
        (notice.sentAt ≤ reply.message.stamp.time),
      facts.testNoticeCutoff reply s!"Absendung t={notice.sentAt} innerhalb der zugestandenen Zeit"
        (notice.sentAt ≤ ·)]])

/-- Die Fiktion kann durch sachliche Gegenbelege oder rechtzeitige Anzeige
    endgültig ausgeschlossen werden. Eine laufende Anzeigefrist genügt dazu nicht. -/
def Facts.fictionPrevented (facts : Facts) (reply : Reply) : Guard :=
  .any [.deny (facts.regularTransport reply), facts.priorNotice reply, facts.promptDispatch reply]

def Facts.fictionApplies (facts : Facts) (reply : Reply) : Guard :=
  .all [facts.unchangedLate reply, facts.regularTransport reply, .deny (facts.priorNotice reply),
    facts.testNoticeCutoff reply s!"Bezugspunkt t={facts.asOf} nach zulässiger Absendung" (· < facts.asOf),
    .deny (facts.promptDispatch reply)]

def Facts.noticeRules (facts : Facts) (reply : Reply) : List (Branch Effect) :=
  let basis := Guard.all [facts.unchangedLate reply, facts.regularTransport reply]
  let previous := facts.priorNotice reply
  let receivedAt := some reply.message.stamp.time
  [⟨"delay-notice-duty", [noticeSource, priorSource], facts.offer.message.id, .delayNoticeDuty,
      .all [basis, .deny previous], receivedAt⟩,
   ⟨"delay-notice-already-given", [noticeSource, priorSource], facts.offer.message.id, .delayPreviouslyNotified,
      .all [basis, previous], receivedAt⟩,
   ⟨"delay-deemed-not-late", [noticeSource, priorSource, fictionSource], reply.message.id,
      .deemedNotLate, facts.fictionApplies reply, receivedAt⟩]

def Facts.lateAsOffer (facts : Facts) (reply : Reply) : Guard :=
  .all [facts.unchangedLate reply, facts.fictionPrevented reply]

def Facts.reclassificationRules (facts : Facts) (reply : Reply) : List (Branch Effect) :=
  let modified := Guard.all [facts.base, reply.qualifiesAt facts.offer facts.asOf, reply.modified]
  let receivedAt := some reply.message.stamp.time
  [⟨"late-response-as-offer", [lateSource, noticeSource, priorSource, fictionSource], reply.message.id,
      .lateNewOffer, facts.lateAsOffer reply, receivedAt⟩,
   ⟨"modified-response-as-refusal", [modificationSource], facts.offer.message.id, .modifiedRefusal,
      modified, receivedAt⟩,
   ⟨"modified-response-as-offer", [modificationSource], reply.message.id, .modifiedNewOffer,
      modified, receivedAt⟩]

def Reply.refusal (reply : Reply) : Guard :=
  .any [.fact "Antwort lehnt Antrag ab" (reply.content.matches .refuses) [refusalSource], reply.modified]

def Facts.noTimelyReply (facts : Facts) : Guard :=
  .all [
    .fact "Antwortakte für die Fristprüfung abgeschlossen, einschließlich § 149-relevanter Antworten"
      facts.repliesClosed [expirySource],
    match facts.reply with
    | none => .top
    | some reply =>
      if facts.asOf < reply.message.stamp.time then
        .fact "§ 149-relevante Einordnung der zum Bezugspunkt noch ausstehenden Antwort"
          .unknown [expirySource, noticeSource]
      else
        .any [.deny (reply.qualifiesAt facts.offer facts.asOf), .deny reply.unchanged,
          .all [facts.afterDeadline "Zugang der Antwort" reply.message.stamp.time,
            facts.fictionPrevented reply]]]

def Facts.noEarlierRefusal (facts : Facts) : Guard :=
  match facts.reply with
  | none => .top
  | some reply => .deny (.all [reply.qualifiesAt facts.offer facts.asOf, reply.refusal,
      facts.withinDeadline "Zugang der Ablehnung" reply.message.stamp.time])

def Facts.expiryRules (facts : Facts) : List (Branch Effect) :=
  let offerId := facts.offer.message.id
  let timeExpiry : Branch Effect :=
    ⟨"extinct-after-deadline", [expirySource], offerId, .extinctionByLapse,
      .all [facts.base, facts.afterDeadline "Bezugspunkt" facts.asOf,
        facts.noTimelyReply, facts.noEarlierRefusal], none⟩
  match facts.reply with
  | none => [timeExpiry]
  | some reply =>
    let base := Guard.all [facts.base, reply.qualifiesAt facts.offer facts.asOf,
      .fact "Maßgebliche Antwortfolge abgeschlossen, keine konkurrierende Annahme"
        facts.repliesClosed [refusalSource]]
    let receivedAt := some reply.message.stamp.time
    [⟨"extinction-bound-after-refusal", [refusalSource], offerId, .extinctByRefusalBound,
      .all [base, .fact "Antwort lehnt Antrag ab" (reply.content.matches .refuses) [refusalSource]],
      receivedAt⟩,
     ⟨"extinction-bound-after-modified-response", [refusalSource, modificationSource], offerId,
       .extinctByRefusalBound, .all [base, reply.modified], receivedAt⟩, timeExpiry]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  let initial := facts.bindingRules ++ facts.deadlineRules ++ facts.expiryRules
  match facts.reply with
  | none => initial
  | some reply =>
    let receivedAt := reply.message.stamp.time
    let inTime := facts.offer.deadlines.map fun window =>
      Branch.mk ("unchanged-response-in-time-" ++ window.id) window.sources reply.message.id
        .unchangedInTime (.all [facts.base, reply.qualifiesAt facts.offer facts.asOf, reply.unchanged,
          window.test facts.offer.message.stamp.time s!"Zugang t={receivedAt} innerhalb der Frist"
            (receivedAt ≤ ·)]) (some receivedAt)
    initial ++ inTime ++ facts.noticeRules reply ++ facts.reclassificationRules reply

def Facts.hasEffect (facts : Facts) (effect : Effect) : Bool :=
  facts.rules.any fun rule => rule.outcome == effect && rule.supported

private theorem guardExclusive (guard : Guard) (positive : Bool) :
    guard.Holds positive → ¬ guard.Holds (!positive) := by
  induction guard generalizing positive with
  | atom premise =>
    cases positive <;> cases evidence : premise.evidence <;> simp [Guard.Holds, evidence]
  | constant value => cases value <;> cases positive <;> simp [Guard.Holds]
  | neg child ih => exact ih (!positive)
  | conj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL false evidence opposed.1
      · exact ihR false evidence opposed.2
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL true support.1 evidence
      · exact ihR true support.2 evidence
  | disj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL false support.1 evidence
      · exact ihR false support.2 evidence
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL true evidence opposed.1
      · exact ihR true evidence opposed.2

/-- Die fiktive Rechtzeitigkeit und die Umdeutung wegen Verspätung derselben
    Antwort schließen sich unter den tatsächlichen Bedingungen der beiden Regeln aus. -/
theorem fiction_excludes_late_offer (facts : Facts) (reply : Reply) :
    (facts.fictionApplies reply).Holds true → ¬ (facts.lateAsOffer reply).Holds true := by
  intro fiction late
  simp only [Facts.fictionApplies, Guard.all, Guard.Holds, Guard.deny, Bool.not_true, if_true] at fiction
  simp only [Facts.lateAsOffer, Facts.fictionPrevented, Guard.all, Guard.any, Guard.Holds,
    Guard.deny, Bool.not_true, if_true] at late
  rcases fiction with ⟨_, regular, prior, _, dispatch⟩
  rcases late.2 with rejected | already | punctual
  · exact guardExclusive (facts.regularTransport reply) true regular rejected
  · exact guardExclusive (facts.priorNotice reply) true already prior
  · exact guardExclusive (facts.promptDispatch reply) true punctual dispatch

namespace Examples

def knownMessage (id : String) (sender recipient : Role) (sent received : Tick) : Communication :=
  ⟨id, ⟨sent, received, .yes, .yes⟩, sender, recipient, .yes⟩

def assessedCutoff (last : Tick) : Cutoff := ⟨some last, .yes⟩

def standard : Facts := {
  offer := {
    message := knownMessage "Antrag A" .actor .counterparty 9 10
    operativeOffer := .yes
    excludedBinding := .no
    channel := .absent
    specifiedPeriod := .no
    expectedCutoff := assessedCutoff 20 }
  asOf := 21
  normApplicable := .yes
  ordinaryScope := .yes
  repliesClosed := .yes }

def answer (content : ReplyContent) (sent received : Tick) : Reply := {
  message := knownMessage "Antwort B" .counterparty .actor sent received
  addressesThisOffer := .yes
  otherwiseOperative := .yes
  content }

def optOut : Facts :=
  { standard with offer := { standard.offer with excludedBinding := .yes }, asOf := 10 }

def unclearOffer : Facts :=
  { standard with offer := { standard.offer with operativeOffer := .unknown }, asOf := 10 }

def refusal : Facts := { standard with reply := some (answer .refuses 14 15), asOf := 21 }
def repliesOpen : Facts := { standard with repliesClosed := .unknown }

def immediate (channel : Channel) : Facts := {
  standard with
  offer := { standard.offer with channel, immediateCutoff := assessedCutoff 11 }
  reply := some (answer .unchanged 11 11)
  asOf := 11 }

def notImmediate : Facts := {
  immediate .present with reply := some (answer .unchanged 12 12), asOf := 12 }

def expectedEdge : Facts := { standard with reply := some (answer .unchanged 19 20), asOf := 20 }

def expectedOpen : Facts := {
  expectedEdge with offer := { expectedEdge.offer with expectedCutoff := {} }, asOf := 21 }

def fixedShort : Facts := {
  standard with
  offer := { standard.offer with specifiedPeriod := .yes, fixedCutoff := assessedCutoff 15 }
  reply := some (answer .unchanged 16 17) }

def fixedOpen : Facts := { fixedShort with offer := { fixedShort.offer with fixedCutoff := {} } }

def lateReply : Reply := {
  answer .unchanged 19 24 with timelyWithRegularTransport := .yes, proposerOughtToRecognize := .yes }

def fiction : Facts := {
  standard with
  reply := some lateReply
  asOf := 26
  noticeCutoff := assessedCutoff 25
  noticesClosed := .yes }

def fictionPending : Facts := { fiction with asOf := 25 }
def noticeRecordOpen : Facts := { fiction with noticesClosed := .unknown }

def delayNotice (sent : Tick) : Notice := {
  id := "Verzögerungsanzeige N"
  fromRole := .actor
  toRole := .counterparty
  sentAt := sent
  dispatched := .yes
  addressesThisDelay := .yes
  attributable := .yes }

def promptNotice : Facts := { fiction with notice := some (delayNotice 25) }

def priorNotice : Facts := {
  fiction with notice := some { delayNotice 21 with receiptAt := some 22, legalReceipt := .yes } }

def laterEvents : Facts := {
  fiction with
  asOf := 21
  notice := some { delayNotice 22 with receiptAt := some 23, legalReceipt := .yes } }

def lateNotice : Facts := { fiction with notice := some (delayNotice 26) }

def wrongNotice : Facts := {
  fiction with notice := some { delayNotice 25 with toRole := .other } }

def notRecognizable : Facts := {
  fiction with reply := some { lateReply with proposerOughtToRecognize := .no }, asOf := 24 }

def recognitionDisputed : Facts := {
  fiction with reply := some { lateReply with proposerOughtToRecognize := .disputed } }

def expandedReply : Facts := {
  standard with reply := some (answer .expanded 14 15), asOf := 15 }

def restrictedReply : Facts := { fiction with reply := some { lateReply with content := .restricted } }

def otherChangedReply : Facts := {
  standard with reply := some (answer .otherwiseChanged 15 16), asOf := 16 }

def wrongReplyRecipient : Facts := {
  standard with reply := some { answer .unchanged 14 15 with
    message := knownMessage "Antwort an Dritte" .counterparty .other 14 15 } }

def specialScope : Facts := { expectedEdge with ordinaryScope := .no }

def toCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase := {
  id, description
  findings := facts.rules.map (Branch.map Effect.render)
  asOf := some facts.asOf
  premises := [⟨"Rollen in der Antragsspur sind Antragender und Angebotsempfänger", .yes, .casePremise, []⟩]
  issues := issues ++ ["Die Aussagen betreffen Bindung, rechtzeitige Annahme gegenüber dem Antragenden und gesetzliche Umdeutung. Der Vertragsschluss im Übrigen bleibt gesondert zu prüfen."] }

end Examples

open Examples in
def package : Package := {
  id := "formation"
  title := "Antrag, Annahme und Annahmefrist (§§ 145–150 BGB)"
  cases := [
    toCase "A-binding-opt-out"
      "A macht bei t=10 einen wirksamen Antrag und schließt die Gebundenheit ausdrücklich aus." optOut,
    toCase "A-offer-quality-open"
      "Der Zugang bei t=10 ist belegt. Ob die Erklärung ein wirksamer Antrag ist, bleibt offen."
      unclearOffer ["Die rechtliche Einordnung der Erklärung, etwa als bloße Aufforderung zur Abgabe eines Angebots, wird als externe Feststellung benötigt."],
    toCase "A-refusal" "B lehnt gegenüber A bei t=15 vor der Fristgrenze t=20 wirksam ab." refusal,
    toCase "A-unanswered" "Bis zum Bezugspunkt t=21 steht das Ausbleiben einer maßgeblichen Antwort fest."
      standard,
    toCase "A-reply-record-open" "Es ist keine Antwort ausgewählt. Die Antwortakte bleibt offen."
      repliesOpen,
    toCase "A-present" "Im Gespräch vor Ort ist t=11 der festgestellte letzte maßgebliche Sofortzeitpunkt. Die Antwort geht bei t=11 zu."
      (immediate .present),
    toCase "A-present-too-late" "Im Gespräch vor Ort ist t=11 die Sofortgrenze. B erklärt die Annahme erst bei t=12."
      notImmediate,
    toCase "A-telephone" "Die unveränderte Antwort im Telefonat geht bei t=11 sofort zu."
      (immediate .telephone),
    toCase "A-other-live" "A und B sprechen unmittelbar per Videokonferenz. Die unveränderte Antwort geht bei t=11 sofort zu."
      (immediate .otherLivePersonToPerson),
    toCase "A-ordinary-edge" "Bei einem Angebot unter Abwesenden geht die unveränderte Antwort gerade am letzten rechtzeitig erwartbaren Zeitpunkt t=20 zu."
      expectedEdge,
    toCase "A-ordinary-cutoff-open" "A und B sind abwesend. Wann A unter regelmäßigen Umständen mit dem Zugang rechnen durfte, ist offen."
      expectedOpen,
    toCase "A-fixed-shorter" "Ausdrücklich bestimmte Frist bis t=15. Ohne Bestimmung wäre t=20 maßgeblich. B sendet bei t=16 und die Antwort erreicht A bei t=17."
      fixedShort,
    toCase "A-fixed-cutoff-open" "A hat eine Frist bestimmt. Ihr rechtliches Ende ist ungeklärt."
      fixedOpen,
    toCase "A-late-fiction" "B sendet bei t=19, A empfängt bei t=24 nach der Grenze t=20. Regelmäßige Beförderung wäre erkennbar rechtzeitig gewesen. Bis t=26 gibt es keine Anzeige, t=25 war die rechtlich bestimmte Anzeigegrenze."
      fiction,
    toCase "A-notice-window-running" "Die Antwort ist verspätet zugegangen, die Unverzüglichkeitsgrenze für die Anzeige ist am Bezugspunkt t=25 noch erreichbar."
      fictionPending ["Weitere Ereignisse können die Beurteilung nach § 149 verändern."],
    toCase "A-notice-record-open" "Die Anzeigegrenze t=25 ist vorbei. Die Akte zu einer möglichen Anzeige ist unvollständig."
      noticeRecordOpen,
    toCase "A-notice-prompt-dispatch" "A sendet die zutreffend adressierte Anzeige bei t=25. Ihr Zugang ist unbekannt."
      promptNotice,
    toCase "A-notice-already-given" "A kann die Verzögerung bereits anhand der Sendungsverfolgung erkennen. B empfängt die Anzeige bei t=22 vor dem Zugang der Annahmeerklärung bei A bei t=24."
      priorNotice,
    toCase "A-events-after-assessment" "Die Chronik enthält eine spätere Antwort bei t=24 und eine spätere Anzeige mit Zugang bei t=23. Maßgeblicher Bezugspunkt ist t=21."
      laterEvents,
    toCase "A-notice-dispatched-late" "A übersendet die Anzeige erst bei t=26 nach der vorgegebenen Anzeigegrenze t=25."
      lateNotice,
    toCase "A-notice-wrong-recipient" "A sendet bei t=25 allein an einen unzuständigen Dritten. Die Anzeigeakte ist abgeschlossen."
      wrongNotice,
    toCase "A-delay-not-recognizable" "Die hypothetisch rechtzeitige Beförderung steht fest. A musste sie ausdrücklich nicht erkennen."
      notRecognizable,
    toCase "A-recognizability-disputed" "Ob A die hypothetische Rechtzeitigkeit erkennen musste, ist widersprüchlich belegt."
      recognitionDisputed,
    toCase "A-expanded" "B erklärt bei t=15 innerhalb der Frist die Annahme mit einer Erweiterung."
      expandedReply,
    toCase "A-restricted" "B erklärt eine Einschränkung. Der Zugang bei A erfolgt nach der Frist bei t=24."
      restrictedReply,
    toCase "A-other-change" "B ändert bei t=16 innerhalb der Frist eine zuvor bestimmte Lieferzeit."
      otherChangedReply,
    toCase "A-wrong-reply-recipient" "B erklärt eine unveränderte Annahme wirksam gegenüber einem Dritten. A erhält sie nicht. Die Antwortakte ist abgeschlossen."
      wrongReplyRecipient,
    toCase "A-special-scope" "Der Fall erfordert Prüfung eines Verzichts auf die Annahmeerklärung gegenüber A nach § 151."
      specialScope ["§ 151 BGB und ein Vertragsschluss ohne Zugang einer Annahmeerklärung liegen außerhalb des Pakets."] ] }

open Examples in
theorem binding_and_exclusion :
    standard.hasEffect .bindingAtOffer = true ∧ optOut.hasEffect .bindingExcluded = true ∧
    optOut.hasEffect .bindingAtOffer = false ∧ unclearOffer.hasEffect .bindingAtOffer = false := by decide

open Examples in
theorem refusal_and_silent_lapse :
    refusal.hasEffect .extinctByRefusalBound = true ∧ refusal.hasEffect .extinctionByLapse = false ∧
    standard.hasEffect .extinctionByLapse = true ∧ repliesOpen.hasEffect .extinctionByLapse = false := by decide

open Examples in
theorem immediate_channels_and_late_reply :
    (immediate .present).hasEffect .immediateWindow = true ∧
    (immediate .telephone).hasEffect .telephoneWindow = true ∧
    (immediate .otherLivePersonToPerson).hasEffect .otherLiveWindow = true ∧
    (immediate .present).hasEffect .unchangedInTime = true ∧
    notImmediate.hasEffect .lateNewOffer = true := by decide

open Examples in
theorem expected_access_boundary :
    expectedEdge.hasEffect .expectedWindow = true ∧ expectedEdge.hasEffect .unchangedInTime = true ∧
    expectedOpen.hasEffect .unchangedInTime = false ∧ expectedOpen.hasEffect .extinctionByLapse = false := by decide

open Examples in
theorem specified_period_overrides_and_stays_open :
    fixedShort.hasEffect .fixedWindow = true ∧ fixedShort.hasEffect .expectedWindow = false ∧
    fixedShort.hasEffect .lateNewOffer = true ∧ fixedOpen.hasEffect .expectedWindow = false ∧
    fixedOpen.hasEffect .lateNewOffer = false := by decide

open Examples in
theorem fictional_timeliness_prevents_late_conversion_and_expiry :
    fiction.hasEffect .delayNoticeDuty = true ∧ fiction.hasEffect .deemedNotLate = true ∧
    fiction.hasEffect .lateNewOffer = false ∧ fiction.hasEffect .extinctionByLapse = false ∧
    fiction.hasEffect .unchangedInTime = false := by decide

open Examples in
theorem open_notice_or_recognizability :
    fictionPending.hasEffect .deemedNotLate = false ∧ fictionPending.hasEffect .lateNewOffer = false ∧
    fictionPending.hasEffect .extinctionByLapse = false ∧
    noticeRecordOpen.hasEffect .deemedNotLate = false ∧ noticeRecordOpen.hasEffect .lateNewOffer = false ∧
    recognitionDisputed.hasEffect .deemedNotLate = false ∧
    recognitionDisputed.hasEffect .lateNewOffer = false := by decide

open Examples in
theorem prior_notice_and_timely_dispatch_prevent_fiction :
    promptNotice.hasEffect .delayNoticeDuty = true ∧ promptNotice.hasEffect .deemedNotLate = false ∧
    promptNotice.hasEffect .lateNewOffer = true ∧ priorNotice.hasEffect .delayPreviouslyNotified = true ∧
    priorNotice.hasEffect .delayNoticeDuty = false ∧ priorNotice.hasEffect .deemedNotLate = false ∧
    priorNotice.hasEffect .lateNewOffer = true := by decide

open Examples in
theorem later_events_leave_expiry_open :
    (laterEvents.priorNotice lateReply).established = false ∧
    laterEvents.noTimelyReply.established = false ∧
    laterEvents.noTimelyReply.established false = false ∧
    laterEvents.hasEffect .extinctionByLapse = false := by decide

open Examples in
theorem delayed_and_wrong_recipient_notice :
    lateNotice.hasEffect .deemedNotLate = true ∧ wrongNotice.hasEffect .deemedNotLate = true ∧
    notRecognizable.hasEffect .delayNoticeDuty = false ∧ notRecognizable.hasEffect .lateNewOffer = true := by decide

open Examples in
theorem changed_reply_refuses_and_makes_offer :
    expandedReply.hasEffect .modifiedRefusal = true ∧ expandedReply.hasEffect .modifiedNewOffer = true ∧
    expandedReply.hasEffect .extinctByRefusalBound = true ∧ restrictedReply.hasEffect .modifiedNewOffer = true ∧
    restrictedReply.hasEffect .deemedNotLate = false ∧ restrictedReply.hasEffect .lateNewOffer = false ∧
    otherChangedReply.hasEffect .modifiedNewOffer = true := by decide

open Examples in
theorem required_reply_recipient_and_scope :
    wrongReplyRecipient.hasEffect .unchangedInTime = false ∧
    wrongReplyRecipient.hasEffect .extinctionByLapse = true ∧
    specialScope.hasEffect .unchangedInTime = false := by decide

end GermanLegalLean.BGB.Formation
