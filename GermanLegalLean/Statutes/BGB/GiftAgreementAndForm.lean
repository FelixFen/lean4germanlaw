import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.GiftAgreementAndForm

open AvoidanceGrounds (Moment Observation)

abbrev agreementSource := "bgb.516.1.1.transfer-from-donor-assets-with-agreed-gratuity"
abbrev invitationSource := "bgb.516.2.1.request-to-declare-acceptance-with-reasonable-deadline"
abbrev fictionSource := "bgb.516.2.2.acceptance-after-deadline-without-earlier-refusal"
abbrev restitutionSource := "bgb.516.2.3.recovery-after-refusal-via-unjust-enrichment"
abbrev omissionSource := "bgb.517.1.omission-of-acquisition"
abbrev renunciationSource := "bgb.517.1.renunciation-before-final-acquisition"
abbrev inheritanceSource := "bgb.517.1.disclaimer-of-inheritance"
abbrev legacySource := "bgb.517.1.disclaimer-of-legacy"
abbrev giftFormSource := "bgb.518.1.1.notarial-recording-of-gift-promise"
abbrev debtPromiseSource := "bgb.518.1.2.notarial-recording-of-independent-debt-promise"
abbrev debtRecognitionSource := "bgb.518.1.2.notarial-recording-of-debt-acknowledgment"
abbrev cureSource := "bgb.518.2.1.cure-through-actual-performance"

private def fact (sources : List String) (description : String) (value : Evidence) : Guard :=
  .fact description value sources

private def gap (sources : List String) (description : String) : Guard := fact sources description .unknown

private def instant (observation : Observation) : Option Tick := observation.when?.bind Moment.tick?

private def compareEvents (first second : Observation) (accept : Moment → Moment → Bool)
    (description : String) (sources : List String) : Guard :=
  match first, second with
  | .occurred a, .occurred b => .check description (accept a b)
  | .disputed, _ | _, .disputed => fact sources description .disputed
  | .absent, _ | _, .absent => fact sources description .no
  | _, _ => gap sources description

private def before (first second : Moment) : Bool := first.noLaterThan second && !second.noLaterThan first

private def sameTime (first second : Moment) : Bool := first.noLaterThan second && second.noLaterThan first

structure GiftRef where
  transaction : String
  donor : String
  donee : String
  subject : String
  deriving BEq, Repr

def GiftRef.identified (ref : GiftRef) : Guard :=
  .check "Zuwendung, Parteien und zugewendeter Gegenstand sind konkret bezeichnet"
    (!ref.transaction.isEmpty && !ref.donor.isEmpty && !ref.donee.isEmpty &&
      ref.donor != ref.donee && !ref.subject.isEmpty)

structure Review where
  ref : GiftRef
  asOf : Moment
  pinnedTextApplies : Evidence := .unknown
  deriving Repr

def Review.scope (review : Review) (sources : List String) : Guard := .all [review.ref.identified,
  fact sources "Der gepinnte Vorschriftentext gilt für genau diesen Vorgang" review.pinnedTextApplies]

private def onSameGift (review : Review) (ref : GiftRef) (sources : List String) (condition : Guard) : Guard :=
  if ref == review.ref then condition
  else gap sources "Befund zur genau bezeichneten Zuwendung und zu ihren Parteien fehlt"

structure Transfer where
  ref : GiftRef
  effected : Observation
  outOfDonorsAssets : Evidence := .unknown
  enrichedDonee : Evidence := .unknown
  freeDispositionIntended : Evidence := .unknown
  withoutPriorDoneeWill : Evidence := .unknown
  deriving Repr

def Transfer.established (transfer : Transfer) (review : Review) (sources : List String) : Guard :=
  onSameGift review transfer.ref sources (.all [review.scope sources,
    transfer.effected.seen review.asOf "Tatsächlich bewirkte Zuwendung" sources,
    fact sources "Diese Zuwendung stammt aus dem Vermögen des Zuwendenden" transfer.outOfDonorsAssets,
    fact sources "Eben diese Zuwendung bereichert die Empfängerin oder den Empfänger" transfer.enrichedDonee])

structure GratuityAgreement where
  ref : GiftRef
  reached : Observation
  mutualAgreementToGiveThisBenefitWithoutConsideration : Evidence := .unknown
  deriving Repr

def GratuityAgreement.qualifies (agreement : GratuityAgreement) (transfer : Transfer) (review : Review) : Guard :=
  onSameGift review agreement.ref [agreementSource] (.all [
    agreement.reached.seen review.asOf "Die Parteien einigten sich über die Unentgeltlichkeit" [agreementSource],
    match agreement.reached, transfer.effected with
    | .occurred agreed, .occurred given =>
      let qualified := agreement.mutualAgreementToGiveThisBenefitWithoutConsideration
      if qualified == .yes && transfer.withoutPriorDoneeWill == .yes && agreed.noLaterThan given then
        fact [agreementSource] "Zur bereits bei der Zuwendung bestehenden Einigung liegen widersprechende Angaben vor" .disputed
      else fact [agreementSource] "Eine wirksame Einigung über die Unentgeltlichkeit gerade dieser Zuwendung ist festgestellt" qualified
    | _, _ => gap [agreementSource] "Zeitlich zugeordnete Einigung zur genau bezeichneten Zuwendung"])

def Transfer.giftByAgreement (transfer : Transfer) (review : Review) (agreement : GratuityAgreement) : Guard :=
  .all [transfer.established review [agreementSource], agreement.qualifies transfer review]

structure AcceptanceInvitation where
  ref : GiftRef
  request : String
  sender : String
  receiver : String
  received : Observation
  requestedAcceptanceOfThisTransfer : Evidence := .unknown
  deadlineStated : Evidence := .unknown
  reasonableDeadline : Evidence := .unknown
  firstAfter : Option Moment := none
  deriving Repr

def Transfer.mayRequestAcceptance (transfer : Transfer) (review : Review) : Guard := .all [
  transfer.established review [invitationSource],
  fact [invitationSource] "Diese Zuwendung wurde ohne den Willen des Empfängers bewirkt" transfer.withoutPriorDoneeWill,
  fact [invitationSource] "Der Zuwendende wollte genau diesen Vorteil unentgeltlich geben" transfer.freeDispositionIntended]

def AcceptanceInvitation.qualifies (invitation : AcceptanceInvitation) (transfer : Transfer) (review : Review) : Guard :=
  onSameGift review invitation.ref [invitationSource] (.all [transfer.mayRequestAcceptance review,
    .check "Der Zuwendende fordert den Empfänger zur Erklärung über die bezeichnete Zuwendung auf"
      (!invitation.request.isEmpty && invitation.sender == review.ref.donor && invitation.receiver == review.ref.donee),
    invitation.received.seen review.asOf "Zugang der Aufforderung" [invitationSource],
    compareEvents transfer.effected invitation.received Moment.noLaterThan
      "Die Aufforderung bezieht sich auf die bereits bewirkte Zuwendung" [invitationSource],
    fact [invitationSource] "Die Aufforderung verlangt eine Erklärung über die Annahme der konkret zugeordneten Zuwendung"
      invitation.requestedAcceptanceOfThisTransfer,
    fact [invitationSource] "Der Zuwendende hat mit der Aufforderung eine Frist bestimmt" invitation.deadlineStated,
    fact [invitationSource] "Die bestimmte Frist ist für diesen Einzelfall rechtlich als angemessen festgestellt" invitation.reasonableDeadline])

def AcceptanceInvitation.withDeadline (invitation : AcceptanceInvitation) (sources : List String)
    (check : Moment → Guard) : Guard :=
  if invitation.reasonableDeadline == .yes && invitation.deadlineStated == .yes then
    match invitation.firstAfter, invitation.received with
    | some first, .occurred receipt => .all [
        .check "Die erste Zeitmarke nach Fristablauf liegt nach der Aufforderung" (before receipt first), check first]
    | _, .disputed => fact sources "Fristbeginn für die genaue Annahmefrist ist streitig" .disputed
    | _, _ => gap sources "Rechtlich bestimmter Ablauf der Frist für diese Aufforderung"
  else fact sources "Rechtlich bestimmter Fristablauf für diese Aufforderung"
    (if invitation.reasonableDeadline == .disputed || invitation.deadlineStated == .disputed then .disputed else .unknown)

structure Refusal where
  ref : GiftRef
  sender : String
  receiver : String
  received : Observation
  isLegallyEffectiveRefusalOfThisTransfer : Evidence := .unknown
  deriving Repr

def Refusal.qualifies (refusal : Refusal) (invitation : AcceptanceInvitation) (review : Review) : Guard := .all [
  .check "Gemeint ist die Ablehnung dieser Zuwendung durch die beschenkte Person gegenüber dem Zuwendenden"
    (refusal.ref == review.ref && refusal.sender == review.ref.donee && refusal.receiver == review.ref.donor),
  refusal.received.seen review.asOf "Zugang der Ablehnung" [fictionSource, restitutionSource],
  fact [fictionSource, restitutionSource] "Die bezeichnete Erklärung lehnt rechtlich gerade diese Zuwendung wirksam ab"
    refusal.isLegallyEffectiveRefusalOfThisTransfer,
  invitation.withDeadline [fictionSource] fun cutoff =>
    compareEvents refusal.received (.occurred cutoff) before "Die Ablehnung ist vor Ablauf der Annahmefrist wirksam geworden" [fictionSource]]

structure RefusalFile where
  ref : GiftRef
  responses : List Refusal := []
  examinedThrough : Observation := .unknown
  coversAllRefusalsInThisMatter : Evidence := .unknown
  deriving Repr

def RefusalFile.closedByDeadline (file : RefusalFile) (invitation : AcceptanceInvitation) (review : Review) : Guard := .all [
  file.examinedThrough.seen review.asOf "Zeitpunkt des belegten vollständigen Antwortbestands" [fictionSource],
  fact [fictionSource] "Der belegte Bestand umfasst sämtliche rechtlich erheblichen Ablehnungen dieser Zuwendung"
    file.coversAllRefusalsInThisMatter,
  invitation.withDeadline [fictionSource] fun cutoff => compareEvents (.occurred cutoff) file.examinedThrough Moment.noLaterThan
    "Der vollständige Antwortbestand deckt die ganze Annahmefrist ab" [fictionSource]]

def RefusalFile.timelyRefusal (file : RefusalFile) (invitation : AcceptanceInvitation) (review : Review) : Guard :=
  onSameGift review file.ref [fictionSource, restitutionSource] (
    let known := file.responses.map (·.qualifies invitation review)
    .any (known ++ [if (file.closedByDeadline invitation review).established then .bottom
      else gap [fictionSource] "Ob vor Fristablauf eine weitere wirksame Ablehnung erklärt wurde"]))

def AcceptanceInvitation.deemedAccepted (invitation : AcceptanceInvitation) (transfer : Transfer)
    (file : RefusalFile) (review : Review) : Guard := .all [invitation.qualifies transfer review,
  invitation.withDeadline [fictionSource] fun cutoff => .check "Die Annahmefrist ist am Bewertungszeitpunkt abgelaufen"
    (cutoff.noLaterThan review.asOf),
  .deny (file.timelyRefusal invitation review)]

def AcceptanceInvitation.recoveryByEnrichment (invitation : AcceptanceInvitation) (transfer : Transfer)
    (file : RefusalFile) (review : Review) : Guard := .all [invitation.qualifies transfer review,
  file.timelyRefusal invitation review]

inductive AdvantageWithoutGift where
  | omittedAcquisition | renouncedUnfinalizedRight | disclaimedInheritance | disclaimedLegacy
  deriving BEq, Repr

def AdvantageWithoutGift.source : AdvantageWithoutGift → String
  | .omittedAcquisition => omissionSource
  | .renouncedUnfinalizedRight => renunciationSource
  | .disclaimedInheritance => inheritanceSource
  | .disclaimedLegacy => legacySource

def AdvantageWithoutGift.condition : AdvantageWithoutGift → String
  | .omittedAcquisition => "Der Handelnde hat zum Vorteil des anderen einen Vermögenserwerb unterlassen"
  | .renouncedUnfinalizedRight => "Die Person verzichtete auf ein bereits angefallenes, noch nicht endgültig erworbenes Recht"
  | .disclaimedInheritance => "Die Person schlug die konkret zugeordnete Erbschaft wirksam aus"
  | .disclaimedLegacy => "Die Person schlug das konkret zugeordnete Vermächtnis wirksam aus"

structure ExcludedAdvantage where
  ref : GiftRef
  kind : AdvantageWithoutGift
  act : Observation
  operativeAndOfThisKind : Evidence := .unknown
  deriving Repr

def ExcludedAdvantage.qualifies (excluded : ExcludedAdvantage) (review : Review) : Guard :=
  let sources := [excluded.kind.source]
  onSameGift review excluded.ref sources (.all [review.scope sources,
    excluded.act.seen review.asOf "Der konkret geprüfte Vorteil oder Verzicht ist rechtlich zurechenbar erfolgt" sources,
    fact sources excluded.kind.condition excluded.operativeAndOfThisKind])

inductive PromiseKind where
  | giftPromise | independentDebtPromise | debtAcknowledgment
  deriving BEq, Repr

def PromiseKind.source : PromiseKind → String
  | .giftPromise => giftFormSource
  | .independentDebtPromise => debtPromiseSource
  | .debtAcknowledgment => debtRecognitionSource

def PromiseKind.description : PromiseKind → String
  | .giftPromise => "Der Vertrag betrifft eine schenkweise versprochene Leistung"
  | .independentDebtPromise => "Die schenkweise Erklärung ist ein selbständiges Schuldversprechen der Art des § 780 BGB"
  | .debtAcknowledgment => "Die schenkweise Erklärung ist ein Schuldanerkenntnis der Art des § 781 BGB"

structure GiftPromise where
  ref : GiftRef
  declaration : String
  promisedPerformance : String
  kind : PromiseKind
  concluded : Observation
  classEstablished : Evidence := .unknown
  otherwiseFormed : Evidence := .unknown
  deriving Repr

def GiftPromise.scope (promise : GiftPromise) (review : Review) : Guard :=
  let sources := [promise.kind.source]
  onSameGift review promise.ref sources (.all [review.scope sources,
    .check "Versprechen oder Anerkennung und geschuldete Leistung sind konkret bezeichnet"
      (!promise.declaration.isEmpty && !promise.promisedPerformance.isEmpty),
    promise.concluded.seen review.asOf "Das schenkweise Versprechen beziehungsweise die Anerkennung ist zum Vertragsschluss zugeordnet" sources,
    fact sources promise.kind.description promise.classEstablished,
    fact sources "Die übrigen Voraussetzungen des Vertragsabschlusses sind für den bezeichneten Umfang festgestellt"
      promise.otherwiseFormed])

structure PromiseForm where
  ref : GiftRef
  declaration : String
  examinedAtConclusion : Observation
  exactDeclarationAndLegallyRelevantMethods : Evidence := .unknown
  facts : Form.Facts := {}
  deriving Repr

def PromiseForm.satisfies (form : PromiseForm) (promise : GiftPromise) (review : Review) : Guard :=
  let sources := [promise.kind.source]
  if form.ref != promise.ref || form.declaration != promise.declaration then
    gap sources "Formbeleg für genau die Erklärung des Schenkers zum Vertragsschluss"
  else
    let binding := Guard.all [form.examinedAtConclusion.seen review.asOf "Formbeurteilung zum Vertragsschluss" sources,
      compareEvents form.examinedAtConclusion promise.concluded sameTime
        "Der Formbeleg betrifft den maßgeblichen Vertragsschluss" sources,
      .check "Die Formprüfung erfasst die eine nach § 518 beurkundungsbedürftige Erklärung"
        (!form.facts.declarations.isContract),
      fact sources "Formbefund erfasst rechtlich vollständig diese Erklärung und die dafür maßgeblichen Ersatzwege"
        form.exactDeclarationAndLegallyRelevantMethods]
    if binding.established then Form.notarialForm form.facts
    else fact sources "Formlage dieser Erklärung ist zum maßgeblichen Zeitpunkt noch nicht vollständig beurteilt"
      (if binding.gaps.any (·.evidence == .disputed) then .disputed else .unknown)

def GiftPromise.initialFormDefect (promise : GiftPromise) (form : PromiseForm) (review : Review) : Guard :=
  .all [promise.scope review, .deny (form.satisfies promise review)]

structure ActualGiftPerformance where
  ref : GiftRef
  declaration : String
  performance : String
  effected : Observation
  completeLegalPerformanceWithinThisPromiseScope : Evidence := .unknown
  deriving Repr

def ActualGiftPerformance.completes (performance : ActualGiftPerformance) (promise : GiftPromise) (review : Review) : Guard :=
  if performance.ref != promise.ref || performance.declaration != promise.declaration ||
      performance.performance != promise.promisedPerformance then
    gap [cureSource] "Leistungsbeleg für genau den geprüften Umfang des Schenkungsversprechens"
  else .all [performance.effected.seen review.asOf "Tatsächlich bewirkte Leistung" [cureSource],
    compareEvents promise.concluded performance.effected Moment.noLaterThan
      "Die tatsächliche Leistung ist seit Abschluss gerade dieses Vertrags bewirkt" [cureSource],
    fact [cureSource] "Die bezeichnete Leistung ist dem Versprechen rechtlich zugeordnet und in dessen geprüftem Umfang vollständig bewirkt"
      performance.completeLegalPerformanceWithinThisPromiseScope]

def GiftPromise.healed (promise : GiftPromise) (form : PromiseForm) (performance : ActualGiftPerformance)
    (review : Review) : Guard := .all [promise.initialFormDefect form review, performance.completes promise review]

private def branch (id : String) (sources : List String) (review : Review) (text : String)
    (guard : Guard) (instant : Option Tick := none) : Branch String :=
  ⟨"gift-" ++ id, sources, review.ref.transaction ++ " · " ++ review.ref.subject,
    text, guard, if guard.established then instant else none⟩

def agreementFinding (transfer : Transfer) (review : Review) (agreement : GratuityAgreement) : Branch String :=
  let latest := do
    let completed ← transfer.effected.when?
    let agreed ← agreement.reached.when?
    (if completed.noLaterThan agreed then agreed else completed).tick?
  branch "concluded-gratuitous-transfer" [agreementSource] review
    "Die tatsächliche Zuwendung aus dem Vermögen des Zuwendenden ist bei belegter Einigung unentgeltliche Schenkung."
    (transfer.giftByAgreement review agreement) latest

def invitationFindings (transfer : Transfer) (review : Review) (invitation : AcceptanceInvitation)
    (file : RefusalFile) : List (Branch String) := [
  branch "may-request-acceptance" [invitationSource] review
    "Der Zuwendende darf eine Erklärung zur Annahme unter Bestimmung einer angemessenen Frist verlangen."
    (transfer.mayRequestAcceptance review) (instant transfer.effected),
  branch "qualified-invitation" [invitationSource] review
    "Die Aufforderung mit angemessener Frist ist für diese Zuwendung rechtlich zugeordnet und bereits zugegangen."
    (invitation.qualifies transfer review) (instant invitation.received),
  branch "deemed-acceptance-of-gift" [agreementSource, fictionSource] review
    "Die Schenkung gilt mit Ablauf der Frist als angenommen, weil eine vorherige Ablehnung ausgeschlossen ist."
    (invitation.deemedAccepted transfer file review) (invitation.firstAfter.bind Moment.tick?),
  branch "enrichment-after-refusal" [restitutionSource] review
    "Die rechtzeitige Ablehnung eröffnet für die Herausgabe des Zugewendeten die Prüfung nach Bereicherungsrecht."
    (invitation.recoveryByEnrichment transfer file review)]

def exclusionFinding (excluded : ExcludedAdvantage) (review : Review) : Branch String :=
  branch excluded.kind.source [excluded.kind.source] review
    "Der konkret festgestellte Vorgang ist nach § 517 keine Schenkung."
    (excluded.qualifies review) (instant excluded.act)

def promiseFindings (promise : GiftPromise) (form : PromiseForm) (performance : ActualGiftPerformance)
    (review : Review) : List (Branch String) :=
  let source := promise.kind.source
  [branch "notarial-form-required" [source] review "Die bezeichnete Erklärung ist notariell zu beurkunden."
    (promise.scope review) (instant promise.concluded),
   branch "promise-form-satisfied" [source] review "Die besondere Form dieser Erklärung ist zum Vertragsschluss gewahrt."
    (.all [promise.scope review, form.satisfies promise review]) (instant promise.concluded),
   branch "initial-defect-of-promise" [source] review "Bei Vertragsschluss fehlt die vorgeschriebene Form der bezeichneten Erklärung."
    (promise.initialFormDefect form review) (instant promise.concluded),
   branch "promise-form-defect-cured" [source, cureSource] review
    "Die tatsächlich bewirkte versprochene Leistung heilt in dem geprüften Umfang den konkreten Formmangel."
    (promise.healed form performance review) (instant performance.effected)]

/-- Dieselbe Fristakte kann rechtzeitige Ablehnung und ihre Verneinung nicht zugleich tragen. -/
theorem provenRefusalForeclosesDeemedAcceptance (invitation : AcceptanceInvitation) (transfer : Transfer)
    (file : RefusalFile) (review : Review)
    (recovery : (invitation.recoveryByEnrichment transfer file review).Holds true) :
    (invitation.deemedAccepted transfer file review).Holds false :=
  Or.inr (Or.inr recovery.2)

namespace Examples

private def day (d : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,second⟩

private def ref : GiftRef := ⟨"Zuwendung S24","Nora","Jan","Buchsammlung N"⟩
private def review : Review := ⟨ref,day 8,.yes⟩
private def delivered : Transfer := ⟨ref,.occurred (day 2),.yes,.yes,.yes,.yes⟩
private def preagreed : Transfer := {delivered with withoutPriorDoneeWill := .no}
private def beforeGiving : GratuityAgreement := ⟨ref,.occurred (day 1),.yes⟩
private def afterGiving : GratuityAgreement := ⟨ref,.occurred (day 4),.yes⟩
private def invitation : AcceptanceInvitation :=
  ⟨ref,"Annahmeaufforderung A24",ref.donor,ref.donee,.occurred (day 3),.yes,.yes,.yes,some (day 6)⟩
private def closed : RefusalFile := ⟨ref,[],.occurred (day 6),.yes⟩
private def incomplete : RefusalFile := ⟨ref,[],.occurred (day 5),.yes⟩
private def rejected : Refusal := ⟨ref,ref.donee,ref.donor,.occurred (day 5 86399),.yes⟩
private def refusalFile : RefusalFile := {closed with responses := [rejected]}
private def belated : RefusalFile := {closed with responses := [{rejected with received := .occurred (day 6)}]}
private def unqualified : RefusalFile :=
  {closed with responses := [{rejected with isLegallyEffectiveRefusalOfThisTransfer := .unknown}]}
private def foreignResponse : RefusalFile :=
  {closed with responses := [{rejected with ref := {ref with subject := "Andere Sammlung"}}]}

private def caseOf (kind : AdvantageWithoutGift) : ExcludedAdvantage := ⟨ref,kind,.occurred (day 4),.yes⟩
private def promise : GiftPromise :=
  ⟨ref,"Erklärung P14","Übereignung der gesamten bezeichneten Sammlung",.giftPromise,.occurred (day 2),.yes,.yes⟩
private def noForm : PromiseForm := ⟨ref,promise.declaration,.occurred (day 2),.yes,
  {jointNotarialRecording := .no, judicialSettlement := .no}⟩
private def notarized : PromiseForm := {noForm with facts := {jointNotarialRecording := .yes}}
private def settlementProof : Form.Facts := {
  jointNotarialRecording := .no
  judicialSettlement := .yes
  declarationsInProtocol := .yes
  protocolMeetsZPO := .yes }
private def equivalent : PromiseForm := {noForm with facts := settlementProof}
private def effective : ActualGiftPerformance :=
  ⟨ref,promise.declaration,promise.promisedPerformance,.occurred (day 5),.yes⟩
private def part : ActualGiftPerformance := {effective with completeLegalPerformanceWithinThisPromiseScope := .no}
private def openBy (guard : Guard) : Bool := !(guard.established || guard.established false)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem agreedGiftNeedsAnActualTransferAndCanBeAcceptedLater :
    (preagreed.giftByAgreement review beforeGiving).established ∧
    (delivered.giftByAgreement review afterGiving).established ∧
    (agreementFinding delivered review afterGiving).eventAt = (day 4).tick? ∧
    (delivered.giftByAgreement {review with asOf := day 3} afterGiving).established false ∧
    ({preagreed with outOfDonorsAssets := .no}.giftByAgreement review beforeGiving).established false ∧
    openBy (delivered.giftByAgreement review beforeGiving) := by decide

theorem requiringAcceptanceNeedsAnActualGratuitousTransferWithoutPriorWill :
    (delivered.mayRequestAcceptance review).established ∧
    (preagreed.mayRequestAcceptance review).established false ∧
    (invitation.qualifies delivered review).established ∧
    ({invitation with receiver := "Unbeteiligte Person"}.qualifies delivered review).established false ∧
    ({invitation with reasonableDeadline := .no}.qualifies delivered review).established false ∧
    openBy ({invitation with reasonableDeadline := .unknown, firstAfter := some (day 1)}.qualifies delivered review) := by decide

theorem deemedAcceptanceRequiresElapsedDeadlineAndSufficientEvidence :
    (invitation.deemedAccepted delivered closed {review with asOf := day 6}).established ∧
    (invitation.deemedAccepted delivered closed {review with asOf := day 5 86399}).established false ∧
    openBy (invitation.deemedAccepted delivered incomplete review) ∧
    openBy (invitation.deemedAccepted delivered unqualified review) ∧
    (invitation.deemedAccepted delivered belated review).established ∧
    (invitation.deemedAccepted delivered foreignResponse review).established := by decide

theorem refusalCanSupportTheRestitutionRouteBeforeTheDeadlineExpires :
    (invitation.recoveryByEnrichment delivered refusalFile {review with asOf := day 5 86399}).established ∧
    (invitation.deemedAccepted delivered refusalFile review).established false ∧
    (invitation.recoveryByEnrichment delivered belated review).established false ∧
    openBy (invitation.recoveryByEnrichment delivered incomplete review) := by decide

theorem accruedButUnfinalizedRightAndTwoKindsOfDisclaimerAreSeparatelyRecognized :
    ((caseOf .omittedAcquisition).qualifies review).established ∧
    ((caseOf .renouncedUnfinalizedRight).qualifies review).established ∧
    ((caseOf .disclaimedInheritance).qualifies review).established ∧
    ((caseOf .disclaimedLegacy).qualifies review).established ∧
    ({caseOf .renouncedUnfinalizedRight with operativeAndOfThisKind := .no}.qualifies review).established false ∧
    openBy ({caseOf .disclaimedLegacy with act := .disputed}.qualifies review) := by decide

theorem donorDeclarationAndItsFormSubstitutionBindToEachPromiseClass :
    (notarized.satisfies promise review).established ∧
    (equivalent.satisfies promise review).established ∧
    (promise.initialFormDefect noForm review).established ∧
    ({promise with kind := .independentDebtPromise}.initialFormDefect noForm review).established ∧
    (notarized.satisfies {promise with kind := .debtAcknowledgment} review).established ∧
    openBy (promise.initialFormDefect {noForm with declaration := "Anderes Versprechen"} review) := by decide

theorem onlyCompletedPerformanceOfTheSamePromiseCuresItsSpecificDefect :
    (promise.healed noForm effective review).established ∧
    (promise.healed noForm part review).established false ∧
    (promise.healed noForm effective {review with asOf := day 4}).established false ∧
    (promise.healed notarized effective review).established false ∧
    openBy (promise.healed noForm {effective with performance := "Andere Leistung"} review) ∧
    openBy (promise.healed noForm {effective with effected := .unknown} review) := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Moment := review.asOf) : PackageCase :=
  ⟨"gift-" ++ id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "agreed-in-advance" "Nora und Jan haben vereinbart, dass sie ihm die Sammlung unentgeltlich überträgt. Die Zuwendung wurde anschließend bewirkt."
    [agreementFinding preagreed review beforeGiving],
  demo "agreed-after-delivery" "Die Sammlung wurde ohne Jans vorherigen Willen übertragen. Zwei Tage später ist die rechtlich wirksame Einigung zur Unentgeltlichkeit belegt."
    [agreementFinding delivered review afterGiving],
  demo "no-donors-assets" "Den Beteiligten ist ein Vorteil zugeordnet. Dieser wurde nachweislich aus fremdem Vermögen gewährt."
    [agreementFinding {preagreed with outOfDonorsAssets := .no} review beforeGiving],
  demo "conflicting-prior-consent" "Zwei Befunde bestätigen für dieselbe Zuwendung eine vorherige Einigung und die Leistung ohne Jans vorherigen Willen."
    [agreementFinding delivered review beforeGiving],
  demo "silence-through-deadline" "Nora hat am 3. Dezember eine angemessene Annahmefrist bestimmt. Der vollständige Antwortbestand bestätigt den Fristablauf am 6. Dezember ohne Ablehnung."
    (invitationFindings delivered review invitation closed),
  demo "too-early-for-fiction" "Die Aufforderung ist zugegangen, die Annahmefrist läuft am Bewertungszeitpunkt noch."
    (invitationFindings delivered {review with asOf := day 5} invitation closed) (day 5),
  demo "responses-open" "Die Aufforderung ist zugegangen. Die bestätigte Durchsicht endet vor dem Fristablauf."
    (invitationFindings delivered review invitation incomplete),
  demo "refusal-before-deadline" "Eine wirksame Ablehnung genau dieser Zuwendung ist vor Fristablauf zugegangen. Der mögliche Umfang der Rückforderung ist separat zu prüfen."
    (invitationFindings delivered review invitation refusalFile),
  demo "refusal-at-boundary" "Die erstmals zugegangene Ablehnung liegt genau am rechtlich bestimmten ersten Zeitpunkt nach dem Fristablauf."
    (invitationFindings delivered review invitation belated),
  demo "unreasonable-deadline" "Die Aufforderung zu dieser Zuwendung enthält eine dokumentierte, rechtlich zu kurze Frist."
    (invitationFindings delivered review {invitation with reasonableDeadline := .no} closed),
  demo "omitted-acquisition" "Nora verzichtet zugunsten von Jan darauf, eine Vermögensposition überhaupt zu erwerben."
    [exclusionFinding (caseOf .omittedAcquisition) review],
  demo "renounced-unfinalized-right" "Nora verzichtet auf ein ihr angefallenes, noch nicht endgültig erworbenes Recht."
    [exclusionFinding (caseOf .renouncedUnfinalizedRight) review],
  demo "disclaimed-inheritance" "Die wirksame Ausschlagung der konkret bezeichneten Erbschaft ist belegt."
    [exclusionFinding (caseOf .disclaimedInheritance) review],
  demo "disclaimed-legacy" "Die wirksame Ausschlagung des konkret bezeichneten Vermächtnisses ist belegt."
    [exclusionFinding (caseOf .disclaimedLegacy) review],
  demo "notarial-donor-declaration" "Die beurkundete Erklärung betrifft genau Noras Schenkungsversprechen."
    (promiseFindings promise notarized effective review),
  demo "court-settlement" "Gerichtlicher Vergleich und ordnungsgemäße Protokollierung gerade der maßgeblichen Erklärung sind belegt."
    (promiseFindings promise equivalent effective review),
  demo "cured-on-performance" "Das Versprechen ist bei Vertragsschluss formmangelhaft. Am 5. Dezember wird die versprochene Leistung im geprüften Umfang vollständig bewirkt."
    (promiseFindings promise noForm effective review),
  demo "whole-promise-partly-performed" "Von der als Ganzes geprüften Leistung wurde bislang nur ein Teil bewirkt."
    (promiseFindings promise noForm part review),
  demo "another-act-does-not-cure" "Ein gewahrter Leistungsbeleg lässt sich einem anderen Gegenstand der Schenkung zuordnen."
    (promiseFindings promise noForm {effective with performance := "Andere Sammlung"} review),
  demo "requirements-for-independent-debt-promise" "Die notarielle Form des als Schenkung erteilten selbständigen Schuldversprechens ist zu prüfen. Die Formakte stützt ihren konkreten Mangel."
    (promiseFindings {promise with kind := .independentDebtPromise} noForm effective review),
  demo "notarial-debt-acknowledgment" "Das schenkweise erteilte, rechtlich zugeordnete Schuldanerkenntnis wurde in notarieller Form abgegeben."
    (promiseFindings {promise with kind := .debtAcknowledgment} notarized effective review)]

end Examples

def package : Package := ⟨"gift-agreement-and-form", "Schenkung, Annahme und Form nach §§ 516–518 BGB", Examples.cases⟩

end GermanLegalLean.BGB.GiftAgreementAndForm
