import GermanLegalLean.Statutes.BGB.ConsumerLoanFormAndContent

namespace GermanLegalLean.BGB.ConsumerLoanLenderRights

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanFormAndContent (LaterNotice LaterNoticeKind NoticeVersion postContractMediumSatisfiedRule)
open ConsumerLoanScope (Facts Assessment)
open LoanObligations (LoanRef)

abbrev clauseSource := "bgb.499.1.invalid-lender-termination-clause"
abbrev fixedTermSource := "bgb.499.1.fixed-contractual-term"
abbrev minimumNoticeSource := "bgb.499.1.notice-period-shorter-than-two-months"
abbrev refusalSource := "bgb.499.2.1.justified-refusal-of-disbursement"
abbrev intentionSource := "bgb.499.2.2.prompt-notice-of-intention-to-refuse"
abbrev reasonsSource := "bgb.499.2.2.disclose-reasons-before-or-promptly-after-refusal"
abbrev safetySource := "bgb.499.2.3.withhold-reasons-endangering-public-safety-or-order"
abbrev soleCauseSource := "bgb.499.3.1.cannot-end-or-change-solely-for-specified-reasons"
abbrev fraudExceptionSource := "bgb.499.3.2.assessment-defect-caused-by-withholding-or-falsification"

private def fact (src label : String) (e : Evidence) : Guard := .fact label e [src]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def atOrAfter (later earlier : Observation) (src label : String) : Guard :=
  match later.when?, earlier.when? with
  | some after, some before => .check label (before.noLaterThan after)
  | _, _ => fact src label .unknown

private def earlyEnough (given limit : Observation) (strictAtOneMark : Evidence) (src label : String) : Guard :=
  match given.when?, limit.when? with
  | some a, some b =>
    if a.noLaterThan b then
      if b.noLaterThan a then fact src (label ++ " bei gleicher Zeitmarke") strictAtOneMark else .check label true
    else .check label false
  | _, _ => fact src label .unknown

inductive Part where
  | terminationClause | disbursement | protection
  deriving BEq, Repr

def Part.source : Part → String
  | .terminationClause => clauseSource | .disbursement => refusalSource | .protection => soleCauseSource

structure LoanCase where
  credit : Facts
  version : NoticeVersion := .current
  applicableAsFarAsSection505FourIsConcerned : Evidence := .unknown
  deriving Repr

def LoanCase.currentAssessment (c : LoanCase) : Observation := .occurred c.credit.context.asOf

def LoanCase.scope (c : LoanCase) (part : Part) (atTime : Observation) : Guard :=
  let src := part.source
  let f := c.credit
  .all [f.context.formed,
    atTime.seen f.context.asOf "Zeitpunkt des konkret beurteilten Vorgangs im Darlehensverhältnis" [src],
    atOrAfter atTime (observedConclusion f.context) src "Geprüfter Vorgang liegt beim oder nach dem rechtlichen Vertragsschluss",
    fact src "Das Darlehen unterfällt für diesen Umfang keinem Anwendungsausschluss des § 505 Abs. 4"
      c.applicableAsFarAsSection505FourIsConcerned,
    match c.version with
    | .current =>
      if part == .protection then .all [f.anyConsumerLoan, .deny f.preferentialImmovable] else f.general
    | .oldIndefinite old => .all [
        (ConsumerLoanScope.previousScopeRule f old.prior).guard,
        .check "Art. 229 § 71 Abs. 2 EGBGB erfasst § 499 Abs. 1 und 2" (part != .protection),
        fact src "Ein vor dem Stichtag geschlossener unbefristeter Allgemein-Verbraucherdarlehensvertrag ist rechtlich belegt"
          old.wasIndefiniteGeneralCreditUnderApplicableRules,
        fact src "Die Prüfung betrifft genau den fortgeltenden Altvertrag und den bezeichneten Bereich des Art. 229 § 71 Abs. 2"
          old.namedIssueFallsUnderTransitionalException,
        match atTime.when? with
        | some t => .check "Der übergeleitete Vorgang wird ab dem 20. November 2026 beurteilt"
            (ConsumerLoanScope.reformCutoff.noLaterThan t)
        | none => fact src "Belegter Vorgangstag für die Übergangsprüfung" .unknown]
    | .unknown => fact src "Anwendbare Fassung für genau diese Vorschrift" .unknown
    | .disputed => fact src "Anwendbare Fassung für genau diese Vorschrift ist streitig" .disputed]

inductive LenderNoticePeriod where
  | shorterThanTwoMonths | atLeastTwoMonths | unknown | disputed
  deriving Repr

structure TerminationClause where
  loan : LoanRef
  clause : String
  concernsLendersContractualRight : Evidence := .unknown
  definedContractualTerm : Evidence := .unknown
  period : LenderNoticePeriod := .unknown
  deriving Repr

def TerminationClause.scope (t : TerminationClause) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan t.loan clauseSource "Kündigungsvereinbarung" (.all [
    c.scope .terminationClause c.currentAssessment,
    .check "Vereinbarung eines Kündigungsrechts des Darlehensgebers ist konkret bezeichnet" !t.clause.isEmpty,
    fact clauseSource "Es handelt sich rechtlich um die Vereinbarung dieses Kündigungsrechts" t.concernsLendersContractualRight])

def TerminationClause.fixedDuration (t : TerminationClause) : Guard :=
  fact fixedTermSource "Für das bezeichnete Darlehensverhältnis ist eine bestimmte Vertragslaufzeit vereinbart"
    t.definedContractualTerm

def TerminationClause.shortPeriod (t : TerminationClause) : Guard :=
  fact minimumNoticeSource "Die für dieses Kündigungsrecht vereinbarte Frist unterschreitet rechtlich zwei Kalendermonate"
    (match t.period with
     | .shorterThanTwoMonths => .yes | .atLeastTwoMonths => .no | .unknown => .unknown | .disputed => .disputed)

def TerminationClause.invalidUnderThisParagraph (t : TerminationClause) (c : LoanCase) : Guard :=
  .all [t.scope c, .any [t.fixedDuration, t.shortPeriod]]

structure RefusalBasis where
  loan : LoanRef
  draw : String
  clause : String
  noRepaymentTimeDetermined : Evidence := .unknown
  agreedRefusalRightForThisDraw : Evidence := .unknown
  factualLegalReasonForThisDrawAtRelevantTime : Evidence := .unknown
  deriving Repr

def RefusalBasis.permits (b : RefusalBasis) (c : LoanCase) (atTime : Observation) : Guard :=
  c.credit.context.sameLoan b.loan refusalSource "Konkrete Auszahlung" (.all [
    c.scope .disbursement atTime,
    .check "Auszahlung und sie betreffende Klausel sind bezeichnet" (!b.draw.isEmpty && !b.clause.isEmpty),
    fact refusalSource "Im Allgemeinen-Verbraucherdarlehen ist kein Zeitpunkt für die Rückzahlung bestimmt"
      b.noRepaymentTimeDetermined,
    fact refusalSource "Die Parteien haben das konkrete Auszahlungsverweigerungsrecht wirksam vereinbart"
      b.agreedRefusalRightForThisDraw,
    fact refusalSource "Für die konkret beabsichtigte oder vorgenommene Verweigerung ist zu diesem Zeitpunkt ein sachlicher Grund belegt"
      b.factualLegalReasonForThisDrawAtRelevantTime])

structure PlannedRefusal where
  basis : RefusalBasis
  intention : Observation
  intentionToInvokeThisRight : Evidence := .unknown
  exercised : Observation := .unknown
  exerciseConcernsThisIntentionAndDraw : Evidence := .unknown
  deriving Repr

def PlannedRefusal.intends (p : PlannedRefusal) (c : LoanCase) : Guard := .all [
  p.basis.permits c p.intention,
  fact intentionSource "Der Darlehensgeber beabsichtigt die Ausübung dieses Auszahlungsverweigerungsrechts"
    p.intentionToInvokeThisRight]

def PlannedRefusal.exercises (p : PlannedRefusal) (c : LoanCase) : Guard := .all [
  p.basis.permits c p.exercised,
  fact refusalSource "Die Ausübung betrifft gerade den bezeichneten Auszahlungsvorgang und die zugeordnete Absicht"
    p.exerciseConcernsThisIntentionAndDraw,
  atOrAfter p.exercised p.intention refusalSource "Die konkrete Ausübung findet bei oder nach dem Entstehen der zugeordneten Absicht statt"]

structure Disclosure where
  notice : LaterNotice
  concerns : String
  correctContentsForThisObject : Evidence := .unknown
  furtherFormRequirementsMetForCourtExemption : Evidence := .unknown
  deriving Repr

def Disclosure.valid (m : Disclosure) (c : LoanCase) (part : Part) (subject src : String) : Guard :=
  let f := c.credit
  let received := m.notice.communication.received
  let assignedKind := match part, m.notice.kind with
    | .terminationClause, .noticeOfTermination499One | .disbursement, .refusalOfDraw499Two => true
    | _, _ => false
  .all [c.scope part received,
    if m.concerns == subject then .top else fact src "Inhalt der Mitteilung zum konkret bezeichneten Vorgang fehlt" .unknown,
    .check "Die Mitteilung gehört zum einschlägigen Erklärungstyp aus § 499" assignedKind,
    .any [(postContractMediumSatisfiedRule f m.notice).guard, .all [
      f.hasCourtRecord,
      m.notice.communication.guard f.context .lenderToBorrower src,
      fact src "Bei bezeugter Ausnahme von § 492 sind die sonst einschlägigen Formerfordernisse gewahrt"
        m.furtherFormRequirementsMetForCourtExemption]],
    fact src "Mitteilung an den Darlehensnehmer hat den einschlägigen konkreten Inhalt für genau diesen Vorgang"
      m.correctContentsForThisObject]

structure IntentionNotice where
  delivery : Disclosure
  promptAfterIntention : Evidence := .unknown
  deriving Repr

def IntentionNotice.timely (n : IntentionNotice) (p : PlannedRefusal) (c : LoanCase) : Guard :=
  let r := n.delivery.notice.communication.received
  .all [p.intends c, n.delivery.valid c .disbursement p.basis.draw intentionSource,
    atOrAfter r p.intention intentionSource "Mitteilung der Absicht wurde bei oder nach Bildung genau dieser Absicht erteilt",
    fact intentionSource "Absichtsmitteilung ist rechtlich unverzüglich erfolgt" n.promptAfterIntention]

structure RefusalReason where
  loan : LoanRef
  draw : String
  item : String
  partOfTheLegalReasonsForThisRefusal : Evidence := .unknown
  disclosureEndangersPublicSafetyOrOrder : Evidence := .unknown
  deriving Repr

def RefusalReason.scope (a : RefusalReason) (p : PlannedRefusal) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan a.loan reasonsSource "Verweigerungsgrund" (.all [
    p.intends c,
    if a.draw == p.basis.draw then .top else fact reasonsSource "Beleg zur konkreten beabsichtigten Auszahlungsverweigerung" .unknown,
    .check "Geprüfter Grund der beabsichtigten Auszahlungsverweigerung ist bezeichnet" !a.item.isEmpty,
    fact reasonsSource "Dieser Grund gehört rechtlich zu den für exakt diese Auszahlung mitzuteilenden Gründen"
      a.partOfTheLegalReasonsForThisRefusal])

def RefusalReason.protected (a : RefusalReason) : Guard :=
  fact safetySource "Mitteilung gerade dieses Grundes würde die öffentliche Sicherheit oder Ordnung gefährden"
    a.disclosureEndangersPublicSafetyOrOrder

structure ReasonNotice where
  delivery : Disclosure
  provedBeforeExercise : Evidence := .unknown
  priorNoticeWasPossible : Evidence := .unknown
  promptIfAfterExercise : Evidence := .unknown
  exercisedFirstAtSharedTick : Evidence := .unknown
  deriving Repr

def ReasonNotice.timely (n : ReasonNotice) (a : RefusalReason) (p : PlannedRefusal) (c : LoanCase) : Guard :=
  let src := reasonsSource
  let r := n.delivery.notice.communication.received
  let scheduled := match p.exercised with
    | .absent => .all [p.intends c, fact src "Zum Zeitpunkt der rechtlich belegten Unterrichtung war dieses Recht noch nicht ausgeübt"
        n.provedBeforeExercise]
    | _ => .all [p.exercises c, earlyEnough r p.exercised n.provedBeforeExercise src
        "Unterrichtung über diesen Grund liegt vor der Ausübung"]
  let afterward := .all [p.exercises c,
    earlyEnough p.exercised r n.exercisedFirstAtSharedTick src "Unterrichtung liegt zeitlich nach der zugeordneten Ausübung",
    .deny (fact src "Eine Unterrichtung über diesen konkreten Grund war schon vor Ausübung möglich"
      n.priorNoticeWasPossible),
    fact src "Nach der Ausübung erfolgte diese Unterrichtung unverzüglich" n.promptIfAfterExercise]
  .all [a.scope p c, .deny a.protected, n.delivery.valid c .disbursement a.item src,
    atOrAfter r p.intention src "Gründe beziehen sich auf die bereits beabsichtigte konkrete Auszahlungsverweigerung",
    .any [scheduled, afterward]]

inductive LenderAction where
  | terminate | otherwiseEnd | demandAmendment
  deriving Repr

def LenderAction.label : LenderAction → String
  | .terminate => "Kündigung" | .otherwiseEnd => "anderweitige Vertragsbeendigung" | .demandAmendment => "Vertragsänderungsverlangen"

inductive SoleGround where
  | incompleteBorrowerInformation | defectiveCreditReview | both | otherIndependentGround | unknown | disputed
  deriving Repr

structure CreditAction where
  loan : LoanRef
  action : String
  assessedAt : Observation
  kind : LenderAction
  soleGround : SoleGround
  relatesToThisLoanAndExactScope : Evidence := .unknown
  deriving Repr

def CreditAction.restrictedGround (a : CreditAction) (c : LoanCase) : Guard :=
  let src := soleCauseSource
  c.credit.context.sameLoan a.loan src "Kreditwürdigkeitsbezogene Maßnahme" (.all [
    c.scope .protection a.assessedAt,
    .check "Die konkret bezeichnete Maßnahme des Darlehensgebers ist identifiziert" !a.action.isEmpty,
    fact src "Der Beleg erfasst genau den Anlass und Umfang der Maßnahme zum angegebenen Zeitpunkt"
      a.relatesToThisLoanAndExactScope,
    fact src "Einziger Anlass besteht in unvollständigen vorvertraglichen Angaben oder fehlerhafter Kreditwürdigkeitsprüfung"
      (match a.soleGround with
       | .incompleteBorrowerInformation | .defectiveCreditReview | .both => .yes
       | .otherIndependentGround => .no | .unknown => .unknown | .disputed => .disputed)])

inductive CreditReviewMisconduct where
  | knowingWithholding | falsification | other | unknown | disputed
  deriving Repr

structure AssessmentDefect where
  loan : LoanRef
  forAction : String
  conduct : CreditReviewMisconduct
  informationRelevantForReview : Evidence := .unknown
  causedActualReviewDefectInThisScope : Evidence := .unknown
  deriving Repr

def AssessmentDefect.exception (d : AssessmentDefect) (a : CreditAction) (c : LoanCase) : Guard :=
  let src := fraudExceptionSource
  c.credit.context.sameLoan d.loan src "Ausnahme wegen verzerrter Kreditwürdigkeitsprüfung" (
    if d.forAction != a.action then fact src "Beleg zu dem konkret unterlegten Prüfungsmangel fehlt" .unknown
    else .all [
      fact src "Der Darlehensnehmer enthielt Informationen wissentlich vor oder fälschte sie"
        (match d.conduct with
         | .knowingWithholding | .falsification => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
      fact src "Die betreffenden Informationen sind gerade für diese Kreditwürdigkeitsprüfung relevant"
        d.informationRelevantForReview,
      fact src "Der konkreten Kreditwürdigkeitsprüfung unterlief im dafür bezeichneten Umfang gerade dadurch ein Mangel"
        d.causedActualReviewDefectInThisScope])

def CreditAction.exception (a : CreditAction) (c : LoanCase) (d : Assessment AssessmentDefect) : Guard :=
  d.guard fraudExceptionSource "Maßnahme ist vom konkret beurteilten Ausnahmegrund erfasst"
    (·.exception a c)

private def branch (id text : String) (c : LoanCase) (refs : List String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-lender-" ++ id, refs, c.credit.context.subject, text, guard, if guard.established then t else none⟩

def invalidClauseRule (c : LoanCase) (t : TerminationClause) : Branch String :=
  branch "invalid-termination-clause" "Die konkrete Vereinbarung über das Kündigungsrecht des Darlehensgebers ist nach § 499 Abs. 1 unwirksam."
    c [clauseSource] (t.invalidUnderThisParagraph c)

def durationGroundRule (c : LoanCase) (t : TerminationClause) : Branch String :=
  branch "fixed-duration-term" "Die vereinbarte feste Vertragslaufzeit stützt die Unwirksamkeit dieser Kündigungsklausel."
    c [clauseSource, fixedTermSource] (.all [t.scope c, t.fixedDuration])

def noticeGroundRule (c : LoanCase) (t : TerminationClause) : Branch String :=
  branch "notice-period-below-two-months" "Die Kündigungsfrist unter zwei Monaten stützt die Unwirksamkeit dieser Kündigungsklausel."
    c [clauseSource, minimumNoticeSource] (.all [t.scope c, t.shortPeriod])

def terminationNoticeMediumRule (c : LoanCase) (t : TerminationClause) (n : Disclosure) : Branch String :=
  branch "termination-notice-medium" "Die konkret zugeordnete Erklärung ist nach dem einschlägigen Medienstandard unterbreitet worden."
    c [clauseSource, ConsumerLoanFormAndContent.selectedMediumSource]
    (.all [t.scope c, n.valid c .terminationClause t.clause minimumNoticeSource])
    (mark n.notice.communication.received)

def refusalRightRule (c : LoanCase) (p : PlannedRefusal) : Branch String :=
  branch "right-to-refuse-this-draw" "Die Auszahlung darf aufgrund der bezeugten Vereinbarung aus dem sachlichen Grund dieses Falls verweigert werden."
    c [refusalSource] (p.basis.permits c p.intention) (mark p.intention)

def refusalTakenRule (c : LoanCase) (p : PlannedRefusal) : Branch String :=
  branch "actual-refusal-of-this-draw" "Eine konkret rechtlich zugeordnete Ausübung des geprüften Auszahlungsverweigerungsrechts ist belegt."
    c [refusalSource] (p.exercises c) (mark p.exercised)

def intentionDutyRule (c : LoanCase) (p : PlannedRefusal) : Branch String :=
  branch "notify-planned-refusal-promptly" "Die Absicht, dieses konkrete Recht auszuüben, ist dem Darlehensnehmer unverzüglich mitzuteilen."
    c [intentionSource] (p.intends c) (mark p.intention)

def intentionNoticeRule (c : LoanCase) (p : PlannedRefusal) (n : IntentionNotice) : Branch String :=
  branch "intention-notified-promptly" "Die konkrete Absicht wurde dem Darlehensnehmer rechtzeitig mitgeteilt."
    c [intentionSource] (n.timely p c) (mark n.delivery.notice.communication.received)

def reasonDutyRule (c : LoanCase) (p : PlannedRefusal) (a : RefusalReason) : Branch String :=
  branch "reasons-to-be-disclosed" "Über den konkret bezeichneten Grund ist möglichst vor der Ausübung und spätestens unverzüglich danach zu unterrichten."
    c [reasonsSource] (.all [a.scope p c, .deny a.protected]) (mark p.intention)

def reasonWithheldRule (c : LoanCase) (p : PlannedRefusal) (a : RefusalReason) : Branch String :=
  branch "protected-reason-to-be-withheld" "Die Unterrichtung über den konkret bezeichneten Grund unterbleibt in dem Umfang, in dem sie die öffentliche Sicherheit oder Ordnung gefährden würde."
    c [safetySource] (.all [a.scope p c, a.protected]) (mark p.intention)

def reasonNoticeRule (c : LoanCase) (p : PlannedRefusal) (a : RefusalReason) (n : ReasonNotice) : Branch String :=
  branch "reason-disclosed-in-time" "Der konkret offenzulegende Grund wurde zeitlich und inhaltlich wie verlangt mitgeteilt."
    c [reasonsSource] (n.timely a p c) (mark n.delivery.notice.communication.received)

def actionBlockedRule (c : LoanCase) (a : CreditAction) (d : Assessment AssessmentDefect) : Branch String :=
  branch "sole-ground-action-blocked" (a.kind.label ++ " ist aus dem allein bezeichneten Grund durch § 499 Abs. 3 Satz 1 ausgeschlossen.")
    c [soleCauseSource] (.all [a.restrictedGround c, .deny (a.exception c d)]) (mark a.assessedAt)

def misconductExceptionRule (c : LoanCase) (a : CreditAction) (d : Assessment AssessmentDefect) : Branch String :=
  branch "causally-relevant-misconduct-exception"
    "Die Beschränkung aus § 499 Abs. 3 Satz 1 greift im Ausmaß des konkret dadurch verursachten Prüfungsmangels nicht ein. Etwaige Ermächtigungsgründe für die konkrete Maßnahme sind eigenständig."
    c [fraudExceptionSource] (.all [a.restrictedGround c, a.exception c d]) (mark a.assessedAt)

namespace Examples

private def moment (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month day, 0⟩
private def december (day : Std.Time.Day.Ordinal) : Observation := .occurred (moment 12 day)
private def reference : LoanRef := ⟨"Kredit D-17", "Kreditbank M", "Lea K"⟩
private def ctx : ConsumerLoanScope.Context :=
  ⟨reference, moment 12 1, moment 12 19, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def common : LoanCase := ⟨ordinary, .current, .yes⟩
private def mortgage : LoanCase :=
  { common with credit := { ordinary with security := .recorded ⟨reference, "Hypothek B-8", .groundLien, .yes⟩ } }
private def oldVersion : NoticeVersion := .oldIndefinite ⟨⟨reference, .yes⟩, .yes, .yes⟩
private def indefiniteOld : LoanCase :=
  ⟨{ ordinary with context := { ctx with atTime := moment 11 19 } }, oldVersion, .yes⟩
private def clause : TerminationClause := ⟨reference, "Kündigungsklausel M-4", .yes, .no, .atLeastTwoMonths⟩
private def shorter : TerminationClause := { clause with period := .shorterThanTwoMonths }
private def fixed : TerminationClause := { clause with definedContractualTerm := .yes }
private def draw : RefusalBasis := ⟨reference, "Auszahlungsantrag D-17/A2", "Vereinbarung M-5", .yes, .yes, .yes⟩
private def planned : PlannedRefusal := ⟨draw, december 7, .yes, december 10, .yes⟩
private def disclosedReason : RefusalReason := ⟨reference, draw.draw, "Grund zur konkreten Auszahlung A2", .yes, .no⟩
private def withheldReason : RefusalReason :=
  { disclosedReason with item := "Geschützter Einzelgrund A2", disclosureEndangersPublicSafetyOrOrder := .yes }

private def send (id : String) (day : Observation) (subject : String) (version : NoticeVersion := .current)
    (kind : LaterNoticeKind := .refusalOfDraw499Two) : Disclosure :=
  let communication : ConsumerLoanPrecontractInformation.Communication :=
    ⟨reference, id, reference.lender, reference.borrower, day, .yes⟩
  ⟨⟨communication, kind, version, .paper, .unknown, .yes, .unknown⟩, subject, .yes, .unknown⟩

private def durable : Form.DeclarationFacts :=
  { readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def message := send "Absichtsmitteilung D-17/A2" (december 8) draw.draw
private def portal := { message with notice := { message.notice with
  medium := .other "Mitteilung im vertraglich ausgewiesenen Archiv" durable
  mediumNamedInThisLoanContract := .yes } }
private def unnamedPortal := { portal with notice := { portal.notice with mediumNamedInThisLoanContract := .no } }
private def intentionNotice : IntentionNotice := ⟨message, .yes⟩
private def priorReason : ReasonNotice :=
  ⟨send "Gründe vor der Ausübung" (december 9) disclosedReason.item, .yes, .yes, .unknown, .unknown⟩
private def afterwardReason : ReasonNotice :=
  ⟨send "Gründe nach der Ausübung" (december 11) disclosedReason.item, .no, .no, .yes, .unknown⟩
private def ambiguousReason : ReasonNotice :=
  { afterwardReason with delivery := send "Gründe mit gleicher Zeitmarke" (december 10) disclosedReason.item }
private def newDay := { planned with intention := .occurred (moment 11 20), exercised := .occurred (moment 11 23) }
private def oldDay := { newDay with intention := .occurred (moment 11 19) }
private def inheritanceNotice : IntentionNotice :=
  ⟨send "Mitteilung zum Altvertrag" (.occurred (moment 11 21)) draw.draw oldVersion, .yes⟩
private def action : CreditAction := ⟨reference, "Verlangen K-8", december 13, .demandAmendment, .incompleteBorrowerInformation, .yes⟩
private def wronglyEvaluated := { action with soleGround := .defectiveCreditReview }
private def omission : AssessmentDefect := ⟨reference, action.action, .knowingWithholding, .yes, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 8200000

theorem contractualTerminationRestrictionChecksEachGroundAndExactScope :
    (durationGroundRule common fixed).supported = true ∧
    (noticeGroundRule common shorter).supported = true ∧
    (invalidClauseRule common fixed).supported = true ∧
    (invalidClauseRule common shorter).supported = true ∧
    (invalidClauseRule common clause).guard.established false = true ∧
    (invalidClauseRule mortgage shorter).guard.established false = true ∧
    (invalidClauseRule { common with applicableAsFarAsSection505FourIsConcerned := .no } shorter).guard.established false = true ∧
    isOpen (invalidClauseRule common { clause with definedContractualTerm := .unknown }) = true ∧
    (terminationNoticeMediumRule common clause
      (send "Kündigungserklärung" (december 9) clause.clause .current .noticeOfTermination499One)).supported = true := by decide

theorem intentionActualRefusalAndAgreementAreIndependent :
    (refusalRightRule common planned).supported = true ∧
    (refusalTakenRule common planned).eventAt = (moment 12 10).tick? ∧
    (intentionDutyRule common { planned with exercised := .absent }).supported = true ∧
    (refusalTakenRule common { planned with exercised := .absent }).guard.established false = true ∧
    (refusalRightRule common { planned with basis := { draw with noRepaymentTimeDetermined := .no } }).guard.established false = true ∧
    (refusalRightRule common { planned with basis := { draw with agreedRefusalRightForThisDraw := .no } }).guard.established false = true ∧
    isOpen (refusalRightRule common { planned with basis := { draw with factualLegalReasonForThisDrawAtRelevantTime := .unknown } }) = true ∧
    (intentionNoticeRule common planned intentionNotice).supported = true ∧
    (intentionNoticeRule common planned { intentionNotice with delivery := portal }).supported = true ∧
    (intentionNoticeRule common planned { intentionNotice with delivery := unnamedPortal }).guard.established false = true ∧
    (intentionNoticeRule common planned { intentionNotice with delivery := send "Vor der Absicht" (december 6) draw.draw }).guard.established false = true := by decide

theorem reasonNoticeUsesActualSequenceAndOnlyWithholdsProtectedContent :
    (reasonDutyRule common planned disclosedReason).supported = true ∧
    (reasonWithheldRule common planned withheldReason).supported = true ∧
    (reasonDutyRule common planned withheldReason).guard.established false = true ∧
    (intentionDutyRule common planned).supported = true ∧
    (reasonNoticeRule common planned disclosedReason priorReason).supported = true ∧
    (reasonNoticeRule common { planned with exercised := .absent } disclosedReason priorReason).supported = true ∧
    (reasonNoticeRule common planned disclosedReason afterwardReason).supported = true ∧
    (reasonNoticeRule common planned disclosedReason { afterwardReason with priorNoticeWasPossible := .yes }).guard.established false = true ∧
    isOpen (reasonNoticeRule common planned disclosedReason ambiguousReason) = true ∧
    (reasonNoticeRule common planned disclosedReason { ambiguousReason with exercisedFirstAtSharedTick := .yes }).supported = true ∧
    isOpen (reasonWithheldRule common planned { disclosedReason with disclosureEndangersPublicSafetyOrOrder := .unknown }) = true := by decide

theorem specialContinuationAndCausalExceptionUseDistinctEntitlements :
    (invalidClauseRule indefiniteOld shorter).supported = true ∧
    (refusalRightRule indefiniteOld newDay).supported = true ∧
    (refusalRightRule indefiniteOld oldDay).guard.established false = true ∧
    (intentionNoticeRule indefiniteOld newDay inheritanceNotice).supported = true ∧
    (actionBlockedRule indefiniteOld action (.absent .yes)).guard.established false = true ∧
    (actionBlockedRule common { action with kind := .terminate } (.absent .yes)).supported = true ∧
    (actionBlockedRule mortgage { wronglyEvaluated with kind := .otherwiseEnd } (.absent .yes)).supported = true ∧
    (actionBlockedRule common action (.absent .yes)).supported = true ∧
    (actionBlockedRule common { action with soleGround := .otherIndependentGround } (.absent .yes)).guard.established false = true ∧
    (misconductExceptionRule common wronglyEvaluated (.recorded omission)).supported = true ∧
    (misconductExceptionRule common wronglyEvaluated (.recorded { omission with conduct := .falsification })).supported = true ∧
    (actionBlockedRule common wronglyEvaluated (.recorded omission)).guard.established false = true ∧
    (actionBlockedRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .no })).supported = true ∧
    isOpen (actionBlockedRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .unknown })) = true := by decide

private def demo (id text : String) (c : LoanCase) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"AG-" ++ id, text, findings, c.credit.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-lender-rights"
  title := "Kündigungsklauseln und Auszahlungsverweigerung (§ 499 BGB)"
  cases := [
    demo "FESTE-VERTRAGSLAUFZEIT" "Für das Allgemein-Verbraucherdarlehen ist eine feste Laufzeit vereinbart. Die Kündigungsfrist erreicht zwei Monate."
      common [durationGroundRule common fixed, noticeGroundRule common fixed, invalidClauseRule common fixed],
    demo "VEREINBARTE-FRIST-UNTER-ZWEI-MONATEN" "Der Vertrag enthält die bezeichnete Kündigungsklausel mit rechtlich bezeugter Frist von weniger als zwei Monaten."
      common [durationGroundRule common shorter, noticeGroundRule common shorter, invalidClauseRule common shorter],
    demo "FRIST-GENAU-ZWEI-MONATE" "Der Vertrag ist unbefristet. Die rechtlich bezeugte Kündigungsfrist beträgt genau zwei Monate."
      common [noticeGroundRule common clause, invalidClauseRule common clause],
    demo "KUENDIGUNGSERKLAERUNG-AUF-PAPIER" "Die konkrete, der Kündigungsklausel zugeordnete Erklärung ist dem Darlehensnehmer auf Papier zugegangen."
      common [terminationNoticeMediumRule common clause
        (send "Kündigungserklärung" (december 9) clause.clause .current .noticeOfTermination499One)],
    demo "FESTE-LAUFZEIT-OFFEN" "Die Kündigungsfrist ist nicht zu kurz. Ob eine bestimmte Vertragslaufzeit vereinbart wurde, bleibt ungeklärt."
      common [invalidClauseRule common { clause with definedContractualTerm := .unknown }],
    demo "SACHLICHER-GRUND-UND-AUSUEBUNG" "Die Parteien vereinbarten ein Auszahlungsverweigerungsrecht ohne bestimmte Rückzahlungszeit. Der sachliche Grund, die Absicht und die spätere Ausübung sind belegt."
      common [refusalRightRule common planned, refusalTakenRule common planned, intentionDutyRule common planned],
    demo "AUSZAHLUNGSVERWEIGERUNG-NUR-BEABSICHTIGT" "Die Ausübung ist beabsichtigt und rechtlich als Möglichkeit belegt. Sie hat nach vollständiger Fallakte bis zur Auswertung nicht stattgefunden."
      common [intentionDutyRule common { planned with exercised := .absent }, refusalTakenRule common { planned with exercised := .absent }],
    demo "ZEIT-ZUR-RUECKZAHLUNG-IST-BESTIMMT" "Die Fragestellung betrifft eine Anwendung von § 499 Abs. 2 bei bestimmter Rückzahlungszeit."
      common [refusalRightRule common { planned with basis := { draw with noRepaymentTimeDetermined := .no } }],
    demo "SACHLICHER-GRUND-OFFEN" "Auszahlungsbegehren und Vereinbarung sind belegt. Ob der behauptete Grund rechtlich sachlich ist, ist offen."
      common [refusalRightRule common { planned with basis := { draw with factualLegalReasonForThisDrawAtRelevantTime := .unknown } }],
    demo "ABSICHT-MIT-VERTRAGLICHEM-DATENTRAEGER" "Die Absicht wurde unverzüglich im für diesen Vertrag benannten dauerhaften Archiv mitgeteilt."
      common [intentionNoticeRule common planned { intentionNotice with delivery := portal }],
    demo "ABSICHT-MIT-NICHT-BENANNTEM-DATENTRAEGER" "Der verwendete dauerhafte Datenträger wurde für diese Mitteilung im Vertrag nicht benannt."
      common [intentionNoticeRule common planned { intentionNotice with delivery := unnamedPortal }],
    demo "GRUND-VOR-AUSUEBUNG-OFFENGELEGT" "Der Grund wurde nach belegter Absicht und vor tatsächlicher Ausübung rechtlich zugeordnet auf Papier mitgeteilt."
      common [reasonDutyRule common planned disclosedReason, reasonNoticeRule common planned disclosedReason priorReason],
    demo "GRUND-VOR-NOCH-AUSSTEHENDER-AUSUEBUNG" "Laut Fallakte fand die angekündigte Ausübung bisher nicht statt. Der Grund wurde bereits richtig mitgeteilt."
      common [reasonNoticeRule common { planned with exercised := .absent } disclosedReason priorReason],
    demo "VORAB-UNMOEGLICH-DANACH-UNVERZUEGLICH" "Vorabunterrichtung zu diesem Grund war rechtlich festgestellt unmöglich. Sie erfolgt unverzüglich nach der konkreten Ausübung."
      common [reasonNoticeRule common planned disclosedReason afterwardReason],
    demo "VORAB-MOEGLICH-ERST-DANACH-MITGETEILT" "Eine frühere Mitteilung war nach bezeugter Sachlage möglich. Die Mitteilung ging gleichwohl erst nach der Ausübung zu."
      common [reasonNoticeRule common planned disclosedReason { afterwardReason with priorNoticeWasPossible := .yes }],
    demo "GLEICHE-ZEITMARKE-OHNE-REIHENFOLGE" "Ausübung und Mitteilung tragen dieselbe Zeitmarke. Die rechtlich maßgebliche Reihenfolge ist offen."
      common [reasonNoticeRule common planned disclosedReason ambiguousReason],
    demo "NUR-GESCHUETZTES-EINZELELEMENT-ZURUECKHALTEN" "Ein Grund würde bei Bekanntgabe die öffentliche Sicherheit oder Ordnung gefährden. Ein weiterer Grund ist nachweislich offenlegbar."
      common [reasonWithheldRule common planned withheldReason, reasonDutyRule common planned withheldReason,
        reasonDutyRule common planned disclosedReason, intentionDutyRule common planned],
    demo "DULDUNG-DER-UEBERZIEHUNG-AUSGENOMMEN" "Für das konkret betreffende Allgemein-Verbraucherdarlehen greift der Ausschluss nach § 505 Abs. 4."
      { common with applicableAsFarAsSection505FourIsConcerned := .no }
      [invalidClauseRule { common with applicableAsFarAsSection505FourIsConcerned := .no } shorter,
        refusalRightRule { common with applicableAsFarAsSection505FourIsConcerned := .no } planned],
    demo "ALTVEREINBARUNG-UNBEFRISTET-STICHTAG" "Ein vor dem 20. November geschlossenes unbefristetes Allgemein-Verbraucherdarlehen ist belegt. Die Absicht zur Verweigerung entsteht am Stichtag und wird am Folgetag mitgeteilt."
      indefiniteOld [invalidClauseRule indefiniteOld shorter, refusalRightRule indefiniteOld newDay,
        intentionNoticeRule indefiniteOld newDay inheritanceNotice, actionBlockedRule indefiniteOld action (.absent .yes)],
    demo "ALTVEREINBARUNG-RAHMEN-VOR-STICHTAG" "Die geprüfte Absicht im fortbestehenden Altverhältnis bezieht sich auf den 19. November 2026."
      indefiniteOld [refusalRightRule indefiniteOld oldDay],
    demo "AUSSCHLIESSLICH-UNVOLLSTAENDIGE-ANGABEN" "Vorvertragliche Angaben blieben unvollständig. Dies ist der einzige festgestellte Anlass für Kündigung, anderweitige Beendigung oder ein Änderungsverlangen."
      common [actionBlockedRule common action (.absent .yes), actionBlockedRule common { action with kind := .terminate } (.absent .yes),
        actionBlockedRule common { action with kind := .otherwiseEnd } (.absent .yes)],
    demo "IMMOBILIARDARLEHEN-PRUEFFEHLER-ALS-EINZIGER-ANLASS" "Der einzige Anlass ist eine nicht ordnungsgemäße Kreditwürdigkeitsprüfung für das Immobiliar-Verbraucherdarlehen."
      mortgage [actionBlockedRule mortgage { wronglyEvaluated with kind := .otherwiseEnd } (.absent .yes)],
    demo "WISSENTLICH-VORENTHALTENE-RELEVANTE-ANGABEN" "Wissentlich vorenthaltene relevante Angaben verursachten den Prüfungsmangel im bezeichneten Umfang."
      common [misconductExceptionRule common wronglyEvaluated (.recorded omission),
        actionBlockedRule common wronglyEvaluated (.recorded omission)],
    demo "GEFAELSCHTE-ANGABEN-URSACHLICH" "Gefälschte relevante Angaben verursachten den konkreten Prüfungsmangel im ausgewiesenen Umfang."
      common [misconductExceptionRule common wronglyEvaluated (.recorded { omission with conduct := .falsification })],
    demo "VERSCHWEIGEN-OHNE-URSACHLICHE-WIRKUNG" "Die einschlägige Kreditprüfung war fehlerhaft. Das wissentlich Vorenthaltene hat nachweislich gerade diesen Mangel nicht verursacht."
      common [misconductExceptionRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .no }),
        actionBlockedRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .no })],
    demo "URSACHE-DES-PRUEFFEHLERS-OFFEN" "Ein Prüffehler und ein mögliches Vorenthalten sind belegt. Die für die Ausnahme erforderliche Ursächlichkeit ist offen."
      common [misconductExceptionRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .unknown }),
        actionBlockedRule common wronglyEvaluated (.recorded { omission with causedActualReviewDefectInThisScope := .unknown })]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanLenderRights
