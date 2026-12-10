import GermanLegalLean.Statutes.BGB.CustodyAgreements
import GermanLegalLean.Statutes.BGB.ReimbursementAndRemoval

namespace GermanLegalLean.BGB.CustodyPerformance

open CustodyAgreements
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (fact gap chronology)
open Obligations (Datum)

abbrev changeSource := "bgb.692.0.1.custodian-may-change-storage-method-if-informed-approval-could-be-expected"
abbrev changeNoticeSource := "bgb.692.0.2.notify-and-await-decision-before-change-unless-delay-dangerous"
abbrev expenseSource := "bgb.693.0.1.depositor-reimburses-reasonably-necessary-custody-expenses"
abbrev hazardSource := "bgb.694.0.1.depositor-replaces-damage-caused-by-thing-condition"
abbrev ignoranceSource := "bgb.694.0.1.exception-if-depositor-neither-knew-nor-ought-to-know-of-danger"
abbrev warningSource := "bgb.694.0.1.exception-for-relevant-warning-to-custodian"
abbrev knowledgeSource := "bgb.694.0.1.exception-if-custodian-knew-danger-without-warning"

structure Communication where
  ref : Ref
  about : String
  sender : String
  legalRecipient : String
  reached : Occurrence
  legallyReceivedByParticipant : Evidence := .unknown
  confirmsPreciselyThisSubject : Evidence := .unknown
  deriving Repr

def Communication.bound (m : Communication) (c : Contract) (sender recipient topic source : String) : Guard := .all [
  .check "Mitteilung betrifft genau diese Sache, Verwahrung, Beteiligten und konkret geprüfte Frage"
    (m.ref == c.ref && m.sender == sender && m.legalRecipient == recipient && m.about == topic && !topic.isEmpty),
  ({ref := m.ref,event := m.reached} : Point).bound c.ref c.asOf source "Mitteilung ging dem bezeichneten Beteiligten tatsächlich zu",
  fact source "Zugang wirkt rechtlich für genau diesen Beteiligten" m.legallyReceivedByParticipant,
  fact source "Die Mitteilung bezeichnet gerade den tatsächlich geprüften Gegenstand" m.confirmsPreciselyThisSubject]

inductive DecisionRecord where
  | informedApproval (statement : Communication)
  | informedRefusal (statement : Communication)
  | otherActualDecision (statement : Communication) (legallyDefinitiveOnThisProposal : Evidence)
  | noDecision (completelyVerified : Evidence)
  | unknown | disputed
  deriving Repr

def DecisionRecord.statement (r : DecisionRecord) : Option Communication :=
  match r with
  | .informedApproval m | .informedRefusal m | .otherActualDecision m _ => some m
  | _ => none

structure Change where
  proposal : String
  custody : CustodyAt
  previousAgreedMethod : String
  proposedMethod : String
  priorMethodLegallyAgreed : Evidence := .unknown
  informedApprovalCouldReasonablyBeExpected : Evidence := .unknown
  whetherDelayIsDangerous : Evidence := .unknown
  depositorDecision : DecisionRecord
  decisionBeforeChangeAtSharedMark : Evidence := .unknown
  priorDecisionsReviewedThroughTheChange : Evidence := .unknown
  deriving Repr

def Change.bound (a : Change) (c : Contract) (d : Deposit) (source : String) : Guard := .all [
  a.custody.during c d source,
  .check "Es geht um eine konkrete Änderung der zuvor genau bestimmten Aufbewahrungsart"
    (!a.proposal.isEmpty && !a.previousAgreedMethod.isEmpty && !a.proposedMethod.isEmpty && a.previousAgreedMethod != a.proposedMethod),
  fact source "Bisherige Aufbewahrungsart war bei diesem Vertrag für diese Sache rechtlich vereinbart" a.priorMethodLegallyAgreed]

def Change.knownEarlierRefusal (a : Change) (c : Contract) (d : Deposit) : Guard :=
  let closed := fact changeSource "Entscheidungsakte des konkreten Vorschlags ist bis zur Durchführung vollständig überprüft"
    a.priorDecisionsReviewedThroughTheChange
  let validDecision := fun (msg : Communication) => .all [
    msg.bound c c.ref.depositor c.ref.keeper a.proposal changeSource,
    chronology changeSource [c.concluded,d.handover,msg.reached,a.custody.action.event]]
  let beforeChange := fun (msg : Communication) =>
    PaidBusinessManagement.ordered changeSource "Die wirksame Entscheidung war bereits vor der konkreten Änderung bekannt"
      msg.reached a.custody.action.event a.decisionBeforeChangeAtSharedMark
  let hasNoKnownRefusal := fun (binding : Guard) =>
    if binding.established then .deny (fact changeSource "Die konkret einschlägige, vollständig geprüfte Entscheidung ist keine frühere Ablehnung" .yes)
    else if binding.established false then gap changeSource "Fehlende Eignung einer Antwort als eigener Entscheidungsbeleg klärt keine frühere Ablehnung"
    else binding
  match a.depositorDecision with
  | .informedRefusal msg =>
    if msg.ref != c.ref || msg.about != a.proposal || msg.sender != c.ref.depositor || msg.legalRecipient != c.ref.keeper then
      gap changeSource "Konkrete Ablehnung des richtigen Hinterlegers gerade zu diesem Änderungsvorschlag"
    else
      let valid := validDecision msg
      let earlier := beforeChange msg
      if !valid.established then
        if valid.established false then gap changeSource "Der vorgelegte Ablehnungsbeleg klärt keine Entscheidung über diese konkrete Verwahrung"
        else valid
      else if earlier.established false then hasNoKnownRefusal closed
      else .all [valid,earlier]
  | .informedApproval msg => hasNoKnownRefusal (.all [validDecision msg,closed])
  | .otherActualDecision msg definitive => hasNoKnownRefusal (.all [validDecision msg,closed,
    fact changeSource "Das verbindlich beantwortete Anliegen betrifft die konkrete Änderung" definitive])
  | .noDecision verified =>
    if verified == .yes then .deny (fact changeSource "In der vollständig geprüften Akte fehlt eine wirksame Ablehnung vor der Änderung" verified)
    else if verified == .disputed then fact changeSource "Frühere Ablehnung dieses vertraulich bestimmten Vorschlags ist streitig" verified
    else gap changeSource "Ob der konkrete Vorschlag bereits rechtlich wirksam abgelehnt worden ist"
  | .unknown => gap changeSource "Ob ein bereits vorher geäußerter gegenteiliger Wille des Hinterlegers vorliegt"
  | .disputed => fact changeSource "Gegenteiliger Wille des Hinterlegers bei der Änderung ist streitig" .disputed

def Change.substantivePower (a : Change) (c : Contract) (d : Deposit) : Guard := .all [
  a.bound c d changeSource,
  c.correspondingRule .changeMethod a.custody.action.event.atTime changeSource,
  fact changeSource "Nach den tatsächlichen Umständen durfte der Verwahrer annehmen, dass der informierte Hinterleger die konkrete Änderung billigen würde"
    a.informedApprovalCouldReasonablyBeExpected,
  .deny (a.knownEarlierRefusal c d)]

def Change.dutyToNotifyAndWait (a : Change) (c : Contract) (d : Deposit) : Guard := .all [
  a.bound c d changeNoticeSource,
  c.correspondingRule .changeProcedure a.custody.action.event.atTime changeNoticeSource,
  .deny (fact changeNoticeSource "Mit dem Aufschub dieser konkreten Änderung ist eine Gefahr verbunden" a.whetherDelayIsDangerous)]

structure ChangeProcedure where
  notification : Communication
  noticeBeforeDecisionAtSharedMark : Evidence := .unknown
  noticeBeforeChangeAtSharedMark : Evidence := .unknown
  deriving Repr

def ChangeProcedure.fulfilled (n : ChangeProcedure) (a : Change) (c : Contract) (d : Deposit) : Guard := .all [
  a.dutyToNotifyAndWait c d,
  n.notification.bound c c.ref.keeper c.ref.depositor a.proposal changeNoticeSource,
  PaidBusinessManagement.ordered changeNoticeSource "Hinweis auf die konkrete Änderung ist vor ihrer Durchführung zugegangen"
    n.notification.reached a.custody.action.event n.noticeBeforeChangeAtSharedMark,
  match a.depositorDecision.statement with
  | none =>
    (match a.depositorDecision with
    | .noDecision verified =>
      if verified == .yes then .deny (fact changeNoticeSource "Hinterleger hat vor der Änderung keine Entschließung mitgeteilt" verified)
      else if verified == .disputed then fact changeNoticeSource "Entschließung im konkreten Fall streitig" verified
      else gap changeNoticeSource "Vor der Änderung zugegangene Entschließung des Hinterlegers"
    | .disputed => fact changeNoticeSource "Zeitlicher oder sachlicher Inhalt der Entschließung ist streitig" .disputed
    | _ => gap changeNoticeSource "Vor der Änderung zugegangene Entschließung des Hinterlegers")
  | some decision => .all [
    decision.bound c c.ref.depositor c.ref.keeper a.proposal changeNoticeSource,
    (match a.depositorDecision with
    | .otherActualDecision _ definitive => fact changeNoticeSource "Diese Antwort ist eine rechtlich selbständige Entschließung über die angekündigte Änderung" definitive
    | _ => .top),
    chronology changeNoticeSource [c.concluded,d.handover,n.notification.reached,decision.reached,a.custody.action.event],
    PaidBusinessManagement.ordered changeNoticeSource "Gerade die auf diese Mitteilung folgende Entschließung wurde abgewartet"
      n.notification.reached decision.reached n.noticeBeforeDecisionAtSharedMark,
    PaidBusinessManagement.ordered changeNoticeSource "Entschließung ist vor der konkreten Änderung zugegangen"
      decision.reached a.custody.action.event a.decisionBeforeChangeAtSharedMark]]

def Change.permittedWithProcedure (a : Change) (c : Contract) (d : Deposit) (notice : Datum (Option ChangeProcedure)) : Guard := .all [
  a.substantivePower c d,
  c.correspondingRule .changeProcedure a.custody.action.event.atTime changeNoticeSource,
  .any [fact changeNoticeSource "Belegte Gefahr bei Aufschub lässt die vorangehende Anzeige- und Wartepflicht in diesem Fall entfallen" a.whetherDelayIsDangerous,
    notice.checked "Nachweis tatsächlich zugegangener Vorabmitteilung und abgewarteter Entscheidung" [changeNoticeSource] fun
      | none => .bottom
      | some review => review.fulfilled a c d]]

inductive ExpensePhase where
  | preparation (legallyNecessaryForThisAcceptedCustody : Evidence)
  | actualCustody (assessment : CustodyAt)
  | unknown | disputed
  deriving Repr

structure Expense where
  ref : Ref
  expense : String
  expendedBy : String
  occurred : Occurrence
  phase : ExpensePhase
  spendWasForPreservingThisThing : Evidence := .unknown
  reasonablyRegardedAsNecessaryAtThisTime : Evidence := .unknown
  occurredAfterConclusionAtSharedMark : Evidence := .unknown
  deriving Repr

def Expense.eligible (o : Expense) (c : Contract) (d : Deposit) : Guard := .all [
  c.formed expenseSource,
  c.correspondingRule .expenses o.occurred.atTime expenseSource,
  .check "Ausgabe ist konkret bestimmt und dem Verwahrer dieses Vertrags zugeordnet"
    (o.ref == c.ref && !o.expense.isEmpty && o.expendedBy == c.ref.keeper),
  ({ref := o.ref,event := o.occurred} : Point).bound c.ref c.asOf expenseSource "Der Verwahrer hat den konkret bezeichneten Aufwand tatsächlich getätigt",
  chronology expenseSource [c.concluded,o.occurred],
  followsOrCoincides expenseSource "Die Ausgabe ist dem bereits geschlossenen konkreten Verwahrungsvertrag zeitlich zugeordnet"
    c.concluded o.occurred o.occurredAfterConclusionAtSharedMark,
  (match o.phase with
  | .preparation valid => fact expenseSource "Vorbereitung war rechtlich für die bereits vereinbarte konkrete Aufbewahrung erforderlich" valid
  | .actualCustody assessment => .all [assessment.during c d expenseSource,
    chronology expenseSource [d.handover,assessment.action.event,o.occurred],
    .check "Die Aufwandsbeurteilung betrifft dasselbe Ausgabenereignis während der Aufbewahrung" (sameEvent assessment.action.event o.occurred)]
  | .unknown => gap expenseSource "Erforderliche Vorbereitung oder tatsächliche Aufbewahrung als Zeitpunkt dieser Ausgabenposition"
  | .disputed => fact expenseSource "Phase und rechtliche Zuordnung der Aufwendung sind streitig" .disputed),
  fact expenseSource "Der bezeichnete Aufwand diente genau dem Zweck der vereinbarten Aufbewahrung" o.spendWasForPreservingThisThing,
  fact expenseSource "Nach den Umständen zur Zeit der Ausgabe durfte der Verwahrer gerade diese Aufwendung für erforderlich halten"
    o.reasonablyRegardedAsNecessaryAtThisTime]

structure ExpensePayment where
  ref : Ref
  expense : String
  payer : String
  paid : Occurrence
  amountCents : Datum Nat
  actuallyDischargedPreciselyThisExpense : Evidence := .unknown
  deriving Repr

def Expense.reimbursement (o : Expense) (c : Contract) (d : Deposit) (payment : ExpensePayment) (next : Nat → Guard) : Guard := .all [
  o.eligible c d,
  .check "Tatsächlicher Vermögensaufwand betrifft dieselbe konkrete Ausgabe und wurde vom Verwahrer getragen"
    (payment.ref == o.ref && payment.expense == o.expense && payment.payer == c.ref.keeper && sameEvent payment.paid o.occurred),
  ({ref := payment.ref,event := payment.paid} : Point).bound c.ref c.asOf expenseSource "Verwahrer hat genau diese Aufwendung tatsächlich bezahlt",
  chronology expenseSource [c.concluded,o.occurred,payment.paid],
  fact expenseSource "Die tatsächliche Zahlung betrifft genau den geltend gemachten Kostenposten" payment.actuallyDischargedPreciselyThisExpense,
  payment.amountCents.checked "Tatsächlich aufgewendeter Betrag in Euro-Cent" [expenseSource] fun amount =>
    .all [.check "Der Verwahrer hat einen bezifferten positiven Aufwand getragen" (0 < amount),next amount]]

def Expense.releaseRule (o : Expense) (c : Contract) (debt : ReimbursementAndRemoval.OutstandingDebt) : ReimbursementAndRemoval.ReleaseCase :=
  ⟨⟨o.expense,c.ref.keeper,c.ref.depositor,c.ref.object⟩,c.asOf,c.pinnedLawApplies,.yes,debt,{}⟩

def Expense.releaseOwed (o : Expense) (c : Contract) (d : Deposit) (debt : ReimbursementAndRemoval.OutstandingDebt) : Guard := .all [
  o.eligible c d,chronology expenseSource [c.concluded,o.occurred,debt.assumption],
  .check "Verbindlichkeit wurde in genau dem zugeordneten Aufwendungsereignis eingegangen" (sameEvent debt.assumption o.occurred),
  (o.releaseRule c debt).release]

def Expense.allowSecurityInstead (o : Expense) (c : Contract) (d : Deposit) (debt : ReimbursementAndRemoval.OutstandingDebt) : Guard := .all [
  o.releaseOwed c d debt,(o.releaseRule c debt).mayGiveSecurity]

structure Hazard where
  ref : Ref
  id : String
  propertyAtDeposit : Occurrence
  dangerousPropertyOfThisDepositedThing : Evidence := .unknown
  depositorKnewAtDeposit : Evidence := .unknown
  depositorOughtToHaveKnownAtDeposit : Evidence := .unknown
  custodianActuallyKnewWithoutWarningAtLegallyRelevantTime : Evidence := .unknown
  deriving Repr

def Hazard.bound (h : Hazard) (c : Contract) (d : Deposit) : Guard := .all [
  d.safekeepingOwed c,
  c.correspondingRule .dangerousCondition d.handover.atTime hazardSource,
  .check "Die bezeichnete Beschaffenheit betrifft genau diese hinterlegte Sache und den tatsächlichen Hinterlegungszeitpunkt"
    (h.ref == c.ref && !h.id.isEmpty && sameEvent h.propertyAtDeposit d.handover),
  chronology hazardSource [d.handover,h.propertyAtDeposit],
  (if h.propertyAtDeposit.established == .no && h.dangerousPropertyOfThisDepositedThing == .yes then
    fact hazardSource "Positiver Gefahrenbefund benutzt eine bei genau dieser Hinterlegung ausdrücklich verneinte Tatsache" .disputed
  else h.propertyAtDeposit.observed c.asOf "Konkreter Anknüpfungspunkt der Beschaffenheitsprüfung ist die tatsächliche Hinterlegung" [hazardSource]),
  fact hazardSource "Die Beschaffenheit der konkret hinterlegten Sache stellte eine Gefahr dar" h.dangerousPropertyOfThisDepositedThing]

def Hazard.depositorCouldNotKnow (h : Hazard) (c : Contract) (d : Deposit) : Guard := .all [
  h.bound c d,
  .deny (fact ignoranceSource "Hinterleger kannte die konkret gefährliche Beschaffenheit bei der Hinterlegung" h.depositorKnewAtDeposit),
  .deny (fact ignoranceSource "Hinterleger musste die konkrete gefährliche Beschaffenheit bei der Hinterlegung erkennen" h.depositorOughtToHaveKnownAtDeposit)]

def Hazard.custodianKnew (h : Hazard) (c : Contract) (d : Deposit) : Guard := .all [
  h.bound c d,
  fact knowledgeSource "Verwahrer kannte gerade diese gefährliche Beschaffenheit im rechtlich maßgeblichen Zeitpunkt auch ohne Anzeige"
    h.custodianActuallyKnewWithoutWarningAtLegallyRelevantTime]

inductive WarningReview where
  | actual (statement : Communication) (legallyTimelyForThisHazard : Evidence) (warnedBeforeDamageAtSharedMark : Evidence)
  | noWarning (positivelyExcludedAdequateWarning : Evidence)
  | unknown | disputed
  deriving Repr

def WarningReview.exempts (w : WarningReview) (h : Hazard) (c : Contract) (d : Deposit) (damage : Occurrence) : Guard :=
  match w with
  | .actual notice timely shared =>
    if notice.ref != c.ref || notice.about != h.id || notice.sender != c.ref.depositor || notice.legalRecipient != c.ref.keeper then
      gap warningSource "Warnung über genau diese gefährliche Beschaffenheit gehört zu diesem Verwahrer und Vertrag"
    else .all [h.bound c d,notice.bound c c.ref.depositor c.ref.keeper h.id warningSource,
      chronology warningSource [d.handover,notice.reached,damage],
      PaidBusinessManagement.ordered warningSource "Die konkret ausreichende Warnung ist vor dem betreffenden Schaden zugegangen"
        notice.reached damage shared,
      fact warningSource "Tatsächliche Anzeige dieser gefährlichen Eigenschaft war im konkreten Verwahrungsverhältnis rechtlich rechtzeitig und ausreichend" timely]
  | .noWarning established =>
    if established == .yes then .deny (fact warningSource "Einschlägige und rechtzeitige Warnung ist nachweislich ausgeblieben" established)
    else if established == .disputed then fact warningSource "Vorliegen einer ausreichenden Warnung ist streitig" established
    else gap warningSource "Rechtzeitig zugegangene ausreichende Warnung für die konkrete gefährliche Eigenschaft"
  | .unknown => gap warningSource "Angaben über die konkret bezeichnete gefährliche Beschaffenheit wurden dem Verwahrer rechtzeitig zur Kenntnis gebracht"
  | .disputed => fact warningSource "Warnung über die konkret gefährliche Eigenschaft ist streitig" .disputed

structure ThingDamage where
  ref : Ref
  recipient : String
  claim : String
  hazard : String
  arose : Occurrence
  amountCents : Datum Nat
  causedByThisHazard : Evidence := .unknown
  afterDepositAtSharedMark : Evidence := .unknown
  deriving Repr

def ThingDamage.entitlement (loss : ThingDamage) (c : Contract) (d : Deposit) (h : Hazard) (w : WarningReview) : Guard := .all [
  h.bound c d,
  .check "Die konkrete Schadensposition betrifft diesen Verwahrungsvertrag und den betroffenen Verwahrer"
    (loss.ref == c.ref && loss.recipient == c.ref.keeper && !loss.claim.isEmpty && loss.hazard == h.id),
  ({ref := loss.ref,event := loss.arose} : Point).bound c.ref c.asOf hazardSource "Der Verwahrer erlitt den konkreten geltend gemachten Schaden",
  chronology hazardSource [d.handover,h.propertyAtDeposit,loss.arose],
  followsOrCoincides hazardSource "Der tatsächlich kausale Schaden liegt bei oder nach der Hinterlegung"
    d.handover loss.arose loss.afterDepositAtSharedMark,
  fact hazardSource "Gerade die konkret benannte Beschaffenheit der hinterlegten Sache verursachte den behaupteten Schaden beim Verwahrer" loss.causedByThisHazard,
  .deny (.any [h.depositorCouldNotKnow c d,w.exempts h c d loss.arose,h.custodianKnew c d])]

def ThingDamage.amountOwed (loss : ThingDamage) (c : Contract) (d : Deposit) (h : Hazard) (w : WarningReview) (next : Nat → Guard) : Guard := .all [
  loss.entitlement c d h w,loss.amountCents.checked "Höhe des konkret aus der Beschaffenheit stammenden Schadens in Euro-Cent" [hazardSource] fun amount =>
    .all [.check "Ein bezifferter positiver Schaden wird geltend gemacht" (0 < amount),next amount]]

end GermanLegalLean.BGB.CustodyPerformance
