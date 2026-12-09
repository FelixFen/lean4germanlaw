import GermanLegalLean.Statutes.BGB.ConsumerLoanScope
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.ConsumerLoanDebtorProtection

open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open AssignmentDebtorProtection (Transfer)
open PerformanceBreach (Occurrence)

abbrev defenseSource := "bgb.496.1.1.waiver-of-section-404-defenses-ineffective"
abbrev setOffSource := "bgb.496.1.1.waiver-of-section-406-setoff-ineffective"
abbrev transferSource := "bgb.496.2.1.previous-lenders-prompt-notice-of-transfer-or-change"
abbrev identitySource := "bgb.496.2.1.contact-details-under-article-246b"
abbrev exemptionSource := "bgb.496.2.2.exception-for-assignment-with-previous-lender-solely-acting"
abbrev laterNoticeSource := "bgb.496.2.3.prompt-later-notice-after-loss-of-exception"
abbrev billSource := "bgb.496.3.1.prohibition-on-obligation-to-incur-bill-liability"
abbrev chequeSource := "bgb.496.3.2.prohibition-on-lender-accepting-cheque-as-security"
abbrev surrenderSource := "bgb.496.3.3.borrower-may-always-demand-surrender-of-prohibited-instrument"
abbrev damageSource := "bgb.496.3.4.damage-caused-by-prohibited-bill-or-cheque"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Der frühere Anwendungsbereich ist separat bezeugt. Der Anschluss ordnet
    keinen vor dem Reformtag abgeschlossenen Einzelvorgang rückwirkend ein. -/
structure LegacyApplication where
  loan : LoanRef
  concluded : Moment
  unbefristet : Evidence := .unknown
  generalConsumerLoanUnderEarlierLaw : Evidence := .unknown
  appliesToTheExaminedLegalQuestion : Evidence := .unknown
  deriving Repr

def LegacyApplication.check (a : LegacyApplication) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan a.loan transferSource "Übergangsbeleg nach Art. 229 § 71 Abs. 2 EGBGB" (
    if a.concluded.tick? != c.timeMark then
      premise transferSource "Übergangsbeleg ist nicht für den geprüften Abschlusszeitpunkt bezeugt" .unknown
    else .all [c.formed, c.roles,
      .check "Die Anwendung der Neufassung wird ab dem Reformstichtag beurteilt"
        (ConsumerLoanScope.reformCutoff.noLaterThan c.asOf),
      premise transferSource "Der Altvertrag ist ein unbefristetes Darlehen" a.unbefristet,
      premise transferSource "Das frühere Regelwerk ordnet dieses bestehende Gelddarlehen als Allgemein-Verbraucherdarlehen ein"
        a.generalConsumerLoanUnderEarlierLaw,
      premise transferSource "Die Übergangsregel trägt die Anwendung für die geprüfte Rechtsfrage ohne unterstellte Rückwirkung"
        a.appliesToTheExaminedLegalQuestion])

def governingLoan (f : ConsumerLoanScope.Facts) (legacy : Assessment LegacyApplication := .unknown) : Guard :=
  if f.context.relevantTimeEstablished == .yes &&
      !ConsumerLoanScope.reformCutoff.noLaterThan f.context.atTime then
    legacy.guard transferSource "Ein anwendbarer unbefristeter Allgemein-Verbraucherdarlehensaltvertrag ist belegt"
      (·.check f.context)
  else .all [f.withinScope .bgb496, f.context.formed]

structure Waiver where
  loan : LoanRef
  id : String
  borrower : String
  declaredTo : String
  legalAgreement : Observation
  actuallyAgreedForExactlyThisLoan : Evidence := .unknown
  waivesDefensesAgainstAssigneeUnder404 : Evidence := .unknown
  waivesSetOffAgainstAssigneeUnder406 : Evidence := .unknown
  legacy : Assessment LegacyApplication := .unknown
  deriving Repr

def Waiver.scope (w : Waiver) (f : ConsumerLoanScope.Facts) (source : String) : Guard :=
  let c := f.context
  c.sameLoan w.loan source "Verzichtsvereinbarung" (.all [
    governingLoan f w.legacy,
    .check "Konkret beurteilte Vereinbarung, verträglicher Empfänger und Darlehensnehmer sind bezeichnet"
      (!w.id.isEmpty && !w.declaredTo.isEmpty && w.borrower == c.reference.borrower && w.declaredTo != w.borrower),
    w.legalAgreement.seen c.asOf "Die konkrete Verzichtsklausel ist als vereinbart bezeugt" [source],
    premise source "Vereinbarung betrifft rechtlich den genau bezeichneten Schutzumfang dieses Darlehens"
      w.actuallyAgreedForExactlyThisLoan])

def Waiver.ineffectiveDefenseTerm (w : Waiver) (f : ConsumerLoanScope.Facts) : Guard := .all [
  w.scope f defenseSource,
  premise defenseSource "Der Verzicht betrifft die Möglichkeit, bestehende Einwendungen nach § 404 gegen den Abtretungsgläubiger zu erheben"
    w.waivesDefensesAgainstAssigneeUnder404]

def Waiver.ineffectiveOffsetTerm (w : Waiver) (f : ConsumerLoanScope.Facts) : Guard := .all [
  w.scope f setOffSource,
  premise setOffSource "Der Verzicht betrifft das Recht zur Aufrechnung gegen den Abtretungsgläubiger im Sinne des § 406"
    w.waivesSetOffAgainstAssigneeUnder406]

structure OtherLenderChange where
  id : String
  previous : String
  current : String
  actualChange : Occurrence
  lawfulSubstitutionOfLenderForThisLoan : Evidence := .unknown
  deriving Repr

inductive ChangeEvent where
  | assigned (evidence : Transfer)
  | otherLenderChange (evidence : OtherLenderChange)
  deriving Repr

def ChangeEvent.id : ChangeEvent → String
  | .assigned t => t.key.id | .otherLenderChange t => t.id

def ChangeEvent.previous : ChangeEvent → String
  | .assigned t => t.key.fromCreditor | .otherLenderChange t => t.previous

def ChangeEvent.current : ChangeEvent → String
  | .assigned t => t.key.toCreditor | .otherLenderChange t => t.current

def ChangeEvent.time : ChangeEvent → Tick
  | .assigned t => t.boundary.atTime | .otherLenderChange t => t.actualChange.atTime

def ChangeEvent.isAssignment : ChangeEvent → Bool
  | .assigned (.contract ..) => true | _ => false

structure Change where
  loan : LoanRef
  event : ChangeEvent
  attributableToThisLoanAndItsCurrentLender : Evidence := .unknown
  deriving Repr

def Change.chronology (r : Change) (c : ConsumerLoanScope.Context) : Guard :=
  let evaluation := match c.evaluationMark with
    | some limit => .check "Gläubigerwechsel liegt bis zum beurteilten Zeitpunkt vor" (r.event.time ≤ limit)
    | none => premise transferSource "Bewertungszeitpunkt des Gläubigerwechsels liegt außerhalb der unterstützten Zeitachse" .unknown
  let conclusion := match c.relevantTimeEstablished, c.timeMark with
    | .yes, some concluded => .check "Feststehender Vertragsschluss liegt vor oder beim Gläubigerwechsel"
        (concluded ≤ r.event.time)
    | .disputed, _ => premise transferSource "Maßgeblicher Vertragsschluss ist widersprüchlich belegt" .disputed
    | _, _ => premise transferSource "Zeitpunkt des maßgeblichen Vertragsschlusses ist für diese Chronologie offen" .unknown
  .all [conclusion, evaluation]

def Change.applies (r : Change) (f : ConsumerLoanScope.Facts)
    (legacy : Assessment LegacyApplication := .unknown) : Guard :=
  let c := f.context
  c.sameLoan r.loan transferSource "Abtretung oder Wechsel des Darlehensgebers" (.all [
    governingLoan f legacy,
    .check "Der bezeichnete Gläubigerwechsel betrifft zwei verschiedene Gläubiger"
      (!r.event.id.isEmpty && !r.event.previous.isEmpty && !r.event.current.isEmpty && r.event.previous != r.event.current),
    r.chronology c,
    premise transferSource "Beteiligte Gläubigerstellung und übertragener Forderungsumfang sind für dieses Darlehen konkret nachgewiesen"
      r.attributableToThisLoanAndItsCurrentLender,
    match r.event with
    | .assigned transfer => .all [
        .check "Ein tatsächlich wirksamer vertraglicher Forderungsübergang betrifft diese aus dem Darlehen stammende Forderung und denselben Darlehensnehmer"
          (r.event.isAssignment && transfer.key.debtor == c.reference.borrower &&
            transfer.key.claim.claim.legalOrigin == c.reference.loan),
        (match c.evaluationMark with
        | some limit => .check "Die Abtretungsprüfung reicht bis höchstens zum beurteilten Zeitpunkt" (transfer.frame.asOf ≤ limit)
        | none => premise transferSource "Vergleich des Abtretungs- und Bewertungszeitpunkts ist offen" .unknown),
        transfer.scope transferSource]
    | .otherLenderChange t => .all [
        match c.evaluationMark with
        | some limit => t.actualChange.observed limit "In der Person des Darlehensgebers trat der zugeordnete Wechsel ein" [transferSource]
        | none => premise transferSource "Bewertungszeitpunkt des tatsächlichen Gläubigerwechsels ist offen" .unknown,
        premise transferSource "Genau diese neue Person ist im bezeichneten Zeitpunkt rechtlich Darlehensgeber geworden"
          t.lawfulSubstitutionOfLenderForThisLoan]])

structure ExclusiveServicing where
  loan : LoanRef
  change : String
  previous : String
  current : String
  agreement : Occurrence
  coversOnlyPreviousLendersRole : Evidence := .unknown
  stillExclusiveAtAssignment : Evidence := .unknown
  cessation : Observation := .unknown
  legalLossOfTheRequirements : Evidence := .unknown
  deriving Repr

def ExclusiveServicing.qualifiesAtAssignment (s : ExclusiveServicing) (r : Change) : Guard :=
  if !r.event.isAssignment then .check "Die Ausnahme für das alleinige Auftreten betrifft eine Abtretung" false
  else if s.loan != r.loan || s.change != r.event.id || s.previous != r.event.previous || s.current != r.event.current then
    premise exemptionSource "Vereinbarung des alleinigen Auftretens ist für genau diese Abtretung offen" .unknown
  else .all [
    s.agreement.observed r.event.time "Ausschließliches weiteres Auftreten war für den konkreten Abtretungszeitpunkt vereinbart" [exemptionSource],
    premise exemptionSource "Die rechtlich einschlägige Vereinbarung sieht weiterhin allein den bisherigen Darlehensgeber im Verhältnis zum Darlehensnehmer vor"
      s.coversOnlyPreviousLendersRole,
    premise exemptionSource "Die Voraussetzungen des Ausnahmetatbestands lagen zum maßgeblichen Abtretungszeitpunkt vor"
      s.stillExclusiveAtAssignment]

def ExclusiveServicing.ended (s : ExclusiveServicing) (r : Change) (c : ConsumerLoanScope.Context) : Guard := .all [
  s.qualifiesAtAssignment r,
  s.cessation.seen c.asOf "Voraussetzungen des alleinigen Auftretens sind tatsächlich entfallen" [laterNoticeSource],
  match s.cessation.when?.bind Moment.tick? with
  | some endAt => .check "Das beurteilte Ende dieser ausschließlichen Regelung liegt nach der Abtretung" (r.event.time < endAt)
  | none => premise laterNoticeSource "Rechtlich zugeordneter Zeitpunkt des Wegfalls der Ausnahme fehlt" .unknown,
  premise laterNoticeSource "Gerade die Voraussetzungen der früheren Ausnahme sind weggefallen" s.legalLossOfTheRequirements]

structure ChangeNotice where
  loan : LoanRef
  change : String
  issuedOnBehalfOf : String
  borrower : String
  newCreditor : String
  delivered : Observation
  legallyDueForThisTrigger : Evidence := .unknown
  namesTheChange : Evidence := .unknown
  article246bIdentityAndActivity : Evidence := .unknown
  article246bContactChannels : Evidence := .unknown
  article246bRegisterIfApplicable : Evidence := .unknown
  promptForThisTrigger : Evidence := .unknown
  orderAtSharedTick : Evidence := .unknown
  deriving Repr

def ChangeNotice.complies (n : ChangeNotice) (r : Change) (c : ConsumerLoanScope.Context) (trigger : Tick) (source : String) : Guard :=
  c.sameLoan n.loan source "Mitteilungsbeleg" (.all [
    .check "Die tatsächliche Mitteilung stammt rechtlich für den bisherigen Darlehensgeber und betrifft Darlehensnehmer und neuen Gläubiger dieses Wechsels"
      (n.change == r.event.id && n.issuedOnBehalfOf == r.event.previous && n.borrower == c.reference.borrower &&
        n.newCreditor == r.event.current),
    n.delivered.seen c.asOf "Die genau zugeordnete Mitteilung ist dem Darlehensnehmer tatsächlich zugegangen" [source],
    match n.delivered.when?.bind Moment.tick? with
    | some received =>
      if received == trigger then premise source "Bei gleicher Zeitmarke ist der Zugang nach dem betreffenden Pflichtanlass belegt"
        n.orderAtSharedTick
      else .check "Mitteilung geht nach dem genau einschlägigen Pflichtanlass zu" (trigger < received)
    | none => premise source "Rechtlich beurteilte Reihenfolge von Pflichtanlass und Zugang ist offen" .unknown,
    premise source "Mitteilung ist für genau diesen Pflichtanlass rechtlich beachtlich" n.legallyDueForThisTrigger,
    premise source "Mitteilung bezeichnet die konkrete Abtretung oder den Wechsel in der Person des Darlehensgebers" n.namesTheChange,
    premise identitySource "Identität und Hauptgeschäftstätigkeit gemäß Art. 246b § 1 Abs. 1 Nr. 1 sind vollständig zugeordnet"
      n.article246bIdentityAndActivity,
    premise identitySource "Anschrift und einschlägige Kontaktmöglichkeiten gemäß Art. 246b § 1 Abs. 1 Nr. 2 sind vollständig zugeordnet"
      n.article246bContactChannels,
    premise identitySource "Bei bestehender Registereintragung sind Register und Kennung gemäß Art. 246b § 1 Abs. 1 Nr. 4 enthalten"
      n.article246bRegisterIfApplicable,
    premise source "Mitteilung ist für genau diesen Pflichtanlass rechtlich unverzüglich" n.promptForThisTrigger])

structure Reporting where
  loan : ConsumerLoanScope.Facts
  change : Change
  service : Assessment ExclusiveServicing := .unknown
  normalNotice : Assessment ChangeNotice := .unknown
  deferredNotice : Assessment ChangeNotice := .unknown
  legacy : Assessment LegacyApplication := .unknown
  deriving Repr

def Reporting.exemptInitially (f : Reporting) : Guard :=
  if !f.change.event.isAssignment then .check "Ausnahme gilt allein bei Abtretungen" false
  else .all [f.change.applies f.loan f.legacy,
    f.service.guard exemptionSource "Rechtlich beachtliche Vereinbarung über ausschließliches früheres Auftreten"
      (fun s => s.qualifiesAtAssignment f.change)]

def Reporting.initialDuty (f : Reporting) : Guard := .all [
  f.change.applies f.loan f.legacy, .deny f.exemptInitially]

def Reporting.endedExemption (f : Reporting) : Guard := .all [
  f.exemptInitially,
  f.service.guard laterNoticeSource "Voraussetzungen des ursprünglich belegten Ausnahmetatbestands sind fortgefallen"
    (fun s => s.ended f.change f.loan.context)]

def Reporting.initiallyComplied (f : Reporting) : Guard := .all [
  f.initialDuty,
  f.normalNotice.guard transferSource "Zu dieser Abtretung oder dem Gläubigerwechsel rechtlich unverzüglich erteilte Mitteilung"
    (fun n => n.complies f.change f.loan.context f.change.event.time transferSource)]

def Reporting.laterComplied (f : Reporting) : Guard := .all [
  f.endedExemption,
  match f.service with
  | .recorded service =>
    match service.cessation.when?.bind Moment.tick? with
    | some trigger => f.deferredNotice.guard laterNoticeSource "Beim Wegfall der Ausnahme rechtlich unverzüglich nachgeholte Mitteilung"
        (fun n => n.complies f.change f.loan.context trigger laterNoticeSource)
    | none => premise laterNoticeSource "Konkreter Zeitpunkt für die nachzuholende Mitteilung bleibt offen" .unknown
  | _ => premise laterNoticeSource "Rechtlich maßgeblicher Wegfall der vorigen Vereinbarung ist noch zuzuordnen" .unknown]

inductive InstrumentKind where
  | bill | cheque | other | unknown | disputed
  deriving BEq, Repr

def InstrumentKind.billEvidence : InstrumentKind → Evidence
  | .bill => .yes | .other | .cheque => .no | .unknown => .unknown | .disputed => .disputed

def InstrumentKind.chequeEvidence : InstrumentKind → Evidence
  | .cheque => .yes | .other | .bill => .no | .unknown => .unknown | .disputed => .disputed

structure InstrumentCase where
  loan : LoanRef
  instrument : String
  kind : InstrumentKind
  borrower : String
  lender : String
  liabilityForLoanClaims : Evidence := .unknown
  attributableBillObligationImposed : Evidence := .unknown
  issuedByBorrower : Observation := .unknown
  acceptedByLender : Observation := .unknown
  acceptedAsSecurity : Evidence := .unknown
  issuePrecedesReceiptAtSharedTick : Evidence := .unknown
  requirementOfBill : Observation := .unknown
  issueImplementsTheImposedBillLiability : Evidence := .unknown
  legacy : Assessment LegacyApplication := .unknown
  deriving Repr

def InstrumentCase.scope (i : InstrumentCase) (f : ConsumerLoanScope.Facts) (source : String) : Guard :=
  let c := f.context
  c.sameLoan i.loan source "Wechsel- oder Scheckvorgang" (.all [
    governingLoan f i.legacy,
    .check "Urkunde und Beteiligte des konkret beurteilten Darlehens sind bezeichnet"
      (!i.instrument.isEmpty && i.borrower == c.reference.borrower && i.lender == c.reference.lender),
    premise source "Die geprüfte Wechsel- oder Scheckbegebung betrifft gerade die Forderungen aus diesem Verbraucherdarlehen"
      i.liabilityForLoanClaims])

def InstrumentCase.billObligationForbidden (i : InstrumentCase) (f : ConsumerLoanScope.Facts) : Guard := .all [
  i.scope f billSource,
  premise billSource "Die konkret bezeichnete Verpflichtung betrifft eine Wechselverbindlichkeit"
    i.kind.billEvidence,
  i.requirementOfBill.seen f.context.asOf "Tatsächlich bezeichneter Vorgang einer Verpflichtung zur Wechselbegebung" [billSource],
  premise billSource "Der Vorgang will den Darlehensnehmer in Bezug auf die Darlehensforderung zur Wechselbegebung verpflichten"
    i.attributableBillObligationImposed]

def InstrumentCase.chequeAcceptanceForbidden (i : InstrumentCase) (f : ConsumerLoanScope.Facts) : Guard := .all [
  i.scope f chequeSource,
  premise chequeSource "Die konkret bezeichnete Urkunde ist rechtlich ein Scheck" i.kind.chequeEvidence,
  i.acceptedByLender.seen f.context.asOf "Der Darlehensgeber hat die Urkunde tatsächlich entgegengenommen" [chequeSource],
  premise chequeSource "Der Scheck wurde zur Sicherung der konkret geprüften Darlehensforderung entgegengenommen"
    i.acceptedAsSecurity]

def InstrumentCase.prohibitedIssue (i : InstrumentCase) (f : ConsumerLoanScope.Facts) : Guard := .all [
  i.scope f surrenderSource,
  i.issuedByBorrower.seen f.context.asOf "Tatsächliche Begebung der bezeichneten Urkunde durch den Darlehensnehmer" [surrenderSource],
  .any [.all [i.billObligationForbidden f,
      premise billSource "Die tatsächlich begebene Urkunde ist rechtlich genau der unzulässig verlangten Wechselverbindlichkeit zugeordnet"
        i.issueImplementsTheImposedBillLiability,
      match i.requirementOfBill.when?, i.issuedByBorrower.when? with
      | some requirement, some issued =>
        .check "Die unzulässige Bestimmung liegt bei oder vor der konkreten Wechselbegebung" (requirement.noLaterThan issued)
      | _, _ => premise billSource "Zeitlicher Zusammenhang von Verpflichtungsversuch und Begebung ist offen" .unknown],
    .all [i.chequeAcceptanceForbidden f, match i.issuedByBorrower.when?, i.acceptedByLender.when? with
      | some issued, some accepted =>
        if issued.tick? == accepted.tick? then premise chequeSource
          "Bei gleicher Zeitmarke sind Begebung und Entgegennahme rechtlich passend zugeordnet" i.issuePrecedesReceiptAtSharedTick
        else .check "Entgegennahme folgt auf die konkret bezeugte Begebung" (issued.noLaterThan accepted)
      | _, _ => premise chequeSource "Maßgebliche Reihenfolge von Scheckbegebung und Entgegennahme ist offen" .unknown]]]

structure InstrumentDamage where
  loan : LoanRef
  instrument : String
  borrower : String
  harm : Observation
  lossFromThisIssue : Evidence := .unknown
  deriving Repr

def InstrumentDamage.compensable (d : InstrumentDamage) (i : InstrumentCase) (f : ConsumerLoanScope.Facts) : Guard := .all [
  i.prohibitedIssue f,
  .check "Schadensakte betrifft dieselbe Begebung, denselben Darlehensnehmer und das konkrete Darlehen"
    (d.loan == i.loan && d.instrument == i.instrument && d.borrower == i.borrower),
  d.harm.seen f.context.asOf "Entstehung des konkreten Schadens" [damageSource],
  match i.issuedByBorrower.when?, d.harm.when? with
  | some issue, some damage => .check "Der zugeordnete Schaden entsteht bei oder nach der konkreten Begebung" (issue.noLaterThan damage)
  | _, _ => premise damageSource "Zeitlicher Zusammenhang von Schaden und Begebung ist offen" .unknown,
  premise damageSource "Der bezeugte Schaden des Darlehensnehmers entstand aus genau dieser unzulässigen Begebung"
    d.lossFromThisIssue]

private def finding (id text : String) (c : ConsumerLoanScope.Context) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, c.subject, text, guard, if guard.established then time else none⟩

def Waiver.rules (f : ConsumerLoanScope.Facts) (w : Waiver) : List (Branch String) :=
  [finding "waiver-of-assignment-defenses-ineffective"
    "Der in diesem Vertragsteil vereinbarte Verzicht auf die nach § 404 übertragbaren Einwendungen ist unwirksam."
    f.context [defenseSource] (w.ineffectiveDefenseTerm f) (w.legalAgreement.when?.bind Moment.tick?),
   finding "waiver-of-assignment-setoff-ineffective"
    "Der in diesem Vertragsteil vereinbarte Verzicht auf die Aufrechnung gegenüber dem Abtretungsgläubiger nach § 406 ist unwirksam."
    f.context [setOffSource] (w.ineffectiveOffsetTerm f) (w.legalAgreement.when?.bind Moment.tick?)]

def Reporting.rules (f : Reporting) : List (Branch String) :=
  let c := f.loan.context
  let linkedEnd := match f.service with | .recorded s => s.cessation.when?.bind Moment.tick? | _ => none
  let notifiedAt (r : Assessment ChangeNotice) :=
    match r with | .recorded n => n.delivered.when?.bind Moment.tick? | _ => none
  [finding "previous-lender-must-promptly-inform-about-transfer"
    "Der bisherige Darlehensgeber ist zur unverzüglichen Unterrichtung über den Wechsel und über die gesetzlich bezeichneten Kontaktdaten verpflichtet."
    c [transferSource, identitySource] f.initialDuty (some f.change.event.time),
   finding "initial-notice-actually-delivered-with-required-contact-details"
    "Die unverzügliche und vollständig zugeordnete erste Unterrichtung durch den bisherigen Darlehensgeber ist tatsächlich belegt."
    c [transferSource, identitySource] f.initiallyComplied (notifiedAt f.normalNotice),
   finding "initial-notice-exempt-on-assignment-with-sole-servicing"
    "Bei genau dieser Abtretung entfällt die ursprüngliche Unterrichtungspflicht wegen der bezeugten alleinigen Fortsetzung des Auftretens des bisherigen Darlehensgebers."
    c [exemptionSource] f.exemptInitially (some f.change.event.time),
   finding "previous-lender-must-promptly-notify-after-exception-lapses"
    "Nach Wegfall der Voraussetzungen der Ausnahme muss die Unterrichtung für genau diese Abtretung unverzüglich nachgeholt werden."
    c [laterNoticeSource, identitySource] f.endedExemption linkedEnd,
   finding "substitute-notice-actually-completed-after-exemption"
    "Die rechtlich unverzügliche, vollständige und tatsächlich zugegangene Unterrichtung bei Wegfall der Ausnahme ist belegt."
    c [laterNoticeSource, identitySource] f.laterComplied (notifiedAt f.deferredNotice)]

def InstrumentCase.rules (f : ConsumerLoanScope.Facts) (i : InstrumentCase)
    (damage : Option InstrumentDamage := none) : List (Branch String) :=
  let c := f.context
  [finding "obligation-to-incur-bill-liability-forbidden"
    "Der Darlehensnehmer darf für Ansprüche aus diesem Verbraucherdarlehen nicht zur bezeichneten Wechselverbindlichkeit verpflichtet werden."
    c [billSource] (i.billObligationForbidden f) (i.requirementOfBill.when?.bind Moment.tick?),
   finding "lender-acceptance-of-cheque-as-security-forbidden"
    "Das konkret bezeugte Entgegennehmen des Schecks zur Sicherung der Darlehensansprüche ist dem Darlehensgeber untersagt."
    c [chequeSource] (i.chequeAcceptanceForbidden f) (i.acceptedByLender.when?.bind Moment.tick?),
   finding "borrower-may-demand-surrender-of-prohibited-instrument"
    "Der Darlehensnehmer kann jederzeit die Herausgabe der unter Verstoß gegen die Vorschrift begebenen Urkunde verlangen."
    c [surrenderSource] (i.prohibitedIssue f) c.evaluationMark,
   finding "lender-liable-for-damage-caused-by-instrument-issue"
    "Der Darlehensgeber haftet für den konkret durch die unzulässige Begebung verursachten Schaden des Darlehensnehmers."
    c [damageSource] (match damage with
       | some d => d.compensable i f
       | none => premise damageSource "Tatsächlicher und auf die konkrete Begebung zurückgehender Schaden ist offen" .unknown)
      (damage.bind (fun d => d.harm.when?.bind Moment.tick?))]

namespace Examples

private def dated (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month day, 0⟩
private def tick (t : Moment) : Tick := t.tick?.getD 0
private def seen (label : String) (t : Moment) : Occurrence := ⟨label, tick t, .yes⟩
private def ref : LoanRef := ⟨"Verbraucherdarlehen V", "Bank Alt", "Selma"⟩
private def conclusion := dated 11 24
private def effective := dated 12 1
private def evaluation := dated 12 20
private def absent : PerformanceBreach.Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !(g.established false)

private def ctx : ConsumerLoanScope.Context :=
  ⟨ref, conclusion, evaluation, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def loan : ConsumerLoanScope.Facts := ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, .absent .yes, absent, .absent .yes⟩

private def agreed : Waiver := ⟨ref, "Klausel W", "Selma", "Bank Alt", .occurred conclusion, .yes, .yes, .yes, .unknown⟩
private def earlierConclusion := dated 11 19
private def earlierLoan : ConsumerLoanScope.Facts := { loan with context := {ctx with atTime := earlierConclusion} }
private def legacy : LegacyApplication := ⟨ref, earlierConclusion, .yes, .yes, .yes⟩
private def legacyWaiver : Waiver := { agreed with legacy := .recorded legacy }

private def claim : ClaimReleaseAndAssignment.PartRef := ⟨⟨"Forderung F1", ref.loan, ref.borrower, ref.lender⟩, .whole⟩
private def frame : ClaimReleaseAndAssignment.ClaimFrame := ⟨claim, tick evaluation, .yes, .yes⟩
private def deed : ClaimReleaseAndAssignment.Agreement :=
  ⟨"Abtretung A", ref.lender, "Bank Neu", claim, seen "Tatsächlich abgeschlossener Abtretungsvertrag" effective, .yes, .yes⟩
private def assignment : ClaimReleaseAndAssignment.Assignment :=
  ⟨frame, deed, ⟨claim, ref.lender, tick effective, .yes⟩, .existing (seen "Forderung entstanden" conclusion) .yes, .none .yes,
    some ⟨claim, "Bank Neu", ref.lender, tick effective, .no⟩, .ruledOut .yes, absent, absent, .unknown,
    some ⟨claim, deed.id, tick effective, .ordinaryProperty, .yes⟩⟩

private def realTransfer : Transfer := .contract assignment (seen "Wirksame Abtretung" effective)
private def change : Change := ⟨ref, .assigned realTransfer, .yes⟩
private def otherChange : Change := ⟨ref, .otherLenderChange
  ⟨"Lenderwechsels B", ref.lender, "Bank Neu", seen "Lenderwechsel zum Prüfstand" effective, .yes⟩, .yes⟩
private def report : Reporting := ⟨loan, change, .absent .yes, .absent .yes, .absent .yes, .unknown⟩
private def reportWithLaterConclusion (establishedTime : Evidence) : Reporting :=
  let later := { ctx with atTime := dated 12 5, relevantTimeEstablished := establishedTime }
  { report with change := otherChange, loan := { loan with context := later } }
private def servicing : ExclusiveServicing := ⟨ref, change.event.id, ref.lender, "Bank Neu",
  seen "Vereinbarung alleinigen Auftretens bei Abtretung" (dated 11 29), .yes, .yes, .absent, .no⟩
private def ended : ExclusiveServicing :=
  { servicing with cessation := .occurred (dated 12 8), legalLossOfTheRequirements := .yes }
private def informed : ChangeNotice := ⟨ref, change.event.id, ref.lender, ref.borrower, "Bank Neu",
  .occurred (dated 12 2), .yes, .yes, .yes, .yes, .yes, .yes, .unknown⟩
private def reportedInitially := { report with normalNotice := .recorded informed }
private def reportedLater : Reporting :=
  { report with service := .recorded ended, deferredNotice := .recorded { informed with delivered := .occurred (dated 12 9) } }

private def bill : InstrumentCase := ⟨ref, "Wechsel W", .bill, "Selma", "Bank Alt", .yes, .yes,
  .occurred (dated 12 6), .absent, .no, .unknown, .occurred (dated 12 3), .yes, .unknown⟩
private def cheque : InstrumentCase := ⟨ref, "Scheck S", .cheque, "Selma", "Bank Alt", .yes, .no,
  .occurred (dated 12 6), .occurred (dated 12 7), .yes, .unknown, .absent, .no, .unknown⟩
private def harm : InstrumentDamage := ⟨ref, cheque.instrument, "Selma", .occurred (dated 12 10), .yes⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem statutoryWaiversAreSeparateWithoutAnActualAssignmentInTheCase :
  (agreed.ineffectiveDefenseTerm loan).established ∧ (agreed.ineffectiveOffsetTerm loan).established ∧
  (({ agreed with waivesSetOffAgainstAssigneeUnder406 := .no }).ineffectiveDefenseTerm loan).established ∧
  (({ agreed with waivesSetOffAgainstAssigneeUnder406 := .no }).ineffectiveOffsetTerm loan).established false ∧
  unresolved (({ agreed with loan := { ref with loan := "Fremder Kredit" } }).ineffectiveDefenseTerm loan) := by decide

theorem transitionAllowsOnlyAnEstablishedInScopeLegacyLoan :
  (legacyWaiver.ineffectiveDefenseTerm earlierLoan).established ∧
  (({ legacyWaiver with legacy := .recorded { legacy with unbefristet := .no } }).ineffectiveDefenseTerm earlierLoan).established false ∧
  unresolved (({ legacyWaiver with legacy := .recorded { legacy with unbefristet := .unknown } }).ineffectiveDefenseTerm earlierLoan) ∧
  unresolved (({ legacyWaiver with legacy := .recorded { legacy with appliesToTheExaminedLegalQuestion := .unknown } }).ineffectiveDefenseTerm earlierLoan) ∧
  unresolved (({ legacyWaiver with legacy := .recorded { legacy with concluded := dated 11 18 } }).ineffectiveDefenseTerm earlierLoan) := by decide

theorem priorLenderAndAllApplicableContactDetailsAreNeededForCompliance :
  report.initialDuty.established ∧ reportedInitially.initiallyComplied.established ∧
  ({ reportedInitially with normalNotice := .recorded { informed with issuedOnBehalfOf := "Bank Neu" } }).initiallyComplied.established false ∧
  ({ reportedInitially with normalNotice := .recorded { informed with article246bContactChannels := .no } }).initiallyComplied.established false ∧
  unresolved ({ reportedInitially with normalNotice := .recorded { informed with article246bRegisterIfApplicable := .unknown } }).initiallyComplied ∧
  ({ reportedInitially with normalNotice := .recorded { informed with promptForThisTrigger := .no } }).initiallyComplied.established false ∧
  unresolved ({ report with service := .unknown }).initialDuty := by decide

theorem tentativeChronologyCannotRefuteTheNoticeDuty :
  unresolved (reportWithLaterConclusion .unknown).initialDuty ∧
  (Guard.gaps (reportWithLaterConclusion .disputed).initialDuty).any
    (fun (p : Premise) => p.evidence == Evidence.disputed) ∧
  (reportWithLaterConclusion .yes).initialDuty.established false := by decide

theorem onlyActualAssignmentAllowsExemptionAndItsLossHasANewTrigger :
  ({ report with service := .recorded servicing }).exemptInitially.established ∧
  ({ report with service := .recorded servicing }).initialDuty.established false ∧
  ({ report with change := otherChange, service := .recorded { servicing with change := otherChange.event.id } }).initialDuty.established ∧
  reportedLater.endedExemption.established ∧ reportedLater.laterComplied.established ∧
  ({ reportedLater with deferredNotice := .recorded informed }).laterComplied.established false ∧
  unresolved ({ report with service := .recorded { servicing with change := "Fremde Abtretung" } }).exemptInitially := by decide

theorem issuedBillNeedsImpermissibleRequirementWhileChequeNeedsSecurityAcceptance :
  (bill.billObligationForbidden loan).established ∧ (bill.prohibitedIssue loan).established ∧
  (({ bill with issuedByBorrower := .absent }).billObligationForbidden loan).established ∧
  (({ bill with issuedByBorrower := .absent }).prohibitedIssue loan).established false ∧
  (({ bill with requirementOfBill := .occurred (dated 12 9) }).prohibitedIssue loan).established false ∧
  (({ bill with attributableBillObligationImposed := .no }).prohibitedIssue loan).established false ∧
  (cheque.chequeAcceptanceForbidden loan).established ∧ (cheque.prohibitedIssue loan).established ∧
  (({ cheque with acceptedAsSecurity := .no }).prohibitedIssue loan).established false := by decide

theorem actualDamageIsAnIndependentCausallyBoundConsequence :
  (harm.compensable cheque loan).established ∧
  (({ harm with lossFromThisIssue := .no }).compensable cheque loan).established false ∧
  (({ harm with harm := .occurred (dated 12 2) }).compensable cheque loan).established false ∧
  (({ harm with instrument := "Fremde Urkunde" }).compensable cheque loan).established false ∧
  unresolved (({ harm with lossFromThisIssue := .unknown }).compensable cheque loan) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"clp-" ++ id, description, rules, ctx.evaluationMark, [], []⟩

def cases : List PackageCase := [
  demo "waiver-of-both-statutory-protections" "Der Darlehensnehmer vereinbart für genau dieses Darlehen eine Klausel, die sowohl Einwendungen nach § 404 als auch Aufrechnung nach § 406 ausschließt."
    (agreed.rules loan),
  demo "only-waiver-of-defenses" "Die konkrete Klausel betrifft nur Einwendungen. Eine vertraglich bezeugte Aufrechnungssperre liegt ausdrücklich nicht vor."
    ({ agreed with waivesSetOffAgainstAssigneeUnder406 := .no }.rules loan),
  demo "existing-indefinite-general-loan" "Der unbefristete Allgemein-Verbraucherdarlehensvertrag vom 19. November fällt nach bezeugter Übergangsprüfung für die spätere Klausel unter § 496."
    (legacyWaiver.rules earlierLoan),
  demo "existing-fixed-general-loan" "Der Allgemein-Verbraucherdarlehensvertrag vom 19. November hatte ausdrücklich eine Befristung. Die Neufassung wird über diesen Übergangstatbestand nicht angewandt."
    ({ legacyWaiver with legacy := .recorded { legacy with unbefristet := .no } }.rules earlierLoan),
  demo "legacy-duration-unknown" "Für die Beurteilung der Neufassung im Altvertrag fehlt der Nachweis, dass dieser unbefristet war."
    ({ legacyWaiver with legacy := .recorded { legacy with unbefristet := .unknown } }.rules earlierLoan),
  demo "assignment-requires-previous-lenders-notice" "Eine Forderung aus dem Verbraucherdarlehen ist tatsächlich an die neue Gläubigerin abgetreten. Es gibt keine einschlägige Weiterbetreuungsvereinbarung."
    report.rules,
  demo "fully-informed-after-assignment" "Die bisherige Darlehensgeberin unterrichtet Selma unverzüglich über den genau bezeichneten Wechsel und alle rechtlich einschlägigen Kontaktangaben der neuen Gläubigerin."
    reportedInitially.rules,
  demo "sender-only-new-lender" "Die inhaltlich vollständige Mitteilung stammt rechtlich allein von der neuen Gläubigerin."
    ({ reportedInitially with normalNotice := .recorded { informed with issuedOnBehalfOf := "Bank Neu" } }.rules),
  demo "missing-new-creditor-contact-channels" "Der sonst vollständigen Nachricht fehlen die rechtlich einschlägigen Angaben zu den Kontaktmöglichkeiten."
    ({ reportedInitially with normalNotice := .recorded { informed with article246bContactChannels := .no } }.rules),
  demo "register-disclosure-unknown" "Die von der bisherigen Gläubigerin übermittelte Nachricht benennt den Wechsel. Ob die einschlägige Registerinformation vollständig ist, bleibt offen."
    ({ reportedInitially with normalNotice := .recorded { informed with article246bRegisterIfApplicable := .unknown } }.rules),
  demo "assignment-exception-initially-applies" "Bei der Abtretung vereinbaren die beteiligten Gläubiger wirksam, dass im Verhältnis zur Darlehensnehmerin weiterhin allein die bisherige Darlehensgeberin auftritt."
    ({ report with service := .recorded servicing }.rules),
  demo "exception-file-refers-to-another-assignment" "Die Vereinbarung über die weitere Betreuung betrifft eine andere Abtretung. Die Voraussetzungen der Ausnahme für die hier geprüfte Abtretung bleiben offen."
    ({ report with service := .recorded { servicing with change := "Anderer Vertrag" } }.rules),
  demo "other-lender-change-despite-service-agreement" "Rechtlich steht ein Wechsel in der Person des Darlehensgebers auf anderem Weg als durch Abtretung fest. Eine Abrede über weiteres alleiniges Auftreten ist vorhanden."
    ({ report with change := otherChange, service := .recorded { servicing with change := otherChange.event.id } }.rules),
  demo "change-and-uncertain-contract-date" "Der Gläubigerwechsel ist bezeugt. Der nur vorläufig eingetragene Vertragsschluss liegt später und der rechtlich maßgebliche Zeitpunkt bleibt offen."
    ((reportWithLaterConclusion .unknown).rules),
  demo "notice-after-service-exception-ends" "Die Abtretung war zunächst ausgenommen. Ausschließliche Fortführung endet am 8. Dezember, die nachgeholte beachtliche Mitteilung geht unverzüglich am 9. Dezember zu."
    reportedLater.rules,
  demo "notice-before-loss-is-not-later-compliance" "Die Nachricht, die als nachgeholte Unterrichtung vorgelegt wird, liegt noch vor dem tatsächlich bezeugten Wegfall der Ausnahme."
    ({ reportedLater with deferredNotice := .recorded informed }.rules),
  demo "bill-obligation-and-issue" "Der Darlehensnehmer wurde im Zusammenhang mit der Darlehensforderung zur Wechselbegebung verpflichtet und hat den konkret bezeichneten Wechsel tatsächlich begeben."
    (bill.rules loan),
  demo "bill-required-but-not-issued" "Der Darlehensnehmer soll zur Wechselbegebung verpflichtet werden. Eine tatsächliche Wechselbegebung ist ausgeblieben."
    ({ bill with issuedByBorrower := .absent }.rules loan),
  demo "voluntary-bill-not-compelled" "Der ausdrücklich freiwillig begebene Wechsel beruht nach der Fallakte auf keiner Verpflichtung zur Wechselbegebung."
    ({ bill with attributableBillObligationImposed := .no }.rules loan),
  demo "cheque-as-security-and-causal-damage" "Ein Scheck wurde zur Sicherung des Darlehens tatsächlich von der Darlehensgeberin entgegengenommen. Aus genau dieser Begebung entsteht der Darlehensnehmerin ein bezeichnetes Schadensereignis."
    (cheque.rules loan (some harm)),
  demo "cheque-for-payment-not-security" "Der Scheck wurde ausschließlich als Zahlungsmittel und nachweislich nicht zur Sicherung der Darlehensgeberansprüche verwendet."
    ({ cheque with acceptedAsSecurity := .no }.rules loan),
  demo "unrelated-harm" "Der konkret bezeichnete Schaden entstand unabhängig von der tatsächlich erfolgten Begebung."
    (cheque.rules loan (some { harm with lossFromThisIssue := .no }))]

end Examples

def package : Package := ⟨"consumer-loan-debtor-protection", "Einwendungen, Abtretungsanzeige und Wechsel- und Scheckverbot (§ 496 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerLoanDebtorProtection
