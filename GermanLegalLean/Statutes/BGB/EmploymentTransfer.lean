import GermanLegalLean.Statutes.BGB.ServiceContracts
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.EmploymentTransfer

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev successionSource := "bgb.613a.1.1.successor-enters-existing-employment-relations"
abbrev collectiveSource := "bgb.613a.1.2.collective-terms-form-part-of-employment"
abbrev protectedSource := "bgb.613a.1.2.adverse-change-unavailable-before-one-year"
abbrev newNormSource := "bgb.613a.1.3.other-collective-rules-at-new-employer"
abbrev lapseSource := "bgb.613a.1.4.earlier-change-on-expiry-of-former-collective-norm"
abbrev accordSource := "bgb.613a.1.4.earlier-change-by-qualified-tariff-agreement"
abbrev liableSource := "bgb.613a.2.1.former-employer-jointly-liable-for-certain-existing-debts"
abbrev proRataSource := "bgb.613a.2.2.former-employer-proportional-liability"
abbrev dissolvedSource := "bgb.613a.3.1.no-prior-owner-liability-after-dissolution-by-conversion"
abbrev terminationSource := "bgb.613a.4.1.dismissal-because-of-transfer-is-ineffective"
abbrev independentReasonSource := "bgb.613a.4.2.dismissal-on-other-grounds-remains-separately-assessable"
abbrev objectionSource := "bgb.613a.6.1.written-objection-within-one-month-after-qualifying-information"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def missing (source label : String) : Guard := premise source label .unknown
def sameTime (x y : Moment) : Bool := x.noLaterThan y && y.noLaterThan x

def strictlyBefore (x y : Observation) (sameInstantOrder : Evidence) (source label : String) : Guard :=
  match x,y with
  | .occurred a,.occurred b =>
    if sameTime a b then premise source (label ++ " bei gleicher Zeitmarke") sameInstantOrder
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise source (label ++ " ist streitig") .disputed
  | .absent, _ | _, .absent => .bottom
  | _, _ => missing source label

structure TransferRef where
  id : String
  undertaking : String
  previous : String
  incoming : String
  deriving Repr, BEq

inductive TransferredUnit where
  | undertaking | part | other | unknown | disputed
  deriving Repr

structure Transfer where
  ref : TransferRef
  asOf : Moment
  effective : Observation
  transferredUnit : TransferredUnit := .unknown
  differentHolderAcquiresThisUnitByLegalTransaction : Evidence := .unknown
  pinnedProvisionApplies : Evidence := .unknown
  deriving Repr

def Transfer.qualified (t : Transfer) (source : String) : Guard := .all [
  .check "Vorheriger und neuer Inhaber, Betrieb oder Betriebsteil und Übergangsvorgang sind bezeichnet"
    (!t.ref.id.isEmpty && !t.ref.undertaking.isEmpty && !t.ref.previous.isEmpty && !t.ref.incoming.isEmpty && t.ref.previous != t.ref.incoming),
  t.effective.seen t.asOf "Der bezeichnete rechtsgeschäftliche Übergang hat stattgefunden" [source],
  premise source "Genau diese Einheit ist als Betrieb oder Betriebsteil eingeordnet"
    (match t.transferredUnit with | .undertaking | .part => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
  premise source "Rechtsgeschäftlicher Übergang auf diesen neuen Inhaber ist für genau diese Einheit festgestellt"
    t.differentHolderAcquiresThisUnitByLegalTransaction,
  premise source "Die gepinnte Vorschrift gilt für diesen Betriebsvorgang" t.pinnedProvisionApplies]

structure Attachment where
  transfer : TransferRef
  contract : ServiceRef
  inspectedAt : Moment
  legallyAnEmploymentRelationship : Evidence := .unknown
  existedAtTransfer : Evidence := .unknown
  assignedToTheTransferredUnit : Evidence := .unknown
  deriving Repr

def Attachment.qualifies (a : Attachment) (t : Transfer) (source : String) : Guard :=
  if a.transfer != t.ref || a.contract.recipient != t.ref.previous || a.contract.provider.isEmpty || a.contract.agreement.isEmpty then
    missing source "Arbeitsverhältnis dieser Person zum bisherigen Inhaber in genau der übergehenden Einheit"
  else .all [
    (match t.effective.when? with
     | some whenAt => if sameTime whenAt a.inspectedAt then .top else missing source "Arbeitsverhältnis zum rechtlich maßgeblichen Zeitpunkt des Übergangs"
     | none => missing source "Zuordnung des Arbeitsverhältnisses zum Zeitpunkt des Übergangs"),
    premise source "Der Vertrag ist rechtlich ein Arbeitsverhältnis" a.legallyAnEmploymentRelationship,
    premise source "Das Arbeitsverhältnis besteht im Zeitpunkt des Übergangs" a.existedAtTransfer,
    premise source "Das Arbeitsverhältnis gehört zu genau der übergehenden Einheit" a.assignedToTheTransferredUnit]

structure AssessedObjection where
  transfer : TransferRef
  employment : ServiceRef
  assessedAt : Moment
  effectiveObjectionToThisSuccession : Evidence := .unknown
  deriving Repr

inductive ObjectionReview where
  | documented (decision : AssessedObjection)
  | unknown | disputed
  deriving Repr

def ObjectionReview.preventsSuccession (o : ObjectionReview) (t : Transfer) (a : Attachment) : Guard :=
  match o with
  | .documented d =>
    if d.transfer == t.ref && d.employment == a.contract && sameTime d.assessedAt t.asOf then
      premise objectionSource "Für diesen Übergang und Zeitpunkt ist ein wirksamer Widerspruch gegen den Eintritt festgestellt"
        d.effectiveObjectionToThisSuccession
    else missing objectionSource "Zeitlich und sachlich zugeordnete Prüfung eines wirksamen Widerspruchs"
  | .unknown => missing objectionSource "Rechtlicher Befund zu einem für diesen Übergang wirksamen Widerspruch"
  | .disputed => premise objectionSource "Wirksamer Widerspruch gegen den Eintritt ist streitig" .disputed

structure Review where
  transfer : Transfer
  employee : Attachment
  objection : ObjectionReview := .unknown
  deriving Repr

def Review.successionBasis (r : Review) : Guard := .all [r.transfer.qualified successionSource,
  r.employee.qualifies r.transfer successionSource]

def Review.succeeds (r : Review) : Guard :=
  .all [r.successionBasis,.deny (r.objection.preventsSuccession r.transfer r.employee)]

def Review.inCase (r : Review) (t : TransferRef) (e : ServiceRef) (source : String) (condition : Guard) : Guard :=
  if t == r.transfer.ref && e == r.employee.contract then .all [r.succeeds,condition]
  else missing source "Der Befund betrifft denselben Übergang und dasselbe Arbeitsverhältnis"

structure YearWindow where
  transfer : TransferRef
  anchor : Moment
  calendarStart : Deadlines.StartBasis
  assessmentOfStartIsLegallyEstablished : Evidence := .unknown
  deriving Repr

def YearWindow.exclusiveBoundary (w : YearWindow) (r : Review) : Option Moment := do
  let start ← r.transfer.effective.when?
  if w.transfer != r.transfer.ref || !sameTime w.anchor start ||
      w.assessmentOfStartIsLegallyEstablished != .yes ||
      (w.calendarStart == .dayStart && start.second.val != 0) then none else do
    let last ← (Deadlines.periodEnd start.day w.calendarStart (.years 1)).toOption
    return ⟨last.lastDay.addDays 1,0⟩

def YearWindow.beforeExpiry (w : YearWindow) (r : Review) (t : Observation) (src : String) : Guard :=
  match w.exclusiveBoundary r, t.when? with
  | some boundary,some time => .check s!"Der Zeitpunkt liegt vor der ausschließlichen Grenze {boundary.display}"
      (!boundary.noLaterThan time)
  | _,_ => missing src "Kalenderrechtlich bestimmter Jahresablauf seit dem konkreten Betriebsübergang"

inductive CollectiveKind where
  | tariffAgreement | worksAgreement
  deriving Repr, BEq

structure CollectiveNorm where
  id : String
  kind : CollectiveKind
  legalEffectForTheIdentifiedTerm : Evidence := .unknown
  deriving Repr

structure CollectiveTerm where
  transfer : TransferRef
  employment : ServiceRef
  subject : String
  prior : CollectiveNorm
  distinguishedRightsOrDuties : Evidence := .unknown
  deriving Repr

def CollectiveTerm.scope (c : CollectiveTerm) (r : Review) : Guard := r.inCase c.transfer c.employment collectiveSource
  (.all [.check "Betroffenes Recht oder Pflicht und sein früherer Tarifvertrag oder seine Betriebsvereinbarung sind bezeichnet"
      (!c.subject.isEmpty && !c.prior.id.isEmpty),
    premise collectiveSource "Der konkret bezeichnete Tarif- oder Betriebsvertrag regelt dieses Recht bei Übergang"
      c.prior.legalEffectForTheIdentifiedTerm,
    premise collectiveSource "Die zuvor geltenden Rechte oder Pflichten sind diesem Arbeitsverhältnis zugeordnet"
      c.distinguishedRightsOrDuties])

structure LaterCollectiveRule where
  transfer : TransferRef
  employment : ServiceRef
  subject : String
  rule : CollectiveNorm
  governsWithNewHolderAtTheLegalTime : Evidence := .unknown
  deriving Repr

inductive CurrentNormReview where
  | otherAtIncoming (rule : LaterCollectiveRule)
  | noneApplies (negativelyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def CurrentNormReview.exempts (review : CurrentNormReview) (c : CollectiveTerm) (r : Review) : Guard :=
  match review with
  | .otherAtIncoming x =>
    if x.transfer != c.transfer || x.employment != c.employment || x.subject != c.subject || x.rule.id.isEmpty then
      missing newNormSource "Andere Regelung bei diesem neuen Inhaber über dasselbe Recht"
    else .all [c.scope r,
      .check "Es ist eine andere kollektivrechtliche Regelung festgestellt" (x.rule.id != c.prior.id || x.rule.kind != c.prior.kind),
      premise newNormSource "Die andere Regelung erfasst bei dem neuen Inhaber genau diese Rechte und Pflichten"
        x.rule.legalEffectForTheIdentifiedTerm,
      premise newNormSource "Die andere kollektivrechtliche Regelung gilt zum maßgeblichen Zeitpunkt beim neuen Inhaber"
        x.governsWithNewHolderAtTheLegalTime]
  | .noneApplies .yes => .bottom
  | .noneApplies .disputed | .disputed => premise newNormSource "Andere kollektivrechtliche Regelung beim neuen Inhaber ist streitig" .disputed
  | _ => missing newNormSource "Ob eine andere einschlägige Kollektivregel beim neuen Inhaber gilt"

def CollectiveTerm.incorporated (c : CollectiveTerm) (r : Review) (later : CurrentNormReview) : Guard :=
  .all [c.scope r,.deny (later.exempts c r)]

structure Change where
  transfer : TransferRef
  employment : ServiceRef
  subject : String
  action : Observation
  followsTransferAtCommonTime : Evidence := .unknown
  adverselyChangesThisTerm : Evidence := .unknown
  previousCollectiveRuleStillApplies : Evidence := .unknown
  noMutualTariffCoverage : Evidence := .unknown
  agreedOtherTariffCoversTheCase : Evidence := .unknown
  partiesAgreedToApplyThatTariff : Evidence := .unknown
  deriving Repr

def Change.scope (change : Change) (c : CollectiveTerm) (r : Review) (source : String) : Guard :=
  if change.transfer != c.transfer || change.employment != c.employment || change.subject != c.subject then
    missing source "Änderung betrifft dieselbe kollektivrechtliche Position im übergegangenen Arbeitsverhältnis"
  else .all [c.scope r, change.action.seen r.transfer.asOf "Konkrete Änderung der Arbeitsbedingung ist zugeordnet" [source],
    strictlyBefore r.transfer.effective change.action change.followsTransferAtCommonTime source
      "Änderung folgt dem Betriebsübergang"]

def Change.lapse (change : Change) (c : CollectiveTerm) (r : Review) : Guard := .all [change.scope c r lapseSource,
  .deny (premise lapseSource "Gerade der frühere Tarifvertrag oder die Betriebsvereinbarung gilt im Änderungszeitpunkt noch"
    change.previousCollectiveRuleStillApplies)]

def Change.otherTariff (change : Change) (c : CollectiveTerm) (r : Review) : Guard := .all [change.scope c r accordSource,
  premise accordSource "Für den einschlägigen Tarifvertrag fehlt die beiderseitige Tarifgebundenheit"
    change.noMutualTariffCoverage,
  premise accordSource "Der andere Tarifvertrag und sein Geltungsbereich erfassen genau diese Vereinbarung"
    change.agreedOtherTariffCoversTheCase,
  premise accordSource "Neuer Inhaber und Arbeitnehmer haben die Anwendung des konkret einschlägigen anderen Tarifvertrags vereinbart"
    change.partiesAgreedToApplyThatTariff]

def Change.withinProtection (change : Change) (c : CollectiveTerm) (r : Review) (w : YearWindow)
    (later : CurrentNormReview) : Guard := .all [
  change.scope c r protectedSource, c.incorporated r later,
  premise protectedSource "Die Änderung der bezeichneten Bedingung wirkt zum Nachteil dieses Arbeitnehmers"
    change.adverselyChangesThisTerm,
  w.beforeExpiry r change.action protectedSource]

def Change.earlyByLapse (change : Change) (c : CollectiveTerm) (r : Review) (w : YearWindow)
    (later : CurrentNormReview) : Guard := .all [change.withinProtection c r w later, change.lapse c r]

def Change.earlyByTariffAgreement (change : Change) (c : CollectiveTerm) (r : Review) (w : YearWindow)
    (later : CurrentNormReview) : Guard := .all [change.withinProtection c r w later, change.otherTariff c r]

def Change.earlyChangeBar (change : Change) (c : CollectiveTerm) (r : Review) (w : YearWindow)
    (later : CurrentNormReview) : Guard := .all [
  change.withinProtection c r w later, .deny (.any [change.lapse c r, change.otherTariff c r])]

theorem established_early_exception_refutes_bar (change : Change) (c : CollectiveTerm)
    (r : Review) (w : YearWindow) (later : CurrentNormReview) :
    (change.earlyByLapse c r w later).Holds true ∨
      (change.earlyByTariffAgreement c r w later).Holds true →
    (change.earlyChangeBar c r w later).Holds false := by
  intro exception
  rcases exception with lapse | accord
  · exact Or.inr (Or.inl lapse.2)
  · exact Or.inr (Or.inr accord.2)

inductive FormerEntityOutcome where
  | continuing (established : Evidence)
  | extinguishedByTransformation (isLegalEntityOrPersonalCommercialCompany : Evidence) (provenLegalExtinction : Evidence)
  | otherOutcome (notAnExtinctionByCoveredConversion : Evidence)
  | unknown | disputed
  deriving Repr

def FormerEntityOutcome.excludes (f : FormerEntityOutcome) (r : Review) : Guard := .all [r.succeeds,
  match f with
  | .extinguishedByTransformation kind extinguished => .all [
    premise dissolvedSource "Der bisherige Arbeitgeber ist eine juristische Person oder Personenhandelsgesellschaft" kind,
    premise dissolvedSource "Der bezeichnete bisherige Arbeitgeber erlischt durch die nachgewiesene Umwandlung" extinguished]
  | .continuing .yes | .otherOutcome .yes => .bottom
  | .disputed => premise dissolvedSource "Fortbestand oder Erlöschen des bisherigen Rechtsträgers ist streitig" .disputed
  | _ => missing dissolvedSource "Ob der bisherige Rechtsträger durch eine einschlägige Umwandlung erloschen ist"]

structure ExistingDebt where
  transfer : TransferRef
  employment : ServiceRef
  id : String
  incurred : Observation
  dueAt : Datum Moment := .unknown
  incurredBeforeTransferAtCommonTime : Evidence := .unknown
  fellDueAfterTransferAtCommonTime : Evidence := .unknown
  owedFromThisEmploymentAtTransfer : Evidence := .unknown
  amountCents : Datum Nat := .unknown
  deriving Repr

def ExistingDebt.maturity (d : ExistingDebt) : Observation :=
  match d.dueAt with
  | .found date => .occurred date
  | .unknown => .unknown
  | .disputed => .disputed

def ExistingDebt.ordered (d : ExistingDebt) : Guard :=
  match d.incurred.when?,d.dueAt.value? with
  | some arose,some due =>
    if arose.noLaterThan due then .top
    else premise liableSource "Die Fälligkeitsakte datiert diese Verpflichtung vor ihrem festgestellten Entstehen" .disputed
  | _,_ => missing liableSource "Rechtliche Zuordnung von Entstehung und Fälligkeit der Verpflichtung"

def ExistingDebt.joint (d : ExistingDebt) (r : Review) (window : YearWindow) (e : FormerEntityOutcome) : Guard :=
  r.inCase d.transfer d.employment liableSource (.all [
    .check "Die aus diesem Arbeitsverhältnis entstandene Verpflichtung ist identifiziert" !d.id.isEmpty,
    premise liableSource "Verpflichtung gehört zu den im Übergang erfassten arbeitsvertraglichen Ansprüchen"
      d.owedFromThisEmploymentAtTransfer,
    d.incurred.seen r.transfer.asOf "Die Verpflichtung ist rechtlich entstanden" [liableSource],
    d.ordered,
    strictlyBefore d.incurred r.transfer.effective d.incurredBeforeTransferAtCommonTime liableSource
      "Die Verpflichtung entstand vor dem Betriebsübergang",
    window.beforeExpiry r d.maturity liableSource,
    .deny (e.excludes r)])

structure AssessmentPeriod where
  transfer : TransferRef
  employment : ServiceRef
  debtId : String
  startsAt : Moment
  endsAt : Moment
  timeUnitsWithinThisPeriodAreLegallyApplicable : Evidence := .unknown
  deriving Repr

def AssessmentPeriod.elapsedRatio (p : AssessmentPeriod) (d : ExistingDebt) (r : Review) : Option Rat := do
  if p.transfer != d.transfer || p.employment != d.employment || p.debtId != d.id ||
      p.timeUnitsWithinThisPeriodAreLegallyApplicable != .yes then none else do
    let start ← p.startsAt.tick?
    let finish ← p.endsAt.tick?
    let through ← r.transfer.effective.when?.bind Moment.tick?
    if start < finish then some (mkRat (Int.ofNat (min through finish - start)) (finish - start)) else none

def ExistingDebt.proportionalAmount (d : ExistingDebt) (r : Review) (window : YearWindow)
    (e : FormerEntityOutcome) (period : AssessmentPeriod) : Option Rat := do
  if !(d.joint r window e).established || !(strictlyBefore r.transfer.effective d.maturity d.fellDueAfterTransferAtCommonTime
      proRataSource "Fälligkeit fällt erst nach Übergang ein").established then none else do
    let liability ← d.amountCents.value?
    let portion ← period.elapsedRatio d r
    return mkRat (Int.ofNat liability) 1 * portion

structure Dismissal where
  transfer : TransferRef
  employment : ServiceRef
  id : String
  issuer : String
  recipient : String
  declared : Observation
  legallyDismissesThisEmployment : Evidence := .unknown
  becauseOfThisTransfer : Evidence := .unknown
  independentReasonActuallyInvoked : Evidence := .unknown
  deriving Repr

def Dismissal.scope (d : Dismissal) (r : Review) (source : String) : Guard :=
  if d.transfer != r.transfer.ref || d.employment != r.employee.contract || d.id.isEmpty ||
      (d.issuer != r.transfer.ref.previous && d.issuer != r.transfer.ref.incoming) ||
      d.recipient != d.employment.provider then
    missing source "Kündigung dieses Arbeitsverhältnisses durch den bisherigen oder neuen Inhaber"
  else .all [r.transfer.qualified source,
    premise source "Betroffen ist ein rechtlich als Arbeitsverhältnis eingeordneter Vertrag"
      r.employee.legallyAnEmploymentRelationship,
    premise source "Die Arbeitsbeziehung ist der konkret übergehenden Einheit zugeordnet"
      r.employee.assignedToTheTransferredUnit,
    d.declared.seen r.transfer.asOf "Die bezeichnete Kündigungserklärung ist erfolgt" [source],
    premise source "Kündigungserklärung, dazu berufener Arbeitgeber und ihr Bezug zu diesem Arbeitsverhältnis sind festgestellt"
      d.legallyDismissesThisEmployment]

def Dismissal.ineffectiveBecauseOfTransfer (d : Dismissal) (r : Review) : Guard := .all [
  d.scope r terminationSource,
  premise terminationSource "Gerade der Betriebsübergang ist der maßgebliche Kündigungsgrund" d.becauseOfThisTransfer]

def Dismissal.independentGroundRemains (d : Dismissal) (r : Review) : Guard := .all [
  d.scope r independentReasonSource,
  .deny (premise independentReasonSource "Gerade dieser Betriebsübergang ist der maßgebliche Kündigungsgrund" d.becauseOfThisTransfer),
  premise independentReasonSource "Ein eigenständiger Kündigungsgrund ist fallbezogen geltend gemacht" d.independentReasonActuallyInvoked]

end GermanLegalLean.BGB.EmploymentTransfer
