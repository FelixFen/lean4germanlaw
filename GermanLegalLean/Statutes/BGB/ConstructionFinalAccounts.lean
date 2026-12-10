import GermanLegalLean.Statutes.BGB.ConstructionMortgageClaim
import GermanLegalLean.Statutes.BGB.WorkRemuneration
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ConstructionFinalAccounts

open AvoidanceGrounds (Moment Observation)
open ConstructionMortgageClaim (ConstructionBasis)
open WorkAcceptance (Acceptance Key Scope)
open WorkContracts (fact gap)
open WorkRemuneration (Acceleration DownstreamPromise Fee Maturity SecurityRequirement)
open ServiceContractDuration (dates earlier)

abbrev acceptanceSource := "bgb.650g.4.1.1.acceptance-or-section-641-two-acceleration"
abbrev invoiceSource := "bgb.650g.4.1.2.verifiable-final-invoice"
abbrev verifySource := "bgb.650g.4.2.clear-and-comprehensible-list-of-rendered-services"
abbrev deemSource := "bgb.650g.4.3.deemed-verifiable-after-thirty-days-without-reasoned-objection"

structure Invoice where
  key : Key
  feeId : String
  id : String
  contractor : String
  customer : String
  received : Observation
  finalInvoiceForThisFee : Evidence := .unknown
  clearlyListsRenderedServices : Evidence := .unknown
  comprehensibleForTheCustomer : Evidence := .unknown
  deriving Repr

def Invoice.linked (i : Invoice) (f : Fee) (s : Scope) : Guard := .all [
  f.bound s invoiceSource,s.bound i.key invoiceSource,
  .check "Schlussrechnung ist derselben Vergütungsforderung und den beteiligten Vertragsparteien zugeordnet"
    (!i.id.isEmpty && i.feeId == f.id && i.contractor == s.context.ref.contractor && i.customer == s.context.ref.customer),
  i.received.seen s.context.asOf "Schlussrechnung wurde dem Besteller erteilt und ging zu" [invoiceSource],
  s.context.onOrAfterConclusion i.received invoiceSource,
  fact invoiceSource "Dieses Dokument ist die rechtlich zugeordnete Schlussrechnung für diese Forderung"
    i.finalInvoiceForThisFee]

def Invoice.verifiable (i : Invoice) (f : Fee) (s : Scope) : Guard := .all [
  i.linked f s,
  fact verifySource "Schlussrechnung enthält eine übersichtliche Aufstellung der erbrachten Leistungen"
    i.clearlyListsRenderedServices,
  fact verifySource "Die Aufstellung ist für den Besteller nachvollziehbar" i.comprehensibleForTheCustomer]

structure InvoiceCalendar where
  invoice : String
  legalPlaceForObjections : String
  appliesSection193 : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def InvoiceCalendar.firstAfterThirtyDays (c : InvoiceCalendar) (i : Invoice) : Option Moment := do
  if c.invoice != i.id then none else
    let received ← i.received.when?
    let purpose ← match c.appliesSection193 with
      | .yes => if c.legalPlaceForObjections.isEmpty then none else some (.declaration (some c.legalPlaceForObjections))
      | .no => some .other
      | _ => none
    match Deadlines.evaluate .statute (.period received.day .event (.days 30) purpose) c.holidays with
    | .calendar result => result.exclusiveBoundary.map (fun date => ⟨date,0⟩)
    | _ => none

structure Objection where
  key : Key
  invoice : String
  id : String
  received : Observation
  legallyRaisedAgainstVerifiability : Evidence := .unknown
  legallyReasoned : Evidence := .unknown
  deriving Repr

def Objection.timely (o : Objection) (i : Invoice) (s : Scope) (boundary : Moment) : Guard :=
  if o.invoice.isEmpty || i.id.isEmpty then
    gap deemSource "Die Rechnungskennung der Einwendung ist festgestellt"
  else if o.invoice != i.id then
    .check s!"Einwendung ist der geprüften Rechnung {i.id} zugeordnet, angegeben ist {o.invoice}" false
  else if o.key != i.key || o.id.isEmpty then
    gap deemSource "Identität und Werkzuordnung der Einwendung zu dieser Rechnung sind festgestellt"
  else .all [
    o.received.seen s.context.asOf "Einwendung des Bestellers ist dem Unternehmer zugegangen" [deemSource],
    dates i.received o.received Moment.noLaterThan deemSource "Einwendung gehört zu der erteilten Schlussrechnung",
    dates o.received (.occurred boundary) earlier deemSource "Einwendung wurde vor der ausschließlichen Fristgrenze erhoben",
    fact deemSource "Einwendung richtet sich gerade gegen die Prüffähigkeit" o.legallyRaisedAgainstVerifiability,
    fact deemSource "Einwendung gegen die Prüffähigkeit ist begründet" o.legallyReasoned]

structure ObjectionHistory where
  invoice : String
  objections : List Objection
  allThroughDeadlineEstablished : Evidence := .unknown
  deriving Repr

def ObjectionHistory.qualifyingObjection (h : ObjectionHistory) (i : Invoice) (s : Scope) (boundary : Moment) : Guard :=
  if h.invoice != i.id then gap deemSource "Einwendungsakte betrifft diese Schlussrechnung"
  else .any (h.objections.map (·.timely i s boundary) ++
    [fact deemSource "Weiterer fristgerechter begründeter Einwand gegen die Prüffähigkeit liegt vor"
      (absentEvidence h.allThroughDeadlineEstablished)])

structure InvoiceReview where
  invoice : Invoice
  calendar : InvoiceCalendar
  objections : ObjectionHistory
  deriving Repr

def InvoiceReview.deemed (x : InvoiceReview) (f : Fee) (s : Scope) : Guard := .all [
  x.invoice.linked f s,
  match x.calendar.firstAfterThirtyDays x.invoice with
  | some endAt => .all [
      .check s!"Der erste Zeitpunkt nach Ablauf der Frist ist erreicht, {endAt.display}"
        (endAt.noLaterThan s.context.asOf),
      .deny (x.objections.qualifyingObjection x.invoice s endAt)]
  | none => if x.calendar.appliesSection193 == .disputed then
      fact deemSource "Anwendung des § 193 auf den konkret maßgeblichen Erklärungsort ist streitig" .disputed
    else gap deemSource "Ablauf der Dreißigtagefrist ist mit zugeordneter Feiertags- und Ortslage bestimmt"]

def InvoiceReview.readiness (x : InvoiceReview) (f : Fee) (s : Scope) : Guard × Option Moment :=
  let direct := x.invoice.verifiable f s
  let fiction := x.deemed f s
  let qualified := Guard.any [direct,fiction]
  let evidenceTime := if direct.established then x.invoice.received.when?
    else if fiction.established then x.calendar.firstAfterThirtyDays x.invoice else none
  (qualified,evidenceTime)

inductive FeeGround where
  | accepted (acceptance : Acceptance)
  | downstream (promise : DownstreamPromise) (acceleration : Acceleration) (security : SecurityRequirement)
  | unknown | disputed
  deriving Repr

def FeeGround.maturity (q : FeeGround) (f : Fee) (s : Scope) : Maturity :=
  match q with
  | .accepted a => f.onAcceptance s a
  | .downstream p a sec => f.accelerated s p a sec
  | .unknown => ⟨f.key,f.id,none,none,gap acceptanceSource "Abnahme oder eigenständiger Grund der Entbehrlichkeit nach § 641 Absatz 2"⟩
  | .disputed => ⟨f.key,f.id,none,none,fact acceptanceSource "Abnahme oder gesetzlicher Fälligkeitsgrund ist streitig" .disputed⟩

def constructionMaturity (b : ConstructionBasis) (q : FeeGround) (x : InvoiceReview) (f : Fee) (s : Scope) : Maturity :=
  let trigger := q.maturity f s
  let invoice := x.readiness f s
  let dueAt := do
    let a ← trigger.payableBy
    let i ← invoice.2
    return if a.noLaterThan i then i else a
  let gate := Guard.all [b.applies s.context,trigger.guard,invoice.1,
    match dueAt with
    | some whenDue => .check s!"Beide Fälligkeitsvoraussetzungen liegen bis {whenDue.display} vor"
        (whenDue.noLaterThan s.context.asOf)
    | none => gap invoiceSource "Zeitlich bestimmte Rechnungsreife und Abnahme oder entsprechender Ersatz sind belegt"]
  ⟨f.key,f.id,if gate.established then dueAt else none, if gate.established then trigger.appliesToFeeCents else none,gate⟩

end GermanLegalLean.BGB.ConstructionFinalAccounts
