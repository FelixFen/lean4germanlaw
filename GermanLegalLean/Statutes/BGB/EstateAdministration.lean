import GermanLegalLean.Statutes.BGB.EstateLiabilities

namespace GermanLegalLean.BGB.EstateAdministration

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate ProbateCourt AcceptanceState)
open EstateLiabilities (Party Debt Claim HeirBurden Origin AccessToRestriction)

abbrev Measure := EstateLiabilities.Administration.Measure
abbrev CourtEvent := EstateLiabilities.Administration.Event

private def mergerId := "bgb.1976.1.revival-after-merger"
private def offsetAssetId := "bgb.1977.1.1.estate-creditor-against-private-asset"
private def offsetDebtId := "bgb.1977.2.1.personal-creditor-against-estate-asset"
private def agencyId := "bgb.1978.1.1.agency-from-acceptance"
private def affairsId := "bgb.1978.1.2.interim-business-without-mandate"
private def attributionId := "bgb.1978.2.1.claim-attributed-to-estate"
private def reimbursementId := "bgb.1978.3.1.reimbursement-of-expenses"
private def settlementId := "bgb.1979.1.creditors-recognize-settlement-for-estate"
private def petitionId := "bgb.1980.1.1.prompt-insolvency-petition"
private def damageId := "bgb.1980.1.2.damage-from-breach"
private def assessmentId := "bgb.1980.1.3.legacy-and-charge-excluded"
private def ignoranceId := "bgb.1980.2.1.negligent-ignorance"
private def noSummonsId := "bgb.1980.2.2.failure-to-seek-summons"
private def costsSummonsId := "bgb.1980.2.2.disproportionate-summons-costs"
private def heirRequestId := "bgb.1981.1.1.heir-application"
private def creditorRequestId := "bgb.1981.2.1.creditor-application-and-risk"
private def twoYearsId := "bgb.1981.2.2.two-years-after-acceptance"
private def refusalId := "bgb.1982.1.refusal-for-insufficient-assets"
private def publicationId := "bgb.1983.1.publish-administration-order"
private def powersId := "bgb.1984.1.1.heir-loses-estate-powers"
private def insolvencyReferenceId := "bgb.1984.1.2.insolvency-code-cross-reference"
private def claimantId := "bgb.1984.1.3.claim-only-against-administrator"
private def enforcementId := "bgb.1984.2.1.outside-creditors-no-estate-enforcement"
private def separationId := "bgb.1975.1.estate-only-liability"
private def generalLiabilityId := "bgb.2013.1.1.external-unrestricted-bar"
private def specificLiabilityId := "bgb.2013.2.1.external-individual-restriction"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def before (description : String) (earlier later : Option Tick) (refs : List String) : Guard :=
  match earlier, later with
  | some a, some b => if a == b then .fact (description ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{description}: t={a} liegt vor t={b}" (a < b)
  | _, _ => .fact (description ++ ": maßgebliche Zeitpunkte belegt") .unknown refs

/-- Die allgemeinen Beschränkungen des § 2013 Abs. 1 greifen bei nur
    einzelnen unbeschränkt geschützten Gläubigern in diesen Fragen gemäß
    Abs. 2 nicht. Darum wird hier allein der allgemeine Befund verwendet. -/
def applicationAllowedByLiability (access : AccessToRestriction) (refs : List String) : Guard :=
  .deny (.fact "Allgemeine unbeschränkte Haftung im Sinne von § 2013 Abs. 1 ist eingetreten"
    access.generallyUnrestricted (generalLiabilityId :: specificLiabilityId :: refs))

structure Procedure where
  event : CourtEvent
  continuousThroughAssessment : Evidence := .unknown
  deriving Repr

def Procedure.startedBy (p : Procedure) (c : Estate) (t : Tick) : Guard := .all [c.contextAt t,
  .check "Gerichtsbeschluss betrifft den bezeichneten Nachlass" (!p.event.id.isEmpty && p.event.estate == c.estate),
  (match p.event.kind with
   | .administration => .fact "Gericht hat die Nachlassverwaltung zur Befriedigung der Nachlassgläubiger angeordnet"
        p.event.purposeSatisfaction [separationId]
   | .estateInsolvency => .check "Beschluss eröffnet die Insolvenz genau dieses Nachlasses" true
   | _ => .check "Beschluss ordnet Verwaltung an oder eröffnet Nachlassinsolvenz" false),
  c.observe p.event.decreed "Wirksamer gerichtlicher Beschluss ist ergangen" t [separationId],
  .fact "Zuständigkeit und Wirksamkeit des konkreten Beschlusses sind gesondert geprüft"
    p.event.validDecision [separationId]]

def Procedure.inForceAt (p : Procedure) (c : Estate) (t : Tick) : Guard := .all [p.startedBy c t,
  .fact "Gerichtliche Maßnahme besteht am Bewertungszeitpunkt fort" p.event.stillOperativeAtAssessment [separationId],
  .fact "Die Wirkung dieses Beschlusses besteht im abgeprüften Zeitraum ununterbrochen"
    p.continuousThroughAssessment [separationId]]

def Procedure.administrationAt (p : Procedure) (c : Estate) (t : Tick) : Guard := .all [p.inForceAt c t,
  .check "Beschluss betrifft genau die Nachlassverwaltung" (p.event.kind == .administration)]

namespace Confusion

inductive MergerKind where
  | rightAndLiability | rightAndEncumbrance | differentProcess
  deriving BEq, Repr

structure Facts where
  context : Estate
  heir : Party
  procedure : Procedure
  relationship : String
  formerHolder : String
  formerCounterpart : String
  personAfterUnion : String
  kind : MergerKind
  extinction : Observed := {}
  dueToThisSuccession : Evidence := .unknown
  dueToUnion : Evidence := .unknown
  deriving Repr

def Facts.pastExtinction (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [mergerId],
  .check "Dasselbe Rechtsverhältnis, ursprünglich verschiedene Rechtsträger und vereinigende Person sind bezeichnet"
    (!f.relationship.isEmpty && !f.formerHolder.isEmpty && !f.formerCounterpart.isEmpty &&
      f.formerHolder != f.formerCounterpart && f.personAfterUnion == f.heir.heir),
  .check "Erlöschen beruht auf einer Vereinigung von Recht und Verbindlichkeit oder Recht und Belastung"
    (f.kind != .differentProcess),
  f.context.observe f.extinction "Das bezeichnete Rechtsverhältnis ist durch Vereinigung erloschen" f.context.asOf [mergerId],
  .fact "Vereinigung beruht gerade auf diesem Erbfall" f.dueToThisSuccession [mergerId],
  .fact "Gerade die Vereinigung verursachte das frühere Erlöschen" f.dueToUnion [mergerId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "relationship-previously-extinguished" f.relationship
    "Das bisherige Erlöschen dieses Rechtsverhältnisses durch Vereinigung infolge des Erbfalls ist belegt."
    [mergerId] f.pastExtinction f.extinction.time,
   branch "merged-relationship-treated-as-continuing" f.relationship
    "Mit der maßgeblichen Nachlassverwaltung oder Nachlassinsolvenz gilt dieses Rechtsverhältnis als nicht erloschen."
    [mergerId] (.all [f.pastExtinction, f.procedure.inForceAt f.context f.context.asOf,
      before "Erlöschen durch Vereinigung vor dem Beschluss" f.extinction.time f.procedure.event.decreed.time [mergerId]])
    f.procedure.event.decreed.time]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Das historische Erlöschen und die gesetzliche Fortgeltungsfiktion sind eigenständige Befunde. Konkrete Folgen für Besitz, Rang oder Vollstreckung werden gesondert beurteilt."]

end Confusion

namespace Offset

inductive CounterclaimSource where
  | estate | privateAsset | unknown
  deriving BEq, Repr

def CounterclaimSource.inEstate (s : CounterclaimSource) : Guard := match s with
  | .estate => .top
  | .privateAsset => .bottom
  | .unknown => .fact "Gegenforderung gehört zum bezeichneten Nachlass" .unknown [offsetAssetId, offsetDebtId]

structure Facts where
  context : Estate
  heir : Party
  access : AccessToRestriction
  procedure : Procedure
  id : String
  claim : Debt
  counterclaim : String
  counterclaimHeldByHeir : Evidence := .unknown
  counterclaimSource : CounterclaimSource := .unknown
  creditorInEstateRole : Evidence := .unknown
  heirConsented : Evidence := .unknown
  performed : Observed := {}
  otherwiseEffective : Evidence := .unknown
  deriving Repr

def Facts.pastOffset (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [offsetAssetId, offsetDebtId],
  .check "Zwei verschiedene Forderungen, aufrechnender Gläubiger, Erbe und betroffener Nachlass sind genau bezeichnet"
    (!f.id.isEmpty && !f.claim.id.isEmpty && !f.claim.claimant.isEmpty && !f.counterclaim.isEmpty &&
      f.claim.id != f.counterclaim && f.claim.estate == f.context.estate && f.claim.obligor == f.heir.heir),
  .fact "Aufrechnungsforderung bestand im Zeitpunkt der Aufrechnung" f.claim.established [offsetAssetId, offsetDebtId],
  .fact "Die zur Aufrechnung gestellte Gegenforderung stand in diesem Zeitpunkt dem Erben zu"
    f.counterclaimHeldByHeir [offsetAssetId, offsetDebtId],
  f.context.observe f.performed "Aufrechnung der bezeichneten Forderungen ist erfolgt" f.context.asOf [offsetAssetId, offsetDebtId],
  .fact "Aufrechnung ist nach den sonstigen rechtlichen Voraussetzungen wirksam"
    f.otherwiseEffective [offsetAssetId, offsetDebtId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let sources := [offsetAssetId, offsetDebtId]
  let start := f.procedure.event.decreed.time
  let common := Guard.all [f.pastOffset, f.procedure.inForceAt f.context f.context.asOf,
    applicationAllowedByLiability f.access sources,
    before "Aufrechnung vor Verwaltungsanordnung oder Insolvenzeröffnung" f.performed.time start sources]
  let creditor := Guard.fact "Der Aufrechnende ist in der betrachteten Stellung Nachlassgläubiger"
    f.creditorInEstateRole sources
  let estateAsset := f.counterclaimSource.inEstate
  [branch "original-offset-recorded" f.id "Die ursprüngliche Aufrechnung und ihr Zeitpunkt sind belegt."
    sources f.pastOffset f.performed.time,
   branch "estate-creditor-offset-deemed-not-made" f.id
    "Die Aufrechnung des Nachlassgläubigers gegen die nachlassfremde Forderung des Erben gilt mit der gerichtlichen Maßnahme als nicht erfolgt."
    [offsetAssetId] (.all [common, creditor, f.claim.origin.isEstateLiability, .deny estateAsset,
      .deny (.fact "Der Erbe hatte der Aufrechnung zugestimmt" f.heirConsented [offsetAssetId])]) start,
   branch "personal-creditor-offset-deemed-not-made" f.id
    "Die Aufrechnung des Privatgläubigers gegen die Nachlassforderung gilt mit der gerichtlichen Maßnahme als nicht erfolgt."
    [offsetDebtId] (.all [common, .deny creditor, .deny f.claim.origin.isEstateLiability, estateAsset]) start]

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Aufrechnungslage, wirksame Erklärung, Forderungszuordnung und Zustimmung sind gesonderte Rechtsbefunde. Die Fiktion verändert den historischen Vorgang nicht."]

end Offset

namespace PriorManagement

structure Expense where
  id : String
  linkedAct : String
  paid : Observed := {}
  madeForThisBusiness : Evidence := .unknown
  reimbursableAsAgent : Evidence := .unknown
  reimbursableAsManager : Evidence := .unknown
  deriving Repr

structure CreditorClaim where
  id : String
  creditor : String
  linkedAct : String
  dueUnderCorrespondingRules : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  procedure : Procedure
  access : AccessToRestriction
  acceptance : AcceptanceState
  act : String
  business : Observed := {}
  estateBusiness : Evidence := .unknown
  creditorClaim : Option CreditorClaim := none
  expense : Option Expense := none
  deriving Repr

def Facts.past (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [agencyId, affairsId], f.procedure.inForceAt f.context f.context.asOf,
  applicationAllowedByLiability f.access [agencyId, affairsId, reimbursementId],
  .check "Verwaltungsvorgang ist bezeichnet" (!f.act.isEmpty),
  f.context.observe f.business "Der Erbe hat den Verwaltungsvorgang vorgenommen" f.context.asOf [agencyId, affairsId],
  .fact "Der Verwaltungsvorgang betrifft die Geschäftsführung für diesen Nachlass"
    f.estateBusiness [agencyId, affairsId],
  before "Verwaltungsvorgang vor Beginn der gerichtlichen Maßnahme" f.business.time f.procedure.event.decreed.time
    [agencyId, affairsId]]

def Facts.beforeAcceptance (f : Facts) : Guard := .all [f.past,
  match f.business.time with
  | some t => f.acceptance.pending f.context t
  | none => .fact "Zeit der Geschäftsführung im Verhältnis zur Annahme der Erbschaft" .unknown [affairsId]]

def Facts.afterAcceptance (f : Facts) : Guard := .all [f.past,
  match f.business.time with
  | some t => .deny (f.acceptance.pending f.context t)
  | none => .fact "Zeit der Geschäftsführung im Verhältnis zur Annahme der Erbschaft" .unknown [agencyId]]

def Facts.claimFromManagement (f : Facts) (q : CreditorClaim) : Guard := .all [
  .any [f.afterAcceptance, f.beforeAcceptance],
  .check "Anspruch der Nachlassgläubiger gehört genau zu diesem Verwaltungsvorgang"
    (!q.id.isEmpty && !q.creditor.isEmpty && q.linkedAct == f.act),
  .fact "Konkreter Anspruch eines Nachlassgläubigers aus der Verantwortlichkeit nach Absatz 1 ist gesondert geprüft"
    q.dueUnderCorrespondingRules [attributionId, agencyId, affairsId]]

def Facts.expenseForManagement (f : Facts) (e : Expense) : Guard := .all [
  .check "Aufwendung ist bezeichnet und gerade dem geprüften Verwaltungsvorgang zugeordnet"
    (!e.id.isEmpty && e.linkedAct == f.act),
  f.context.observe e.paid "Aufwendung ist dem Erben durch die Nachlassgeschäfte entstanden"
    f.context.asOf [reimbursementId],
  .fact "Aufwendung ist dem Erben bei Ausführung gerade dieses Nachlassgeschäfts entstanden"
    e.madeForThisBusiness [reimbursementId],
  .any [
    .all [f.afterAcceptance, .fact "Erstattungsfähigkeit nach Auftragsrecht belegt"
      e.reimbursableAsAgent [reimbursementId, agencyId]],
    .all [f.beforeAcceptance, .fact "Erstattungsfähigkeit nach Geschäftsführung ohne Auftrag belegt"
      e.reimbursableAsManager [reimbursementId, affairsId]]]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "prior-management-as-agent" f.act
    "Der Erbe ist den Nachlassgläubigern für die bisherige Verwaltung ab Annahme wie ein Beauftragter verantwortlich."
    [agencyId] f.afterAcceptance f.procedure.event.decreed.time,
   branch "prior-management-without-mandate" f.act
    "Auf diese erbschaftliche Geschäftsführung vor Annahme finden die Regeln der Geschäftsführung ohne Auftrag entsprechend Anwendung."
    [affairsId] f.beforeAcceptance f.procedure.event.decreed.time] ++
  f.creditorClaim.elim [] (fun q => [branch "management-claim-attributed-to-estate" q.id
    "Der festgestellte Anspruch des Nachlassgläubigers aus der früheren Verwaltung gilt als zum Nachlass gehörend."
    [attributionId] (f.claimFromManagement q) f.procedure.event.decreed.time]) ++
  f.expense.elim [] (fun e => [branch "reimburse-prior-management-expense" e.id
    "Diese Aufwendung ist dem Erben aus dem Nachlass im nach Auftrag oder Geschäftsführung ohne Auftrag erstattungsfähigen Umfang zu ersetzen."
    [reimbursementId] (f.expenseForManagement e) f.procedure.event.decreed.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Einzelne Pflichten, Anspruchsvoraussetzungen und Aufwendungshöhen nach §§ 662 ff. oder §§ 677 ff. sind gesonderte Rechtsbefunde."]

structure PaymentReview where
  context : Estate
  heir : Party
  procedure : Procedure
  access : AccessToRestriction
  debt : Debt
  corrected : Observed := {}
  legallySettled : Evidence := .unknown
  couldExpectFullCoverAtPayment : Evidence := .unknown
  deriving Repr

def PaymentReview.creditable (f : PaymentReview) : Guard := .all [
  f.context.contextAt f.context.asOf, f.heir.qualified f.context [settlementId],
  f.procedure.inForceAt f.context f.context.asOf, applicationAllowedByLiability f.access [settlementId],
  f.debt.inEstate f.context f.heir,
  f.context.observe f.corrected "Der Erbe hat genau diese Nachlassverbindlichkeit berichtigt" f.context.asOf [settlementId],
  .fact "Berichtigung war im Übrigen wirksam" f.legallySettled [settlementId],
  .fact "Zur Zeit dieser Berichtigung durfte der Erbe nach den Umständen Deckung aller Nachlassverbindlichkeiten annehmen"
    f.couldExpectFullCoverAtPayment [settlementId],
  before "Berichtigung vor Beginn der gerichtlichen Maßnahme" f.corrected.time f.procedure.event.decreed.time [settlementId]]

def PaymentReview.findings (f : PaymentReview) : List (Branch String) :=
  [branch "creditors-recognize-heir-payment-for-estate" f.debt.id
    "Die Nachlassgläubiger müssen diese frühere Berichtigung als für Rechnung des Nachlasses erfolgt gelten lassen."
    [settlementId] f.creditable f.procedure.event.decreed.time]

def PaymentReview.toPackageCase (f : PaymentReview) : PackageCase := packageCase f.context f.findings
  ["Die Einschätzung ist auf den Zeitpunkt der Zahlung und alle Nachlassverbindlichkeiten bezogen. Entsprechende Anwendungsfälle nach §§ 1985 und 1991 bleiben gesondert."]

end PriorManagement
namespace InsolvencyPetition

/-- Bewertung der für § 1980 maßgeblichen Passiva. Der Summenbefund ist
    eine Teilberechnung. Zahlungsunfähigkeit und Überschuldung sind rechtlich
    geprüfte Zustandsbefunde, auch wenn keine bezifferte Liste vorliegt. -/
structure Entry where
  liability : String
  origin : Origin
  value : Nat
  deriving Repr

def Entry.relevantUnder1980 (e : Entry) : Bool := match e.origin with
  | .heirAsSuch .legacy | .heirAsSuch .testamentaryCharge | .personalOfHeir | .unsettled => false
  | _ => true

structure Accounts where
  entries : List Entry
  complete : Evidence := .unknown
  deriving Repr

def Accounts.relevantLiabilities (a : Accounts) : Nat :=
  ((a.entries.filter Entry.relevantUnder1980).map (·.value)).sum

theorem Accounts.total_ignores_legacy_or_charge (a : Accounts) (e : Entry)
    (excluded : e.origin = .heirAsSuch .legacy ∨ e.origin = .heirAsSuch .testamentaryCharge) :
    ({ a with entries := e :: a.entries }).relevantLiabilities = a.relevantLiabilities := by
  cases excluded with
  | inl legacy => simp [relevantLiabilities, Entry.relevantUnder1980, legacy]
  | inr charge => simp [relevantLiabilities, Entry.relevantUnder1980, charge]

theorem Accounts.mandatory_share_increases_total (a : Accounts) (e : Entry)
    (included : e.origin = .heirAsSuch .mandatoryShare) :
    ({ a with entries := e :: a.entries }).relevantLiabilities = e.value + a.relevantLiabilities := by
  simp [relevantLiabilities, Entry.relevantUnder1980, included]

def Accounts.verified (a : Accounts) : Guard := .all [
  .fact "Vollständige rechtsgeprüfte Bewertung der bezeichneten Verbindlichkeiten liegt vor"
    (if a.complete == .yes then .yes else if a.complete == .disputed then .disputed else .unknown) [assessmentId],
  .fact "Jede Position ist rechtlich zugeordnet und nur einmal erfasst"
    (if a.entries.all (fun e => !e.liability.isEmpty && e.origin != .unsettled) &&
      (a.entries.map (·.liability)).eraseDups.length == a.entries.length then .yes else .unknown) [assessmentId]]

structure FinancialState where
  measuredAt : Tick
  illiquid : Evidence := .unknown
  overindebted : Evidence := .unknown
  provedUnderStatutoryBasis : Evidence := .unknown
  accounts : Option Accounts := none
  deriving Repr

def FinancialState.adverseAt (s : FinancialState) (t : Tick) : Guard :=
  if s.measuredAt == t && s.provedUnderStatutoryBasis == .yes then .all [
    .fact "Finanzzustand ist gerade ohne Verbindlichkeiten aus Vermächtnissen und Auflagen rechtsgeprüft"
      .yes [assessmentId],
    .any [.fact "Nachlass ist am maßgeblichen Zeitpunkt zahlungsunfähig" s.illiquid [petitionId],
      .fact "Nachlass ist am maßgeblichen Zeitpunkt überschuldet" s.overindebted [petitionId]]]
  else .fact "Finanzzustand für den richtigen Zeitpunkt auf der gesetzlichen Bewertungsgrundlage"
    (if s.provedUnderStatutoryBasis == .disputed then .disputed else .unknown) [petitionId, assessmentId]

structure Negligence where
  determinedAt : Observed := {}
  unaware : Evidence := .unknown
  ignoranceCausedByNegligence : Evidence := .unknown
  deriving Repr

structure SummonsReview where
  consideredAt : Observed := {}
  reasonForUnknownLiabilities : Evidence := .unknown
  failedToApplyWhenRequired : Evidence := .unknown
  disproportionateCosts : Evidence := .unknown
  unaware : Evidence := .unknown
  omissionCausedIgnorance : Evidence := .unknown
  deriving Repr

def SummonsReview.costs (s : SummonsReview) : Guard := .fact "Kosten des Aufgebots sind gegenüber dem Nachlassbestand unverhältnismäßig groß"
  s.disproportionateCosts [costsSummonsId]

def SummonsReview.issue (s : SummonsReview) (c : Estate) : Guard := .all [
  c.observe s.consideredAt "Zeitpunkt, in dem das erforderliche Aufgebot zu prüfen war, belegt" c.asOf [noSummonsId],
  .fact "Der Erbe hatte Grund, gerade unbekannte Nachlassverbindlichkeiten anzunehmen"
    s.reasonForUnknownLiabilities [noSummonsId]]

def SummonsReview.negligence (s : SummonsReview) (c : Estate) : Guard := .all [s.issue c,
  .fact "Das erforderliche Aufgebot der Nachlassgläubiger wurde nicht beantragt" s.failedToApplyWhenRequired [noSummonsId],
  .deny s.costs]

inductive Route where
  | knowledge | negligence | omittedSummons
  deriving BEq, Repr

def Route.label : Route → String
  | .knowledge => "Kenntnis"
  | .negligence => "fahrlässige Unkenntnis"
  | .omittedSummons => "fahrlässige Unkenntnis aufgrund unterlassenen Aufgebots"

def Route.id : Route → String
  | .knowledge => "knowledge"
  | .negligence => "negligence"
  | .omittedSummons => "omitted-summons"

structure Response where
  route : Route
  anchor : Option Tick := none
  firstLegalTriggerVerified : Evidence := .unknown
  requested : Observed := {}
  properPetition : Evidence := .unknown
  requestedWithoutUndueDelay : Evidence := .unknown
  reasonableTimeElapsed : Evidence := .unknown
  noTimelyPetitionVerified : Evidence := .unknown
  earlierPetitionStillEffective : Evidence := .unknown
  firstMissed : Observed := {}
  deriving Repr

structure Harm where
  claimant : Claim
  loss : String
  suffered : Observed := {}
  causalToFailure : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  access : AccessToRestriction
  financialState : FinancialState
  knowledge : Observed := {}
  negligence : Negligence := {}
  summonsReview : SummonsReview := {}
  response : Option Response := none
  harm : Option Harm := none
  deriving Repr

def Facts.common (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [petitionId], applicationAllowedByLiability f.access [petitionId, ignoranceId, noSummonsId]]

def Facts.cause (f : Facts) (route : Route) : Observed × Guard :=
  let c := f.context
  match route with
  | .knowledge => (f.knowledge, c.observe f.knowledge
      "Der Erbe erlangte von Zahlungsunfähigkeit oder Überschuldung Kenntnis" c.asOf [petitionId])
  | .negligence => (f.negligence.determinedAt, .all [
      c.observe f.negligence.determinedAt "Zeitpunkt der fahrlässigen Unkenntnis ist belegt" c.asOf [ignoranceId],
      .fact "Der Erbe wusste von dem maßgeblichen Nachlasszustand noch nichts" f.negligence.unaware [ignoranceId],
      .fact "Die Unkenntnis beruht auf einer festgestellten Fahrlässigkeit"
        f.negligence.ignoranceCausedByNegligence [ignoranceId]])
  | .omittedSummons => (f.summonsReview.consideredAt, .all [f.summonsReview.negligence c,
      .fact "Der Erbe kannte den maßgeblichen Nachlasszustand noch nicht" f.summonsReview.unaware [ignoranceId, noSummonsId],
      .fact "Die Unkenntnis beruht gerade auf unterlassenem Aufgebot"
        f.summonsReview.omissionCausedIgnorance [ignoranceId, noSummonsId]])

def Facts.duty (f : Facts) (route : Route) : Guard :=
  let (event, established) := f.cause route
  .all [f.common, established,
    match event.time with
    | some t => f.financialState.adverseAt t
    | none => .fact "Zeitpunkt für die Beurteilung des Nachlasszustands ist belegt" .unknown [petitionId]]

def Facts.responseScope (f : Facts) (r : Response) : Guard := .all [f.duty r.route,
  .fact "Der erste rechtlich maßgebliche Pflichtanlass für die Prüfung der Rechtzeitigkeit ist belegt"
    (if r.firstLegalTriggerVerified == .no then .unknown else r.firstLegalTriggerVerified) [petitionId, damageId],
  match (f.cause r.route).1.time, r.anchor with
  | some actual, some asserted => .check "Rechtzeitigkeit oder Unterlassen werden auf den passenden Pflichtanlass bezogen"
      (actual == asserted)
  | _, _ => .fact "Antrag oder Unterlassen auf den belegten Pflichtanlass zeitlich bezogen" .unknown [petitionId, damageId]]

def Facts.filed (f : Facts) (r : Response) : Guard := .all [
  f.context.observe r.requested "Eröffnungsantrag an das zuständige Insolvenzgericht ist gestellt" f.context.asOf [petitionId],
  .fact "Der wirksame Insolvenzantrag für genau diesen Nachlass deckt den geprüften Pflichtanlass"
    r.properPetition [petitionId],
  match r.requested.time, r.anchor with
  | some filed, some anchor => if filed < anchor then
      .fact "Der bereits vorher gestellte Antrag bestand beim Eintritt des geprüften Pflichtanlasses fort"
        r.earlierPetitionStillEffective [petitionId]
    else .top
  | _, _ => .fact "Verhältnis des eingereichten Antrags zum Eintritt des Pflichtanlasses bekannt" .unknown [petitionId]]

def Facts.timely (f : Facts) (r : Response) : Guard := .all [f.responseScope r, f.filed r,
  .fact "Antrag erfolgte nach Rechtsprüfung unverzüglich" r.requestedWithoutUndueDelay [petitionId],
  if r.noTimelyPetitionVerified == .yes || r.noTimelyPetitionVerified == .disputed then
    .fact "Die Belege zum rechtzeitigen Antrag widersprechen sich" .disputed [petitionId, damageId]
  else .top]

def Facts.breach (f : Facts) (r : Response) : Guard := .all [f.responseScope r,
  if (f.filed r).established && r.requestedWithoutUndueDelay == .yes && r.noTimelyPetitionVerified == .yes then
    .fact "Die Belege zum rechtzeitigen Antrag widersprechen sich" .disputed [petitionId, damageId]
  else .any [
    .all [f.filed r, before "Beim Pflichtanlass stand der verspätete Antrag noch aus"
      r.anchor r.requested.time [damageId], .deny (.fact "Antrag erfolgte nach Rechtsprüfung unverzüglich"
      r.requestedWithoutUndueDelay [petitionId, damageId])],
    .all [.fact "Rechtlich maßgebliche Zeit für unverzügliches Handeln ist verstrichen"
      r.reasonableTimeElapsed [damageId],
      .fact "Unterbleiben eines rechtzeitigen wirksamen Antrags ist belegt" r.noTimelyPetitionVerified [damageId]]]]

def Facts.breachDate (f : Facts) (r : Response) : Guard := .all [
  f.context.observe r.firstMissed "Der erste Zeitpunkt einer bereits eingetretenen Pflichtverletzung ist rechtsgeprüft"
    f.context.asOf [damageId],
  before "Der Pflichtanlass ging dem Eintritt der Verletzung voraus" r.anchor r.firstMissed.time [damageId],
  match r.firstMissed.time, r.requested.time with
  | some missed, some filed => if (f.filed r).established then
      .check "Die bezeichnete Antragsverspätung lag bei der nachträglichen Antragstellung bereits vor" (missed ≤ filed)
    else .top
  | _, _ => .top]

def Facts.lossFromBreach (f : Facts) (r : Response) (h : Harm) : Guard := .all [f.breach r,
  h.claimant.qualified f.context f.heir [damageId],
  .check "Ein konkreter Schaden dieses Gläubigers ist bezeichnet" (!h.loss.isEmpty),
  f.context.observe h.suffered "Schaden des Gläubigers ist eingetreten" f.context.asOf [damageId],
  before "Der Pflichtanlass ging dem Schaden voraus" r.anchor h.suffered.time [damageId],
  f.breachDate r,
  before "Die festgestellte Pflichtverletzung ging dem Schaden voraus" r.firstMissed.time h.suffered.time [damageId],
  .fact "Dieser Schaden ist durch die festgestellte Verletzung der Antragspflicht entstanden"
    h.causalToFailure [damageId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let routes : List Route := [.knowledge, .negligence, .omittedSummons]
  let dutyBranches := routes.map (fun route => branch s!"petition-required-{route.id}"
    c.estate s!"Der Erbe muss wegen {route.label} unverzüglich die Eröffnung der Nachlassinsolvenz beantragen."
    (if route == .knowledge then [petitionId] else [petitionId, ignoranceId])
    (f.duty route) (f.cause route).1.time)
  dutyBranches ++
  [branch "disproportionate-costs-excuse-creditor-summons" c.estate
    "Bei unverhältnismäßigen Kosten gegenüber dem Bestand des Nachlasses ist das Aufgebot nicht erforderlich."
    [costsSummonsId] (.all [f.common, f.summonsReview.issue c, f.summonsReview.costs]) f.summonsReview.consideredAt.time,
   branch "unrequested-summons-counts-as-negligence" c.estate
    "Das Unterlassen des erforderlichen Aufgebots bei Grund zur Annahme unbekannter Nachlassverbindlichkeiten gilt als Fahrlässigkeit."
    [noSummonsId, costsSummonsId] (.all [f.common, f.summonsReview.negligence c]) f.summonsReview.consideredAt.time] ++
  f.financialState.accounts.elim [] (fun a => [branch "insolvency-assessment-relevant-amounts" c.estate
    (if a.verified.established then
      s!"Für die Zulänglichkeit nach § 1980 ergeben sich {a.relevantLiabilities} geprüfte Rechnungseinheiten. Vermächtnisse und Auflagen sind bei dieser Rechnung außer Ansatz geblieben."
    else "Der bezifferte Befund zur Zulänglichkeit hängt von der noch offenen Saldenprüfung ab.")
    [assessmentId] (.all [c.contextAt f.financialState.measuredAt, a.verified]) (some f.financialState.measuredAt)]) ++
  f.response.elim [] (fun r =>
    [branch "insolvency-petition-timely" c.estate "Der Erbe hat den rechtlich gebotenen Antrag unverzüglich gestellt."
      [petitionId] (f.timely r) r.requested.time,
     branch "insolvency-petition-duty-breached" c.estate "Der Erbe hat die Pflicht zum unverzüglichen Eröffnungsantrag verletzt."
      [damageId, petitionId] (f.breach r) (if (f.breachDate r).established then r.firstMissed.time else none)] ++
    f.harm.elim [] (fun h => [branch "heir-responsible-for-causal-creditor-loss" h.loss
      "Der Erbe ist diesem Gläubiger für den konkret durch die Verletzung der Antragspflicht entstandenen Schaden verantwortlich."
      [damageId] (f.lossFromBreach r h) h.suffered.time]))

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  (["Zahlungsunfähigkeit, Überschuldung, Kenntnis oder Fahrlässigkeit, Unverzüglichkeit und Kausalität sind geprüfte Prämissen. Das Paket berechnet nur den ausgewählten Passivausschnitt und trennt Pflichtanlass, Antrag, Verletzung, Schaden und Eröffnungsentscheidung."] ++
   match f.response, f.harm with
   | some response, some harm =>
     if harm.causalToFailure == .yes && harm.suffered.occurred == .yes &&
       (harm.suffered.time.any (fun t => response.anchor.any (t < ·) ||
         (response.firstMissed.occurred == .yes && response.firstMissed.time.any (t < ·)))) then
       ["Der behauptete Ursachenzusammenhang widerspricht der dokumentierten Reihenfolge von Pflichtanlass, Pflichtverletzung und Schaden."]
     else []
   | _, _ => [])

end InsolvencyPetition
namespace Application

inductive ApplicantRole where
  | heir | creditor
  deriving BEq, Repr

structure Request where
  id : String
  person : String
  estate : String
  role : ApplicantRole
  filed : Observed := {}
  procedurallyValid : Evidence := .unknown
  creditorClaim : Option Claim := none
  deriving Repr

/-- Die aus der tatsächlichen oder fingierten ersten Annahme abgeleitete
    Zweijahresgrenze wird als rechtlich bestimmter erster Zeitpunkt danach übernommen. -/
structure Window where
  basedOnAcceptance : Option Tick := none
  firstAfter : Option Tick := none
  legallyTwoYears : Evidence := .unknown
  deriving Repr

def Window.throughTime (w : Window) (assessedStart requestAt : Tick) : Guard :=
  match w.firstAfter with
  | some endTime =>
    if w.legallyTwoYears == .yes && w.basedOnAcceptance == some assessedStart && assessedStart < endTime then
      .check s!"Antrag bei t={requestAt} liegt vor der ersten Zeitmarke nach Zweijahresablauf t={endTime}"
        (requestAt < endTime)
    else .fact "Passende rechtsgeprüfte Zweijahresgrenze ab Annahme vorhanden"
      (if w.legallyTwoYears == .disputed then .disputed else .unknown) [twoYearsId]
  | none => .fact "Passende rechtsgeprüfte Zweijahresgrenze ab Annahme vorhanden"
      (if w.legallyTwoYears == .disputed then .disputed else .unknown) [twoYearsId]

structure Refusal where
  request : String
  estate : String
  refused : Observed := {}
  costsWereGround : Evidence := .unknown
  lawfulDecision : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  court : ProbateCourt
  request : Request
  access : AccessToRestriction
  acceptance : AcceptanceState := .unknown
  window : Window := {}
  riskFromHeirConduct : Evidence := .unknown
  riskFromHeirFinances : Evidence := .unknown
  noAssetsToCoverCosts : Evidence := .unknown
  refusal : Option Refusal := none
  deriving Repr

def Facts.common (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [heirRequestId, creditorRequestId], f.court.qualified [heirRequestId, creditorRequestId],
  .check "Bezeichneter Antrag betrifft genau diesen Nachlass und einen bestimmten Antragsteller"
    (!f.request.id.isEmpty && !f.request.person.isEmpty && f.request.estate == f.context.estate),
  f.context.observe f.request.filed "Der Antrag ist beim zuständigen Nachlassgericht gestellt" f.context.asOf
    [heirRequestId, creditorRequestId],
  .fact "Verfahrenswirksamkeit und genauer Inhalt des Antrags sind gesondert geprüft"
    f.request.procedurallyValid [heirRequestId, creditorRequestId]]

def Facts.creditorTimely (f : Facts) : Guard := match f.request.filed.time with
  | none => .fact "Zeit der Antragstellung für Prüfung der Zweijahresgrenze belegt" .unknown [twoYearsId]
  | some t => .any [f.acceptance.pending f.context t,
    match f.acceptance with
    | .first a .yes => .all [
      .check "Erste Annahme ist ab Erbfall und bis zum Antrag zeitlich belegt" (f.context.fallAt ≤ a && a ≤ t),
      f.window.throughTime a t]
    | .first _ .disputed | .noneThrough _ .disputed | .disputed =>
      .fact "Für die Frist maßgebliche Annahmezeit ist geklärt" .disputed [twoYearsId]
    | _ => .fact "Für die Frist maßgebliche Annahmezeit ist geklärt" .unknown [twoYearsId]]

def Facts.heirApplication (f : Facts) : Guard := .all [f.common,
  .check "Antrag stammt von der geprüften Person gerade als Erbe"
    (f.request.role == .heir && f.request.person == f.heir.heir),
  applicationAllowedByLiability f.access [heirRequestId]]

def Facts.creditorApplication (f : Facts) : Guard := .all [f.common,
  .check "Antrag ist ein Antrag eines Nachlassgläubigers" (f.request.role == .creditor),
  (match f.request.creditorClaim with
   | some q => .all [q.qualified f.context f.heir [creditorRequestId],
      .check "Der Antragsteller hat die für den Antrag bezeichnete Forderung" (q.debt.claimant == f.request.person)]
   | none => .fact "Antragsteller ist Nachlassgläubiger für die bezeichnete Forderung" .unknown [creditorRequestId]),
  .any [.fact "Wegen des Verhaltens des Erben besteht konkreter Grund für die Annahme gefährdeter Befriedigung"
      f.riskFromHeirConduct [creditorRequestId],
    .fact "Wegen der Vermögenslage des Erben besteht konkreter Grund für die Annahme gefährdeter Befriedigung"
      f.riskFromHeirFinances [creditorRequestId]],
  f.creditorTimely]

def Facts.costs (f : Facts) : Guard := .fact "Eine den Kosten entsprechende Nachlassmasse ist nicht vorhanden"
  f.noAssetsToCoverCosts [refusalId]

def Facts.orderRequired (f : Facts) : Guard := .all [
  .any [f.heirApplication, f.creditorApplication], .deny f.costs]

def Facts.refusalAvailable (f : Facts) : Guard := .all [
  .any [f.heirApplication, f.creditorApplication], f.costs]

theorem Facts.order_and_cost_refusal_exclude_each_other (f : Facts) :
    ¬ (f.orderRequired.Holds true ∧ f.refusalAvailable.Holds true) := by
  intro contrary
  simp only [orderRequired, refusalAvailable, costs, Guard.all, Guard.Holds, Guard.deny,
    Guard.fact, if_true, Bool.not_true, if_false] at contrary
  have noAssets : f.noAssetsToCoverCosts = Evidence.yes := contrary.2.2
  have hasAssets : f.noAssetsToCoverCosts = Evidence.no := contrary.1.2
  rw [noAssets] at hasAssets
  cases hasAssets

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let admissible := Guard.any [f.heirApplication, f.creditorApplication]
  let t := f.request.filed.time
  [branch "heir-application-supports-administration" f.request.id
    "Der wirksame Antrag des Erben begründet die gesetzliche Anordnungsvoraussetzung."
    [heirRequestId] f.heirApplication t,
   branch "creditor-application-supports-administration" f.request.id
    "Der Antrag des Nachlassgläubigers erfüllt die Voraussetzungen der Nachlassverwaltung wegen konkreter Gefährdung."
    [creditorRequestId, twoYearsId] f.creditorApplication t,
   branch "creditor-application-before-two-year-cutoff" f.request.id
    "Der Antrag des Nachlassgläubigers ist bei Antragstellung durch die Zweijahresgrenze nicht gesperrt."
    [twoYearsId] (.all [f.common, .check "Antrag wird in Gläubigerstellung gestellt" (f.request.role == .creditor),
      f.creditorTimely]) t,
   branch "administration-order-required" c.estate
    "Das Nachlassgericht muss auf den wirksamen Antrag die Nachlassverwaltung anordnen."
    [heirRequestId, creditorRequestId, refusalId] f.orderRequired,
   branch "administration-may-be-refused-for-cost" c.estate
    "Das Nachlassgericht kann die Anordnung mangels einer den Kosten entsprechenden Masse ablehnen."
    [refusalId] f.refusalAvailable] ++
  f.refusal.elim [] (fun r => [branch "administration-refusal-observed" f.request.id
    "Die Ablehnung der Nachlassverwaltung aus dem geprüften Kostengrund ist belegt."
    [refusalId] (.all [admissible, f.costs,
      .check "Entscheidung betrifft genau diesen Antrag und diesen Nachlass" (r.request == f.request.id && r.estate == c.estate),
      c.observe r.refused "Nachlassgericht hat die Anordnung abgelehnt" c.asOf [refusalId],
      before "Antrag ging der Ablehnung voraus" t r.refused.time [refusalId],
      .fact "Gerichtliche Entscheidung ist für diesen Kostengrund wirksam" r.lawfulDecision [refusalId],
      .fact "Ablehnung stützt sich tatsächlich auf den geprüften Kostengrund" r.costsWereGround [refusalId]]) r.refused.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Anordnungspflicht, Ablehnungsermessen und tatsächliche Entscheidung sind eigenständige Befunde. FamFG-Zuständigkeit und Rechtswirksamkeit des Antrags bleiben gesonderte Rechtsbefunde."]

end Application

namespace AdministrationEffects

structure Publication where
  issuer : String
  decree : String
  published : Observed := {}
  properOfficialMedium : Evidence := .unknown
  deriving Repr

inductive Power where
  | manage | dispose
  deriving BEq, Repr

def Power.id : Power → String
  | .manage => "estate-management-power-lost"
  | .dispose => "estate-disposition-power-lost"

def Power.label : Power → String
  | .manage => "Befugnis des Erben zur Verwaltung des Nachlasses"
  | .dispose => "Befugnis des Erben zur Verfügung über den Nachlass"

structure PowerQuery where
  id : String
  issuer : String
  concerningEstate : Evidence := .unknown
  assessedAt : Tick
  deriving Repr

inductive InsolvencyQuestionKind where
  | dispositionByHeir
  | performanceToHeir
  deriving BEq, Repr

def InsolvencyQuestionKind.label : InsolvencyQuestionKind → String
  | .dispositionByHeir => "§ 81 InsO für die bezeichnete Verfügung"
  | .performanceToHeir => "§ 82 InsO für die bezeichnete Leistung"

structure InsolvencyQuestion where
  id : String
  kind : InsolvencyQuestionKind
  givenOrReceivedByHeir : String
  concernsEstate : Evidence := .unknown
  actual : Observed := {}
  deriving Repr

structure AdministratorStatus where
  person : String
  estate : String
  administrationOrder : String
  appointed : Observed := {}
  scopeOperativeForClaim : Evidence := .unknown
  deriving Repr

def AdministratorStatus.qualified (s : AdministratorStatus) (c : Estate) (p : Procedure)
    (recipient : String) (t : Tick) : Guard := .all [
  .check "Nachlassverwalter ist für denselben Nachlass und dieselbe Anordnung bezeichnet"
    (!recipient.isEmpty && s.person == recipient && s.estate == c.estate && s.administrationOrder == p.event.id),
  c.observe s.appointed "Der Nachlassverwalter ist bestellt" t [claimantId],
  (match p.event.decreed.time, s.appointed.time with
   | some order, some appointment => .check "Die wirksame Bestellung gehört zeitlich zu dieser Verwaltungsanordnung"
       (order ≤ appointment)
   | _, _ => .fact "Zeitlicher Bezug der Bestellung zur Verwaltungsanordnung belegt" .unknown [claimantId]),
  .fact "Bestellung und Zuständigkeit für die bezeichnete Geltendmachung wirken fort"
    s.scopeOperativeForClaim [claimantId]]

inductive RecipientRole where
  | asHeir | asAdministrator | another | unresolved
  deriving BEq, Repr

structure ClaimQuery where
  id : String
  recipient : String
  assessedAt : Tick
  againstEstate : Evidence := .unknown
  administrator : Option AdministratorStatus := none
  addressedInRole : RecipientRole := .unresolved
  deriving Repr

def ClaimQuery.role (q : ClaimQuery) (expected : RecipientRole) : Guard :=
  if q.addressedInRole == .unresolved then
    .fact "Rolle, in der die konkrete Person in Anspruch genommen wird, belegt" .unknown [claimantId]
  else .check "Die konkrete Person wird in der jeweils geprüften Rolle in Anspruch genommen"
    (q.addressedInRole == expected)

inductive CompulsoryMeasure where
  | enforcement | arrest
  deriving BEq, Repr

def CompulsoryMeasure.label : CompulsoryMeasure → String
  | .enforcement => "Zwangsvollstreckung"
  | .arrest => "Arrest"

structure EnforcementQuery where
  id : String
  asset : String
  creditor : String
  kind : CompulsoryMeasure
  assessedAt : Tick
  assetBelongsToEstate : Evidence := .unknown
  beneficiaryEstateCreditor : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  court : ProbateCourt
  procedure : Procedure
  publication : Option Publication := none
  power : Option PowerQuery := none
  insolvencyQuestion : Option InsolvencyQuestion := none
  claim : Option ClaimQuery := none
  enforcement : Option EnforcementQuery := none
  deriving Repr

def Facts.obligationToPublish (f : Facts) : Guard := .all [
  f.procedure.startedBy f.context f.context.asOf,
  .check "Bekanntmachung betrifft eine ergangene Anordnung der Nachlassverwaltung"
    (f.procedure.event.kind == .administration),
  f.court.qualified [publicationId]]

def Facts.publicationObserved (f : Facts) (p : Publication) : Guard := .all [f.obligationToPublish,
  .check "Bekanntmachung stammt vom zuständigen Gericht und betrifft genau diese Anordnung"
    (p.issuer == f.court.id && p.decree == f.procedure.event.id),
  f.context.observe p.published "Anordnung wurde veröffentlicht" f.context.asOf [publicationId],
  before "Anordnung ging der Veröffentlichung voraus" f.procedure.event.decreed.time p.published.time [publicationId],
  .fact "Veröffentlichung erfolgte in dem für die amtlichen Bekanntmachungen des Nachlassgerichts bestimmten Blatt"
    p.properOfficialMedium [publicationId]]

def Facts.powers (f : Facts) (q : PowerQuery) : List (Branch String) :=
  let guard := Guard.all [f.procedure.administrationAt f.context q.assessedAt,
    f.heir.qualified f.context [powersId],
    .check "Bezeichneter Vorgang betrifft die Befugnisse gerade dieses Erben"
      (!q.id.isEmpty && q.issuer == f.heir.heir),
    .fact "Zu prüfender Umfang betrifft diesen Nachlass" q.concerningEstate [powersId]]
  ([.manage, .dispose] : List Power).map (fun power => branch power.id q.id
    s!"Mit der Anordnung entfällt die {power.label}."
    [powersId] guard f.procedure.event.decreed.time)

def Facts.insolvencyReference (f : Facts) (q : InsolvencyQuestion) : List (Branch String) :=
  let common := Guard.all [f.heir.qualified f.context [insolvencyReferenceId],
    .check "Vorgang und handelnder oder empfangender Erbe sind identifiziert"
      (!q.id.isEmpty && q.givenOrReceivedByHeir == f.heir.heir),
    f.context.observe q.actual "Verfügung oder Leistung ist zu der angegebenen Zeit erfolgt"
      f.context.asOf [insolvencyReferenceId],
    .fact "Der Vorgang betrifft den Verkehr mit diesem Nachlass" q.concernsEstate [insolvencyReferenceId],
    match q.actual.time with
    | some t => f.procedure.administrationAt f.context t
    | none => .fact "Maßgeblicher Verwaltungsstatus zur Zeit des Vorgangs" .unknown [insolvencyReferenceId]]
  [branch "insolvency-rules-apply-by-analogy" q.id
    s!"{q.kind.label} ist nach § 1984 Abs. 1 Satz 2 entsprechend anzuwenden."
    [insolvencyReferenceId] common q.actual.time,
   branch "insolvency-rules-individual-effect-open" q.id
    "Die konkrete Wirkung der Verfügung oder Leistung hängt von der rechtlichen Prüfung der entsprechend anzuwendenden Insolvenzvorschrift ab."
    [insolvencyReferenceId] (.all [common,
      .fact "Konkrete Rechtsfolge nach dem verwiesenen § 81 oder § 82 InsO" .unknown [insolvencyReferenceId]]) q.actual.time]

def Facts.claimRoute (f : Facts) (q : ClaimQuery) : List (Branch String) :=
  let c := f.context
  let common := Guard.all [f.procedure.administrationAt c q.assessedAt,
    .check "Anspruch und gewählter Empfänger der Geltendmachung sind bezeichnet" (!q.id.isEmpty && !q.recipient.isEmpty),
    .fact "Anspruch richtet sich gegen genau diesen Nachlass" q.againstEstate [claimantId]]
  [branch "claim-only-against-administrator" q.id
    "Der bezeichnete Anspruch kann während der Nachlassverwaltung nur gegen den Nachlassverwalter geltend gemacht werden."
    [claimantId] common (some q.assessedAt),
   branch "estate-claim-route-against-heir-barred" q.id
    "Geltendmachung gerade gegen den Erben statt gegen den Nachlassverwalter ist für diesen Nachlassanspruch ausgeschlossen."
    [claimantId] (.all [common, f.heir.qualified c [claimantId],
      .check "Empfänger ist die Person des Erben" (q.recipient == f.heir.heir), q.role .asHeir]) (some q.assessedAt),
   branch "estate-claim-correct-administrator-address" q.id
    "Die Geltendmachung ist an den für diesen Nachlass und Anspruch bestellten Nachlassverwalter gerichtet."
    [claimantId] (.all [common, q.role .asAdministrator,
      match q.administrator with
      | some a => a.qualified c f.procedure q.recipient q.assessedAt
      | none => .fact "Bestellter Nachlassverwalter für diesen Anspruch ist bezeichnet" .unknown [claimantId]]) (some q.assessedAt)]

def Facts.enforcementIssue (f : Facts) (q : EnforcementQuery) : Branch String := branch
  "other-creditor-compulsory-measure-barred" q.asset
  s!"{q.kind.label} in diesen Nachlassgegenstand zugunsten eines Gläubigers außerhalb des Nachlasses ist ausgeschlossen."
  [enforcementId] (.all [f.procedure.administrationAt f.context q.assessedAt,
    .check "Bezeichneter Vollstreckungs- oder Arrestgegenstand und Gläubiger sind identifiziert"
      (!q.id.isEmpty && !q.asset.isEmpty && !q.creditor.isEmpty),
    .fact "Maßnahme richtet sich in einen Gegenstand des Nachlasses" q.assetBelongsToEstate [enforcementId],
    .deny (.fact "Maßnahme begünstigt einen Nachlassgläubiger in dieser Rechtsstellung"
      q.beneficiaryEstateCreditor [enforcementId])]) (some q.assessedAt)

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "publication-of-administration-required" f.procedure.event.id
    "Das Nachlassgericht muss die Anordnung der Nachlassverwaltung im hierfür bestimmten Bekanntmachungsblatt veröffentlichen."
    [publicationId] f.obligationToPublish f.procedure.event.decreed.time] ++
  f.publication.elim [] (fun p => [branch "administration-publication-observed" f.procedure.event.id
    "Die vorgeschriebene Veröffentlichung der konkreten Anordnung ist belegt."
    [publicationId] (f.publicationObserved p) p.published.time]) ++
  f.power.elim [] f.powers ++ f.insolvencyQuestion.elim [] f.insolvencyReference ++ f.claim.elim [] f.claimRoute ++
  f.enforcement.elim [] (fun q => [f.enforcementIssue q])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Anordnung, Veröffentlichung, Bestellung, Umfang der Befugnisse und tatsächliche Geltendmachung sind getrennt. Der konkrete Inhalt und die Wirkung der §§ 81, 82 InsO werden als externe Rechtsfragen ausgewiesen."]

end AdministrationEffects
namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 2, 100, .yes, .yes⟩
private def heir : Party := ⟨"H", .yes⟩
private def court : ProbateCourt := ⟨"Amtsgericht N als Nachlassgericht", .yes⟩
private def access : AccessToRestriction := ⟨.no, .no, .no, .no⟩
private def procedure (kind : Measure := .administration) : Procedure :=
  ⟨⟨"Gerichtsbeschluss Z", "Nachlass N", kind, .at 50, .yes, .yes, .yes⟩, .yes⟩
private def debt (source : Origin := .decedent) : Debt := ⟨"F", "Nachlass N", "H", "G", source, .yes⟩
private def claim : Claim := ⟨debt, "geprüfter allgemeiner Anspruch", .general, .yes⟩

private def marriageOfRights : Confusion.Facts := {
  context := ctx "E1976-merger-of-debt" "Durch den Erbfall vereinigen sich bei H Forderung und Verbindlichkeit. Nachlassverwaltung wird bei t=50 angeordnet."
  heir
  procedure := procedure
  relationship := "Ausgangsforderung R"
  formerHolder := "E"
  formerCounterpart := "H"
  personAfterUnion := "H"
  kind := .rightAndLiability
  extinction := .at 2
  dueToThisSuccession := .yes
  dueToUnion := .yes }

private def burdenMerged : Confusion.Facts := { marriageOfRights with
  context := ctx "E1976-merger-of-encumbrance" "Vereinigung von Recht und Belastung durch Anfall. Das Nachlassinsolvenzverfahren wird wirksam eröffnet."
  kind := .rightAndEncumbrance
  procedure := procedure .estateInsolvency }

private def differentExtinction : Confusion.Facts := { marriageOfRights with
  context := ctx "E1976-extinction-for-other-reason" "Der Forderungswegfall beruht auf Erlass und nicht auf der Vereinigung durch den Erbfall."
  kind := .differentProcess
  dueToUnion := .no }

private def mereApplication : Confusion.Facts := { marriageOfRights with
  context := ctx "E1976-application-not-order" "Vereinigung ist belegt. H stellt nur den Antrag auf Nachlassverwaltung; die Anordnung fehlt."
  procedure := procedure .applicationOnly }

private def mergerOpen : Confusion.Facts := { marriageOfRights with
  context := ctx "E1976-connection-open" "Erlöschen und späterer Beschluss sind belegt. Die ursächliche Verbindung zwischen Erbfall, Vereinigung und Erlöschen bleibt offen."
  dueToUnion := .unknown }

private def estateOffset : Offset.Facts := {
  context := ctx "E1977-estate-creditor-without-consent" "Ein Nachlassgläubiger rechnet bei t=20 gegen eine Eigenforderung des H auf. Zustimmung fehlt. Die Anordnung folgt bei t=50."
  heir
  access
  procedure := procedure
  id := "Aufrechnung A"
  claim := debt
  counterclaim := "Gegenanspruch W"
  counterclaimHeldByHeir := .yes
  counterclaimSource := .privateAsset
  creditorInEstateRole := .yes
  heirConsented := .no
  performed := .at 20
  otherwiseEffective := .yes }

private def estateOffsetWithConsent : Offset.Facts := { estateOffset with
  context := ctx "E1977-heir-consented" "H hatte der Aufrechnung des Nachlassgläubigers gegen seine Eigenforderung zugestimmt."
  heirConsented := .yes }

private def consentOpen : Offset.Facts := { estateOffset with
  context := ctx "E1977-consent-open" "Der Nachlassgläubiger rechnete auf. Ob H zugestimmt hatte, ist weder belegt noch ausgeschlossen."
  heirConsented := .unknown }

private def privateOffset : Offset.Facts := { estateOffset with
  context := ctx "E1977-private-creditor" "Privatgläubiger von H rechnet bei t=20 gegen eine Nachlassforderung auf. H hatte der Aufrechnung zugestimmt."
  claim := debt .personalOfHeir
  counterclaimSource := .estate
  creditorInEstateRole := .no
  heirConsented := .yes }

private def offsetAfterOrder : Offset.Facts := { estateOffset with
  context := ctx "E1977-setoff-after-order" "Die geprüfte Aufrechnung erfolgte erst nach der maßgeblichen Verwaltungsanordnung."
  performed := .at 60 }

private def offsetGeneralBar : Offset.Facts := { estateOffset with
  context := ctx "E1977-general-bar" "Die allgemeine unbeschränkte Haftung im maßgeblichen Verhältnis vor der begrenzenden Wirkung ist rechtlich festgestellt."
  access := ⟨.yes, .no, .no, .no⟩ }

private def offsetOneCreditor : Offset.Facts := { estateOffset with
  context := ctx "E1977-individual-no-general-bar" "Unbeschränkte Haftung besteht gegenüber einem einzelnen Gläubiger, der allgemeine Ausschluss ist verneint."
  access := ⟨.no, .yes, .no, .no⟩ }

private def asAgent : PriorManagement.Facts := {
  context := ctx "E1978-after-acceptance" "H nimmt bei t=10 an, führt ein Nachlassgeschäft bei t=20 und gerät bei t=50 unter Nachlassverwaltung. Anspruch und Aufwendungsersatz nach Auftragsrecht sind separat geprüft."
  heir
  procedure := procedure
  access
  acceptance := .first 10 .yes
  act := "Verwaltungsvorgang V"
  business := .at 20
  estateBusiness := .yes
  creditorClaim := some ⟨"Anspruch R", "G", "Verwaltungsvorgang V", .yes⟩
  expense := some ⟨"Aufwendung A", "Verwaltungsvorgang V", .at 20, .yes, .yes, .no⟩ }

private def beforeAcceptance : PriorManagement.Facts := { asAgent with
  context := ctx "E1978-before-acceptance" "Erbschaftliches Geschäft bei t=5 vor festgestellter Annahme bei t=10. Erstattungsfähigkeit nach Geschäftsführung ohne Auftrag belegt."
  business := .at 5
  expense := some ⟨"Aufwendung A", "Verwaltungsvorgang V", .at 5, .yes, .no, .yes⟩ }

private def mismatchedExpense : PriorManagement.Facts := { beforeAcceptance with
  context := ctx "E1978-reimbursement-wrong-standard" "Das Geschäft fand vor Annahme statt. Erstattungsbefund betrifft ausschließlich Auftragsrecht; Erstattungsfähigkeit nach Geschäftsführung ohne Auftrag ist ausdrücklich verneint."
  expense := some ⟨"Aufwendung A", "Verwaltungsvorgang V", .at 5, .yes, .yes, .no⟩ }

private def acceptanceOpen : PriorManagement.Facts := { asAgent with
  context := ctx "E1978-acceptance-time-open" "Zeitpunkt oder Eintritt einer wirksamen Annahme bei dem Geschäft bleiben ungeklärt."
  acceptance := .unknown }

private def claimFromDifferentAct : PriorManagement.Facts := { asAgent with
  context := ctx "E1978-different-management-claim" "Die geltend gemachte Forderung stammt aus einem anderen Verwaltungsvorgang."
  creditorClaim := some ⟨"Anspruch R", "G", "Anderer Vorgang X", .yes⟩ }

private def payment : PriorManagement.PaymentReview := {
  context := ctx "E1979-standpoint-at-payment" "H begleicht eine Nachlassschuld bei t=20. Zu diesem Zeitpunkt durfte H mit Deckung sämtlicher Verbindlichkeiten rechnen. Später wird Nachlassverwaltung angeordnet."
  heir
  procedure := procedure
  access
  debt := debt
  corrected := .at 20
  legallySettled := .yes
  couldExpectFullCoverAtPayment := .yes }

private def anticipatedShortage : PriorManagement.PaymentReview := { payment with
  context := ctx "E1979-legacy-included-in-cover" "Bei Zahlung durfte H wegen wirksamer Vermächtnislasten ausreichenden Nachlass nicht annehmen, auch wenn übrige Forderungen gedeckt waren."
  couldExpectFullCoverAtPayment := .no }

private def coverageUnknown : PriorManagement.PaymentReview := { payment with
  context := ctx "E1979-insufficient-record" "Aus der bisherigen Akte lässt sich die begründete Erwartung zur Zahlungszeit nicht ermitteln."
  couldExpectFullCoverAtPayment := .unknown }

private def accounts : InsolvencyPetition.Accounts := ⟨[
  ⟨"Altschuld", .decedent, 20⟩, ⟨"Pflichtteil", .heirAsSuch .mandatoryShare, 7⟩,
  ⟨"Vermächtnis", .heirAsSuch .legacy, 40⟩, ⟨"Auflage", .heirAsSuch .testamentaryCharge, 30⟩,
  ⟨"Privatschuld", .personalOfHeir, 90⟩], .yes⟩

private def finances : InsolvencyPetition.FinancialState := ⟨25, .yes, .no, .yes, some accounts⟩

private def financialCase (id description : String) : InsolvencyPetition.Facts := {
  context := ctx id description
  heir
  access
  financialState := finances
  knowledge := .at 25 }

private def mustFile : InsolvencyPetition.Facts := financialCase "E1980-known-illiquidity"
  "Der Erbe erfährt bei t=25 von festgestellter Zahlungsunfähigkeit des Nachlasses. Das rechtlich geprüfte Passivbuch trennt Pflichtteil, Vermächtnis und Auflage."

private def timelyResponse : InsolvencyPetition.Response := {
  route := .knowledge
  anchor := some 25
  firstLegalTriggerVerified := .yes
  requested := .at 26
  properPetition := .yes
  requestedWithoutUndueDelay := .yes
  reasonableTimeElapsed := .yes
  noTimelyPetitionVerified := .no }

private def timelyFiling : InsolvencyPetition.Facts := { (financialCase "E1980-timely-application"
    "H beantragt die Eröffnung bereits bei t=26. Unverzüglichkeit bezogen auf Kenntnis bei t=25 ist rechtlich belegt.") with
  response := some timelyResponse }

private def earlierPendingPetition : InsolvencyPetition.Facts := { timelyFiling with
  context := ctx "E1980-earlier-petition-still-pending" "Ein früherer wirksamer Antrag deckt den konkreten Pflichtanlass und war bei dessen Eintritt noch anhängig."
  response := some { timelyResponse with requested := .at 14, earlierPetitionStillEffective := .yes } }

private def earlierWithdrawnPetition : InsolvencyPetition.Facts := { earlierPendingPetition with
  context := ctx "E1980-earlier-petition-withdrawn" "Der frühere Antrag war beim Pflichtanlass zurückgenommen. Ein rechtzeitig gestellter wirksamer Antrag ist für diesen Anlass nicht belegt."
  response := some { timelyResponse with requested := .at 14, earlierPetitionStillEffective := .no } }

private def damaged : InsolvencyPetition.Facts := { (financialCase "E1980-omitted-and-creditor-loss"
    "H stellt trotz Kenntnis und nach Ablauf des für unverzügliches Handeln maßgeblichen Zeitraums keinen wirksamen Antrag. Diese Unterlassung verursacht den bei t=70 belegten Schaden des G.") with
  response := some { timelyResponse with
    requested := .absent
    properPetition := .no
    requestedWithoutUndueDelay := .no
    noTimelyPetitionVerified := .yes
    firstMissed := .at 30 }
  harm := some ⟨claim, "Schaden des G", .at 70, .yes⟩ }

private def delayed : InsolvencyPetition.Facts := { damaged with
  context := ctx "E1980-late-application-no-causal-loss" "Wirksamer Antrag erst bei t=55 und nicht unverzüglich. Die Ursache des bei G eingetretenen Schadens liegt ausdrücklich anderswo."
  response := some { timelyResponse with requested := .at 55, requestedWithoutUndueDelay := .no, firstMissed := .at 30 }
  harm := some ⟨claim, "Schaden des G", .at 70, .no⟩ }

private def damageTooEarly : InsolvencyPetition.Facts := { damaged with
  context := ctx "E1980-loss-before-duty" "Der als kausal behauptete Schaden entstand bei t=18. Der erste Pflichtanlass ist erst t=25 und das erste festgestellte Unterlassen erst t=30."
  harm := some ⟨claim, "Schaden des G", .at 18, .yes⟩ }

private def damageBeforeBreach : InsolvencyPetition.Facts := { damaged with
  context := ctx "E1980-loss-before-breach" "Der als kausal behauptete Schaden entstand nach Kenntnis bei t=28, zwei Zeitmarken vor Eintritt der belegten Pflichtverletzung bei t=30."
  harm := some ⟨claim, "Schaden des G", .at 28, .yes⟩ }

private def responseOpen : InsolvencyPetition.Facts := { damaged with
  context := ctx "E1980-request-status-open" "Die Finanzlage und Kenntnis lösen die Pflicht aus. Rechtzeitigkeit oder Unterlassen des Antrags lassen sich noch nicht feststellen."
  response := some { timelyResponse with
    requested := {}
    properPetition := .unknown
    requestedWithoutUndueDelay := .unknown
    noTimelyPetitionVerified := .unknown } }

private def negligent : InsolvencyPetition.Facts := { (financialCase "E1980-negligent-ignorance"
    "H hat bei t=25 keine tatsächliche Kenntnis. Die Unkenntnis des rechtlich belegten Finanzzustands beruht nachweislich auf Fahrlässigkeit.") with
  knowledge := .absent
  negligence := ⟨.at 25, .yes, .yes⟩ }

private def missedSummons : InsolvencyPetition.Facts := { (financialCase "E1980-unrequested-summons"
    "H hatte bei t=25 Grund für die Annahme unbekannter Nachlassverbindlichkeiten. Das erforderliche und verhältnismäßige Aufgebot wurde nicht beantragt. Daher blieb ihm die festgestellte Überschuldung verborgen.") with
  financialState := { finances with illiquid := .no, overindebted := .yes }
  knowledge := .absent
  summonsReview := ⟨.at 25, .yes, .yes, .no, .yes, .yes⟩ }

private def disproportionateSummons : InsolvencyPetition.Facts := { missedSummons with
  context := ctx "E1980-disproportionate-summons" "Aufgebotskosten sind gegenüber dem Nachlass unverhältnismäßig. Eine andere Fahrlässigkeitsursache ist ausdrücklich ausgeschlossen."
  negligence := ⟨.at 25, .yes, .no⟩
  summonsReview := ⟨.at 25, .yes, .yes, .yes, .yes, .yes⟩ }

private def solvencyBasisOpen : InsolvencyPetition.Facts := { mustFile with
  context := ctx "E1980-statutory-basis-open" "Ob die genannte Zahlungsunfähigkeit ohne Vermächtnis- oder Auflagenlasten rechtsgeprüft vorliegt, ist offen."
  financialState := { finances with provedUnderStatutoryBasis := .unknown } }

private def wrongSolvencyBasis : InsolvencyPetition.Facts := { mustFile with
  context := ctx "E1980-wrong-statutory-basis" "Die einzige festgestellte Zahlungsunfähigkeit beruht auf einer Rechnung, die auch Vermächtnis und Auflage einbezog. Die rechtlich verlangte Beurteilung bleibt offen."
  financialState := { finances with provedUnderStatutoryBasis := .no } }

private def request (role : Application.ApplicantRole) (t : Tick) : Application.Request :=
  ⟨"Antrag A", (if role == .heir then "H" else "G"), "Nachlass N", role, .at t, .yes,
    if role == .creditor then some claim else none⟩

private def requestedByHeir : Application.Facts := {
  context := ctx "E1981-heir-applies" "H beantragt wirksam Nachlassverwaltung. Trotz unbeschränkter Haftung nur gegenüber einem Einzelgläubiger ist der konkrete Antrag möglich und Kostendeckung festgestellt."
  heir
  court
  request := request .heir 25
  access := ⟨.no, .yes, .no, .no⟩
  noAssetsToCoverCosts := .no }

private def barredHeir : Application.Facts := { requestedByHeir with
  context := ctx "E1981-heir-generally-unrestricted" "H haftet nach unabhängiger rechtlicher Prüfung allgemein unbeschränkt."
  access := ⟨.yes, .no, .no, .no⟩ }

private def creditorTimely : Application.Facts := { requestedByHeir with
  context := ctx "E1981-creditor-before-cutoff" "Gläubiger G stellt den wirksamen Antrag bei t=35, Annahme t=10, erste Zeitmarke nach Ablauf t=36. H gefährdet die Befriedigung durch sein Verhalten."
  request := request .creditor 35
  acceptance := .first 10 .yes
  window := ⟨some 10, some 36, .yes⟩
  riskFromHeirConduct := .yes
  riskFromHeirFinances := .no }

private def creditorLate : Application.Facts := { creditorTimely with
  context := ctx "E1981-creditor-after-cutoff" "Der Antrag wird erst bei t=36 gestellt, der ersten Zeitmarke nach Ablauf der Zweijahresgrenze."
  request := request .creditor 36 }

private def threatFromFinances : Application.Facts := { creditorTimely with
  context := ctx "E1981-risk-from-finances" "Verhalten ist unbedenklich. Die Vermögenslage des H gibt jedoch konkreten Grund für die Annahme gefährdeter Befriedigung."
  riskFromHeirConduct := .no
  riskFromHeirFinances := .yes }

private def noThreat : Application.Facts := { creditorTimely with
  context := ctx "E1981-no-risk" "Weder aus dem Verhalten noch aus der Vermögenslage des Erben ergibt sich eine Befriedigungsgefährdung."
  riskFromHeirConduct := .no }

private def unverifiedCutoff : Application.Facts := { creditorTimely with
  context := ctx "E1981-mismatched-cutoff" "Endbeleg der Zweijahresgrenze ist auf den Erbfall bei t=2 statt die erforderliche Annahme bei t=10 bezogen."
  window := ⟨some 2, some 36, .yes⟩ }

private def earlierCreditor : Application.Facts := { creditorTimely with
  context := ctx "E1981-creditor-before-acceptance" "Antrag bei t=8 vor der belegt ersten wirksamen Annahme bei t=10. Eine spätere Kalendergrenze ist hier nicht erforderlich."
  request := request .creditor 8
  window := {} }

private def mayRefuse : Application.Facts := { requestedByHeir with
  context := ctx "E1982-cost-based-refusal-permitted" "Antrag ist zulässig. Kostendeckende Masse fehlt. Eine tatsächliche Ablehnung ist ausdrücklich noch nicht ergangen."
  noAssetsToCoverCosts := .yes
  refusal := some ⟨"Antrag A", "Nachlass N", .absent, .yes, .yes⟩ }

private def hasRefused : Application.Facts := { mayRefuse with
  context := ctx "E1982-actual-refusal" "Mangels kostendeckender Masse hat das Gericht den Antrag bei t=45 tatsächlich wirksam abgelehnt."
  refusal := some ⟨"Antrag A", "Nachlass N", .at 45, .yes, .yes⟩ }

private def costCoverOpen : Application.Facts := { requestedByHeir with
  context := ctx "E1982-cost-cover-open" "Der Antrag ist wirksam. Ob die Masse die Kosten deckt, bleibt offen."
  noAssetsToCoverCosts := .unknown }

private def effects (id description : String) : AdministrationEffects.Facts := {
  context := ctx id description
  heir
  court
  procedure := procedure
  publication := some ⟨court.id, "Gerichtsbeschluss Z", .at 70, .yes⟩
  power := some ⟨"Nachlassgeschäft B", "H", .yes, 55⟩ }

private def beforePublication : AdministrationEffects.Facts := effects "E1984-before-publication"
  "Gericht ordnet Nachlassverwaltung bei t=50 an; öffentliche Bekanntmachung folgt erst bei t=70. Die Verwaltungs- und Verfügungsbefugnisse werden für t=55 geprüft."

private def wrongMedium : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1983-wrong-publication-medium" "Beschluss ist wirksam. Bekanntmachung erfolgt bei t=70, aber im dafür nicht bestimmten Blatt."
  publication := some ⟨court.id, "Gerichtsbeschluss Z", .at 70, .no⟩ }

private def beforeOrder : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-before-order" "Gerichtliche Anordnung erfolgt erst bei t=50. Geprüft werden die Befugnisse des H für t=40."
  power := some ⟨"Nachlassgeschäft B", "H", .yes, 40⟩ }

private def insolvencyInstead : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-insolvency-instead-of-administration" "Gericht eröffnet Nachlassinsolvenz, ordnet aber keine Nachlassverwaltung an. Geprüft werden die spezifischen Wirkungen des § 1984."
  procedure := procedure .estateInsolvency }

private def dispositionReference : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-disposition-81-inso" "H verfügt bei t=55 über einen Nachlassgegenstand trotz früherer Anordnung. Geprüft wird die Verweisung auf § 81 InsO."
  insolvencyQuestion := some ⟨"Verfügung Q", .dispositionByHeir, "H", .yes, .at 55⟩ }

private def performanceReference : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-performance-82-inso" "Eine Leistung auf eine Forderung des Nachlasses geht bei t=55 an H. Geprüft wird die Verweisung auf § 82 InsO."
  insolvencyQuestion := some ⟨"Leistung Q", .performanceToHeir, "H", .yes, .at 55⟩ }

private def claimAgainstHeir : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-claim-addresses-heir" "G macht den Anspruch gegen den Nachlass nach Anordnung unmittelbar gegen H als Erben geltend."
  claim := some ⟨"Anspruch G", "H", 55, .yes, none, .asHeir⟩ }

private def claimAgainstAdministrator : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-claim-addresses-administrator" "Der gegen den Nachlass gerichtete Anspruch geht an V, der für den bezeichneten Nachlass bei t=51 wirksam bestellt ist."
  claim := some ⟨"Anspruch G", "V", 55, .yes, some ⟨"V", "Nachlass N", "Gerichtsbeschluss Z", .at 51, .yes⟩, .asAdministrator⟩ }

private def managerNotYetAppointed : AdministrationEffects.Facts := { claimAgainstAdministrator with
  context := ctx "E1984-manager-not-yet-appointed" "G macht die Forderung bei t=55 gegenüber V geltend. V wird für diesen Nachlass erst bei t=58 wirksam bestellt."
  claim := some ⟨"Anspruch G", "V", 55, .yes, some ⟨"V", "Nachlass N", "Gerichtsbeschluss Z", .at 58, .yes⟩, .asAdministrator⟩ }

private def administratorAlsoHeir : AdministrationEffects.Facts := { claimAgainstAdministrator with
  context := ctx "E1984-heir-addressed-in-administrator-role" "Die Bestellung des H zum Verwalter ist als wirksam vorgegeben. Die Geltendmachung richtet sich an H gerade in dieser Verwalterrolle."
  claim := some ⟨"Anspruch G", "H", 55, .yes, some ⟨"H", "Nachlass N", "Gerichtsbeschluss Z", .at 51, .yes⟩, .asAdministrator⟩ }

private def managerRoleOpen : AdministrationEffects.Facts := { administratorAlsoHeir with
  context := ctx "E1984-recipient-role-open" "H ist als natürliche Person bezeichnet. Offen bleibt, in welcher seiner für den Fall angenommenen Rollen er in Anspruch genommen wird."
  claim := some ⟨"Anspruch G", "H", 55, .yes, some ⟨"H", "Nachlass N", "Gerichtsbeschluss Z", .at 51, .yes⟩, .unresolved⟩ }

private def privateClaim : AdministrationEffects.Facts := { claimAgainstHeir with
  context := ctx "E1984-private-claim-against-heir" "G richtet einen privaten Anspruch gegen H und keinen Anspruch gegen den Nachlass."
  claim := some ⟨"Eigenanspruch G", "H", 55, .no, none, .asHeir⟩ }

private def execution : AdministrationEffects.Facts := { beforePublication with
  context := ctx "E1984-private-execution-into-estate" "Privatgläubiger G will während der Nachlassverwaltung in den zum Nachlass gehörenden Gegenstand X vollstrecken."
  enforcement := some ⟨"Vollstreckung Q", "X", "G", .enforcement, 55, .yes, .no⟩ }

private def arrest : AdministrationEffects.Facts := { execution with
  context := ctx "E1984-private-arrest-into-estate" "Privatgläubiger G will während der Nachlassverwaltung einen Arrest in den zum Nachlass gehörenden Gegenstand X erwirken."
  enforcement := some ⟨"Arrest Q", "X", "G", .arrest, 55, .yes, .no⟩ }

private def estateExecution : AdministrationEffects.Facts := { execution with
  context := ctx "E1984-estate-creditor-execution" "Die bei § 1984 Abs.2 betrachtete Zwangsvollstreckung soll einen Nachlassgläubiger begünstigen."
  enforcement := some ⟨"Vollstreckung Q", "X", "G", .enforcement, 55, .yes, .yes⟩ }

private def privateAssets : AdministrationEffects.Facts := { execution with
  context := ctx "E1984-execution-on-private-asset" "Der Privatgläubiger will in einen eigenen Vermögensgegenstand des H vollstrecken."
  enforcement := some ⟨"Vollstreckung Q", "X", "G", .enforcement, 55, .no, .no⟩ }

private def enforcementAssetOpen : AdministrationEffects.Facts := { execution with
  context := ctx "E1984-execution-asset-open" "Forderung und Begünstigter sind belegt. Ob der betroffene Gegenstand zum Nachlass gehört, ist offen."
  enforcement := some ⟨"Vollstreckung Q", "X", "G", .enforcement, 55, .unknown, .no⟩ }

def cases : List PackageCase :=
  [marriageOfRights, burdenMerged, differentExtinction, mereApplication, mergerOpen].map Confusion.Facts.toPackageCase ++
  [estateOffset, estateOffsetWithConsent, consentOpen, privateOffset, offsetAfterOrder,
    offsetGeneralBar, offsetOneCreditor].map Offset.Facts.toPackageCase ++
  [asAgent, beforeAcceptance, mismatchedExpense, acceptanceOpen, claimFromDifferentAct].map PriorManagement.Facts.toPackageCase ++
  [payment, anticipatedShortage, coverageUnknown].map PriorManagement.PaymentReview.toPackageCase ++
  List.map InsolvencyPetition.Facts.toPackageCase
    [mustFile, timelyFiling, earlierPendingPetition, earlierWithdrawnPetition, damaged, delayed, damageTooEarly,
      damageBeforeBreach, responseOpen, negligent, missedSummons, disproportionateSummons, solvencyBasisOpen, wrongSolvencyBasis] ++
  [requestedByHeir, barredHeir, creditorTimely, creditorLate, threatFromFinances, noThreat, unverifiedCutoff,
    earlierCreditor, mayRefuse, hasRefused, costCoverOpen].map Application.Facts.toPackageCase ++
  [beforePublication, wrongMedium, beforeOrder, insolvencyInstead, dispositionReference, performanceReference,
    claimAgainstHeir, claimAgainstAdministrator, managerNotYetAppointed, administratorAlsoHeir, managerRoleOpen,
    privateClaim, execution, arrest, estateExecution, privateAssets,
    enforcementAssetOpen].map AdministrationEffects.Facts.toPackageCase

end Examples
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

private def supportedAt (findings : List (Branch String)) (id : String) (t : Tick) : Bool :=
  findings.any (fun b => b.id == id && b.supported && b.eventAt == some t)

open Examples in
theorem confusionChecked :
    supportedAt marriageOfRights.findings "relationship-previously-extinguished" 2 = true ∧
    supportedAt marriageOfRights.findings "merged-relationship-treated-as-continuing" 50 = true ∧
    supported burdenMerged.findings "merged-relationship-treated-as-continuing" = true ∧
    refuted differentExtinction.findings "merged-relationship-treated-as-continuing" = true ∧
    refuted mereApplication.findings "merged-relationship-treated-as-continuing" = true ∧
    unresolved mergerOpen.findings "merged-relationship-treated-as-continuing" = true := by decide

open Examples in
theorem offsetsChecked :
    supportedAt estateOffset.findings "original-offset-recorded" 20 = true ∧
    supportedAt estateOffset.findings "estate-creditor-offset-deemed-not-made" 50 = true ∧
    refuted estateOffsetWithConsent.findings "estate-creditor-offset-deemed-not-made" = true ∧
    unresolved consentOpen.findings "estate-creditor-offset-deemed-not-made" = true ∧
    supported privateOffset.findings "personal-creditor-offset-deemed-not-made" = true ∧
    refuted privateOffset.findings "estate-creditor-offset-deemed-not-made" = true ∧
    refuted offsetAfterOrder.findings "estate-creditor-offset-deemed-not-made" = true ∧
    refuted offsetGeneralBar.findings "estate-creditor-offset-deemed-not-made" = true ∧
    supported offsetOneCreditor.findings "estate-creditor-offset-deemed-not-made" = true := by decide

open Examples in
theorem managementChecked :
    supported asAgent.findings "prior-management-as-agent" = true ∧
    refuted asAgent.findings "prior-management-without-mandate" = true ∧
    supported beforeAcceptance.findings "prior-management-without-mandate" = true ∧
    refuted beforeAcceptance.findings "prior-management-as-agent" = true ∧
    supported asAgent.findings "management-claim-attributed-to-estate" = true ∧
    refuted claimFromDifferentAct.findings "management-claim-attributed-to-estate" = true ∧
    supported asAgent.findings "reimburse-prior-management-expense" = true ∧
    supported beforeAcceptance.findings "reimburse-prior-management-expense" = true ∧
    refuted mismatchedExpense.findings "reimburse-prior-management-expense" = true ∧
    unresolved acceptanceOpen.findings "prior-management-as-agent" = true ∧
    unresolved acceptanceOpen.findings "prior-management-without-mandate" = true := by decide

open Examples in
theorem paymentReviewChecked :
    supportedAt payment.findings "creditors-recognize-heir-payment-for-estate" 50 = true ∧
    refuted anticipatedShortage.findings "creditors-recognize-heir-payment-for-estate" = true ∧
    unresolved coverageUnknown.findings "creditors-recognize-heir-payment-for-estate" = true := by decide

open Examples in
theorem insolvencyDutyChecked :
    accounts.relevantLiabilities = 27 ∧
    supported mustFile.findings "insolvency-assessment-relevant-amounts" = true ∧
    supportedAt mustFile.findings "petition-required-knowledge" 25 = true ∧
    supported negligent.findings "petition-required-negligence" = true ∧
    refuted negligent.findings "petition-required-knowledge" = true ∧
    supported missedSummons.findings "unrequested-summons-counts-as-negligence" = true ∧
    supported missedSummons.findings "petition-required-omitted-summons" = true ∧
    supported disproportionateSummons.findings "disproportionate-costs-excuse-creditor-summons" = true ∧
    refuted disproportionateSummons.findings "petition-required-omitted-summons" = true ∧
    unresolved solvencyBasisOpen.findings "petition-required-knowledge" = true ∧
    unresolved wrongSolvencyBasis.findings "petition-required-knowledge" = true := by decide

open Examples in
theorem insolvencyDamageChecked :
    supported timelyFiling.findings "insolvency-petition-timely" = true ∧
    supported earlierPendingPetition.findings "insolvency-petition-timely" = true ∧
    refuted earlierWithdrawnPetition.findings "insolvency-petition-timely" = true ∧
    refuted timelyFiling.findings "insolvency-petition-duty-breached" = true ∧
    supportedAt damaged.findings "insolvency-petition-duty-breached" 30 = true ∧
    supported damaged.findings "heir-responsible-for-causal-creditor-loss" = true ∧
    supported delayed.findings "insolvency-petition-duty-breached" = true ∧
    refuted delayed.findings "heir-responsible-for-causal-creditor-loss" = true ∧
    refuted damageTooEarly.findings "heir-responsible-for-causal-creditor-loss" = true ∧
    refuted damageBeforeBreach.findings "heir-responsible-for-causal-creditor-loss" = true ∧
    supported responseOpen.findings "petition-required-knowledge" = true ∧
    unresolved responseOpen.findings "insolvency-petition-duty-breached" = true ∧
    unresolved responseOpen.findings "heir-responsible-for-causal-creditor-loss" = true := by decide

open Examples in
theorem administrationApplicationChecked :
    supported requestedByHeir.findings "administration-order-required" = true ∧
    refuted barredHeir.findings "heir-application-supports-administration" = true ∧
    supported creditorTimely.findings "creditor-application-supports-administration" = true ∧
    supported creditorTimely.findings "creditor-application-before-two-year-cutoff" = true ∧
    refuted creditorLate.findings "creditor-application-before-two-year-cutoff" = true ∧
    supported threatFromFinances.findings "creditor-application-supports-administration" = true ∧
    refuted noThreat.findings "creditor-application-supports-administration" = true ∧
    unresolved unverifiedCutoff.findings "creditor-application-before-two-year-cutoff" = true ∧
    supported earlierCreditor.findings "creditor-application-before-two-year-cutoff" = true ∧
    supported mayRefuse.findings "administration-may-be-refused-for-cost" = true ∧
    refuted mayRefuse.findings "administration-order-required" = true ∧
    refuted mayRefuse.findings "administration-refusal-observed" = true ∧
    supported hasRefused.findings "administration-refusal-observed" = true ∧
    unresolved costCoverOpen.findings "administration-order-required" = true ∧
    unresolved costCoverOpen.findings "administration-may-be-refused-for-cost" = true := by decide

open Examples in
theorem publicationAndPowersChecked :
    supportedAt beforePublication.findings "publication-of-administration-required" 50 = true ∧
    supportedAt beforePublication.findings "administration-publication-observed" 70 = true ∧
    supportedAt beforePublication.findings "estate-management-power-lost" 50 = true ∧
    supportedAt beforePublication.findings "estate-disposition-power-lost" 50 = true ∧
    refuted wrongMedium.findings "administration-publication-observed" = true ∧
    supported wrongMedium.findings "estate-management-power-lost" = true ∧
    refuted beforeOrder.findings "estate-disposition-power-lost" = true ∧
    refuted insolvencyInstead.findings "estate-disposition-power-lost" = true ∧
    supported dispositionReference.findings "insolvency-rules-apply-by-analogy" = true ∧
    supported performanceReference.findings "insolvency-rules-apply-by-analogy" = true ∧
    unresolved performanceReference.findings "insolvency-rules-individual-effect-open" = true := by decide

open Examples in
theorem claimsAndEnforcementChecked :
    supported claimAgainstHeir.findings "estate-claim-route-against-heir-barred" = true ∧
    supported claimAgainstAdministrator.findings "estate-claim-correct-administrator-address" = true ∧
    refuted managerNotYetAppointed.findings "estate-claim-correct-administrator-address" = true ∧
    supported administratorAlsoHeir.findings "estate-claim-correct-administrator-address" = true ∧
    refuted administratorAlsoHeir.findings "estate-claim-route-against-heir-barred" = true ∧
    unresolved managerRoleOpen.findings "estate-claim-correct-administrator-address" = true ∧
    unresolved managerRoleOpen.findings "estate-claim-route-against-heir-barred" = true ∧
    refuted claimAgainstAdministrator.findings "estate-claim-route-against-heir-barred" = true ∧
    refuted privateClaim.findings "claim-only-against-administrator" = true ∧
    supported execution.findings "other-creditor-compulsory-measure-barred" = true ∧
    supported arrest.findings "other-creditor-compulsory-measure-barred" = true ∧
    refuted estateExecution.findings "other-creditor-compulsory-measure-barred" = true ∧
    refuted privateAssets.findings "other-creditor-compulsory-measure-barred" = true ∧
    unresolved enforcementAssetOpen.findings "other-creditor-compulsory-measure-barred" = true := by decide

def package : Package :=
  ⟨"estate-administration", "BGB §§ 1976–1984 – Nachlassverwaltung und Insolvenzantrag", Examples.cases⟩

end GermanLegalLean.BGB.EstateAdministration
