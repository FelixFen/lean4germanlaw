import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.DebtAssumption

open PerformanceBreach (Occurrence Record)

abbrev directSource := "bgb.414.1.contract-with-creditor-substitutes-debtor"
abbrev consentSource := "bgb.415.1.1.effect-depends-on-creditor-approval"
abbrev noticeSource := "bgb.415.1.2.debtor-or-assumer-must-notify-creditor-before-approval"
abbrev changeSource := "bgb.415.1.3.parties-can-amend-or-cancel-before-approval"
abbrev refusedSource := "bgb.415.2.1.refusal-treats-assumption-as-not-effected"
abbrev demandSource := "bgb.415.2.2.relevant-demand-sets-exclusive-approval-limit"
abbrev silenceSource := "bgb.415.2.2.no-timely-approval-counts-as-refusal"
abbrev interimDutySource := "bgb.415.3.1.interim-duty-to-satisfy-creditor-in-doubt"
abbrev deniedDutySource := "bgb.415.3.2.same-internal-duty-after-refusal"
abbrev salesNoticeSource := "bgb.416.1.1.mortgage-assumption-has-to-be-reported-by-seller"
abbrev sixMonthSource := "bgb.416.1.2.six-months-after-receipt-counts-as-approval"
abbrev sellerRefusalSource := "bgb.416.1.2.refusal-to-seller-prevents-deemed-approval"
abbrev displacedSource := "bgb.416.1.2.displaces-415-2-sentence-2"
abbrev registeredSource := "bgb.416.2.1.notify-after-title-registration"
abbrev textFormSource := "bgb.416.2.2.notice-in-text-form"
abbrev warningSource := "bgb.416.2.2.notice-must-warn-of-substitution-and-six-month-refusal"
abbrev noticeDutySource := "bgb.416.3.1.seller-must-report-on-buyers-demand"
abbrev informDutySource := "bgb.416.3.2.seller-must-inform-buyer-of-determined-decision"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def strictlyBefore (source label : String) (first second : Tick) (atSharedTime : Evidence) : Guard :=
  if first == second then premise source (label ++ " und Rangfolge bei gleicher Zeitmarke") atSharedTime
  else .check label (first < second)

structure AgreementKey where
  oldDebt : CreditorDefault.Performance
  incomingDebtor : String
  contract : String
  version : String
  deriving BEq, Repr

def AgreementKey.label (k : AgreementKey) : String := k.oldDebt.obligation ++ " · " ++ k.contract ++ " · " ++ k.version

inductive ContractPath where
  | creditorAndIncoming | outgoingAndIncoming | other | unknown | disputed
  deriving Repr

def ContractPath.isCreditorRelated : ContractPath → Evidence
  | .creditorAndIncoming => .yes | .other | .outgoingAndIncoming => .no
  | .unknown => .unknown | .disputed => .disputed

def ContractPath.isDebtorRelated : ContractPath → Evidence
  | .outgoingAndIncoming => .yes | .other | .creditorAndIncoming => .no
  | .unknown => .unknown | .disputed => .disputed

structure Assumption where
  obligation : PerformancePlaceAndTime.Case
  key : AgreementKey
  concluded : Occurrence
  path : ContractPath
  otherwiseValidAndIdentifiesThisDebt : Evidence := .unknown
  meantSubstitutionOfDebtor : Evidence := .unknown
  deriving Repr

def Assumption.common (a : Assumption) (source : String) : Guard := .all [
  a.obligation.scope source,
  .check "Altverbindlichkeit, alter und neuer Schuldner und genaue Vertragsversion sind zugeordnet"
    (a.key.oldDebt == a.obligation.key && !a.key.incomingDebtor.isEmpty &&
      a.key.incomingDebtor != a.key.oldDebt.debtor && a.key.incomingDebtor != a.key.oldDebt.creditor &&
      !a.key.contract.isEmpty && !a.key.version.isEmpty),
  a.concluded.observed a.obligation.asOf "Tatsächlicher Abschluss des bezeichneten Vertrags" [source],
  .check "Bezeichnetes Schuldverhältnis besteht spätestens zum Vertragsschluss"
    (a.obligation.created.atTime ≤ a.concluded.atTime),
  premise source "Der Vertrag betrifft rechtlich diese Verbindlichkeit und erfüllt die übrigen Wirksamkeitsvoraussetzungen"
    a.otherwiseValidAndIdentifiesThisDebt,
  premise source "Vertraglich beabsichtigt ist der Wechsel des Schuldners für diese Verbindlichkeit"
    a.meantSubstitutionOfDebtor]

def Assumption.direct (a : Assumption) : Guard := .all [
  a.common directSource,
  premise directSource "Gläubiger und neuer Schuldner sind Parteien des Vertrags über diese Schuldübernahme"
    a.path.isCreditorRelated]

def Assumption.betweenDebtors (a : Assumption) (source : String) : Guard := .all [
  a.common source,
  premise source "Bisheriger und neuer Schuldner sind Parteien des Vertrags über diese Schuldübernahme"
    a.path.isDebtorRelated]

structure Substitution where
  agreement : AgreementKey
  outgoing : String
  incoming : String
  decidedAt : Tick
  effectFrom : Option Tick
  deriving Repr

def Assumption.result (a : Assumption) (decision : Tick) (effective : Option Tick) : Substitution :=
  ⟨a.key, a.key.oldDebt.debtor, a.key.incomingDebtor, decision, effective⟩

def Assumption.directResult (a : Assumption) : Option Substitution :=
  if a.direct.established then some (a.result a.concluded.atTime (some a.concluded.atTime)) else none

inductive EffectStart where
  | default184 (applicableWithoutDivergence : Evidence)
  | different (atTime : Tick) (legallyDeterminedForThisDecision : Evidence)
  | unknown | disputed
  deriving Repr

def EffectStart.when (e : EffectStart) (a : Assumption) (when : Tick) : Option Tick := match e with
  | .default184 .yes => some a.concluded.atTime
  | .different t .yes => if a.concluded.atTime ≤ t && t ≤ when then some t else none
  | _ => none

structure Notification where
  agreement : AgreementKey
  document : String
  sender : String
  receiver : String
  received : Occurrence
  legalCommunicationOfThisAssumption : Evidence := .unknown
  afterConclusionAtSharedTick : Evidence := .unknown
  deriving Repr

def Notification.bound (n : Notification) (a : Assumption) (asOf : Tick) (source : String) : Guard := .all [
  .check "Mitteilung betrifft den genauen Vertrag und ging an dessen Gläubiger"
    (n.agreement == a.key && !n.document.isEmpty && n.receiver == a.key.oldDebt.creditor),
  n.received.observed asOf "Wirksamer Zugang der Mitteilung beim Gläubiger" [source],
  strictlyBefore source "Mitteilung geht nach Abschluss der vereinbarten Schuldübernahme zu"
    a.concluded.atTime n.received.atTime n.afterConclusionAtSharedTick,
  premise source "Der wirkliche Mitteilungsinhalt ist für diese konkrete Schuldübernahme rechtlich geeignet"
    n.legalCommunicationOfThisAssumption]

def Notification.ordinary (n : Notification) (a : Assumption) (asOf : Tick) : Guard := .all [
  n.bound a asOf noticeSource,
  .check "Mitteilung stammt entweder vom bisherigen Schuldner oder vom Übernehmer"
    (n.sender == a.key.oldDebt.debtor || n.sender == a.key.incomingDebtor)]

def Notification.beforeApproval (n : Notification) (answer : Occurrence) (atSharedTime : Evidence) (source : String) : Guard :=
  strictlyBefore source "Zugang der wirksamen Mitteilung liegt vor der Genehmigung" n.received.atTime answer.atTime atSharedTime

inductive DecisionKind where
  | approval | refusal
  deriving BEq, Repr

structure Decision where
  agreement : AgreementKey
  id : String
  byCreditor : String
  toParty : String
  kind : DecisionKind
  received : Occurrence
  legallyCommunicatesThisDecision : Evidence := .unknown
  afterContractAtSharedTick : Evidence := .unknown
  afterNotificationAtSharedTick : Evidence := .unknown
  deriving Repr

def Decision.common (d : Decision) (a : Assumption) (kind : DecisionKind) (source : String) : Guard := .all [
  .check "Erklärung betrifft genau diese Vertragsfassung und den Gläubiger, der diese Entscheidung erklärt"
    (d.agreement == a.key && !d.id.isEmpty && d.byCreditor == a.key.oldDebt.creditor && d.kind == kind),
  d.received.observed a.obligation.asOf "Rechtlich erheblicher Zugang der Gläubigerentscheidung" [source],
  strictlyBefore source "Gläubigerentscheidung geht nach Abschluss der in Bezug genommenen Vertragsfassung zu"
    a.concluded.atTime d.received.atTime d.afterContractAtSharedTick,
  premise source "Inhalt und Empfang dieser Erklärungsart sind für die konkrete Vertragsfassung rechtlich wirksam"
    d.legallyCommunicatesThisDecision]

def Decision.toEitherDebtor (d : Decision) (a : Assumption) : Guard :=
  .check "Erklärung ist dem einen oder anderen Teil der Übernahmevereinbarung zugegangen"
    (d.toParty == a.key.oldDebt.debtor || d.toParty == a.key.incomingDebtor)

inductive EarlierDecisionAtTick where
  | known (early late : String) (atTime : Tick) (correctForBoth : Evidence)
  | unknown | disputed
  deriving Repr

def EarlierDecisionAtTick.before (r : EarlierDecisionAtTick) (first second : Decision) (source : String) : Guard :=
  if first.received.atTime != second.received.atTime then
    .check "Zugang der einen Entscheidung liegt vor der anderen Entscheidung" (first.received.atTime < second.received.atTime)
  else match r with
    | .known earlier later time .yes =>
      if time != first.received.atTime then premise source "Reihenfolge der zugrunde liegenden Gläubigerentscheidungen ist offen" .unknown
      else if earlier == first.id && later == second.id && earlier != later then
        .check "Zeitgleich erfasste Entscheidungen stehen nachweislich in der bezeichneten Reihenfolge" true
      else if later == first.id && earlier == second.id && earlier != later then
        .check "Die bezeichnete andere Entscheidung ging zuerst zu" false
      else premise source "Die Reihenfolge gilt für andere Entscheidungskennungen" .unknown
    | .disputed | .known _ _ _ .disputed => premise source "Reihenfolge zeitgleich erfasster Entscheidungen ist streitig" .disputed
    | _ => premise source "Reihenfolge zeitgleich erfasster Entscheidungen bleibt offen" .unknown

inductive ChangeKind where
  | amendment (newVersion : String)
  | cancellation
  deriving Repr

structure Revision where
  agreement : AgreementKey
  kind : ChangeKind
  agreed : Occurrence
  bothPartiesLegallyAgreed : Evidence := .unknown
  beforeAssessmentAtSharedTick : Evidence := .unknown
  deriving Repr

def Revision.before (r : Revision) (a : Assumption) (time : Tick) : Guard := .all [
  .check "Änderung oder Aufhebung betrifft genau diese noch geprüfte Vertragsfassung" (r.agreement == a.key),
  r.agreed.observed time "Änderung beziehungsweise Aufhebung wurde tatsächlich vereinbart" [changeSource],
  .check "Die Vereinbarung stammt aus der Zeit des Vertrags oder danach" (a.concluded.atTime ≤ r.agreed.atTime),
  strictlyBefore changeSource "Die Änderung oder Aufhebung liegt vor der für diese Fassung geprüften Entscheidung"
    r.agreed.atTime time r.beforeAssessmentAtSharedTick,
  premise changeSource "Änderung oder Aufhebung ist für beide Parteien rechtlich vereinbart" r.bothPartiesLegallyAgreed,
  match r.kind with
  | .amendment version => .check "Die neu vereinbarte Fassung hat eine eigene Kennung" (!version.isEmpty && version != a.key.version)
  | .cancellation => .top]

structure Docket where
  assumption : Assumption
  revision : Record Revision := {}
  approval : Record Decision := {}
  refusal : Record Decision := {}
  orderedAtSharedTick : EarlierDecisionAtTick := .unknown
  effectStart : EffectStart := .unknown
  deriving Repr

def Docket.stillOperative (d : Docket) (time : Tick) : Guard :=
  .deny (d.revision.guard "Wirksame vorherige Aufhebung oder Änderung der geprüften Übernahmevereinbarung" [changeSource]
    (fun r => r.before d.assumption time))

def Docket.prefer (d : Docket) (r : Record Decision) (this : Decision) (source : String)
    (earlierValid : Decision → Guard) : Guard :=
  .deny (r.guard "Früher zugegangene und wirksame abweichende Entscheidung für dieselbe Vertragsfassung" [source] fun other =>
    .all [earlierValid other, d.orderedAtSharedTick.before other this source])

structure TimeDemand where
  agreement : AgreementKey
  id : String
  sender : String
  receiver : String
  received : Occurrence
  firstAfter : Option Tick := none
  fixedAndLegallyQualified : Evidence := .unknown
  demandsDecisionAboutThisAssumption : Evidence := .unknown
  deriving Repr

def TimeDemand.relevant (q : TimeDemand) (a : Assumption) (asOf : Tick) : Guard := .all [
  .check "Der bisherige Schuldner oder Übernehmer fordert den richtigen Gläubiger für genau diese Vertragsfassung auf"
    (q.agreement == a.key && !q.id.isEmpty && q.receiver == a.key.oldDebt.creditor &&
      (q.sender == a.key.oldDebt.debtor || q.sender == a.key.incomingDebtor)),
  q.received.observed asOf "Zugang der Aufforderung zur Genehmigungserklärung beim Gläubiger" [demandSource],
  .check "Aufforderung richtet sich auf eine bereits zustande gekommene Vereinbarung" (a.concluded.atTime ≤ q.received.atTime),
  premise demandSource "Erklärung ist das rechtlich zugeordnete Verlangen nach einer Entscheidung zur Genehmigung"
    q.demandsDecisionAboutThisAssumption,
  premise demandSource "Der Auffordernde hat eine rechtlich wirksame Frist bestimmt" q.fixedAndLegallyQualified]

def TimeDemand.boundary (q : TimeDemand) : Guard :=
  match q.firstAfter with
  | some t =>
    if q.received.atTime < t then .check s!"Erster Zeitpunkt nach Ablauf der gesetzten Frist liegt bei t={t}" true
    else premise demandSource "Die gesetzte Grenze steht zeitlich im Widerspruch zum Zugang der konkreten Aufforderung" .disputed
  | none => premise demandSource "Das rechtlich beurteilte Ende der in dieser Aufforderung gesetzten Frist bleibt offen" .unknown

structure Ordinary where
  docket : Docket
  notice : Record Notification := {}
  demand : Record TimeDemand := {}
  section416DoesNotApply : Evidence := .unknown
  internalDutyInDoubt : Evidence := .unknown
  internalAgreementStillRelevant : Evidence := .unknown
  deriving Repr

def Ordinary.base (f : Ordinary) (source : String) : Guard := .all [
  f.docket.assumption.betweenDebtors source,
  premise source "Die Hypotheken-Sonderregel für den beurteilten Grundstückserwerb greift nicht" f.section416DoesNotApply]

def Ordinary.notified (f : Ordinary) : Guard :=
  let a := f.docket.assumption
  f.notice.guard "Nachricht an den Gläubiger über die konkrete vereinbarte Übernahme" [noticeSource]
    (fun n => n.ordinary a a.obligation.asOf)

def Ordinary.noticePrecedes (f : Ordinary) (d : Decision) : Guard :=
  f.notice.guard "Wirksame Mitteilung vor der konkret zu prüfenden Genehmigung" [noticeSource] fun n => .all [
    n.ordinary f.docket.assumption d.received.atTime,
    n.beforeApproval d.received d.afterNotificationAtSharedTick noticeSource]

def Ordinary.outsideDemandBefore (f : Ordinary) (time : Tick) : Guard :=
  let applicable := f.demand.guard "Wirksame Aufforderung vor der geprüften Gläubigerentscheidung" [demandSource]
    (fun q => q.relevant f.docket.assumption time)
  .any [.deny applicable, match f.demand.selected with
    | some q => .all [q.relevant f.docket.assumption time, q.boundary,
        match q.firstAfter with
        | some limit => .check "Erklärung ist bis zum Ablauf der konkret gesetzten Frist zugegangen" (time < limit)
        | none => premise demandSource "Fristwahrung ist offen" .unknown]
    | none => .bottom]

def Ordinary.approvalCandidate (f : Ordinary) (d : Decision) : Guard :=
  let a := f.docket.assumption
  .all [d.common a .approval consentSource, d.toEitherDebtor a, f.noticePrecedes d,
    f.docket.stillOperative d.received.atTime, f.outsideDemandBefore d.received.atTime]

def Ordinary.refusalCandidate (f : Ordinary) (d : Decision) : Guard :=
  let a := f.docket.assumption
  .all [d.common a .refusal refusedSource, d.toEitherDebtor a, f.docket.stillOperative d.received.atTime,
    f.outsideDemandBefore d.received.atTime]

def Ordinary.approved (f : Ordinary) : Guard := .all [
  f.base consentSource,
  f.docket.approval.guard "Für genau die aktuelle Vertragsfassung wirksame Genehmigung" [consentSource] fun d => .all [
    f.approvalCandidate d, f.docket.prefer f.docket.refusal d consentSource f.refusalCandidate]]

def Ordinary.refused (f : Ordinary) : Guard := .all [
  f.base refusedSource,
  f.docket.refusal.guard "Ausdrückliche wirksame Verweigerung dieser Übernahmevereinbarung" [refusedSource] fun d => .all [
    f.refusalCandidate d, f.docket.prefer f.docket.approval d refusedSource f.approvalCandidate]]

def Ordinary.demandEffective (f : Ordinary) : Guard :=
  let a := f.docket.assumption
  f.demand.guard "Wirksame Fristsetzung zur konkreten Genehmigung" [demandSource]
    (fun q => .all [q.relevant a a.obligation.asOf, q.boundary])

def Ordinary.silenceCountsAsRefusal (f : Ordinary) : Guard := .all [
  f.base silenceSource, f.demandEffective, .deny f.approved, .deny f.refused,
  match f.demand.selected with
  | some q => match q.firstAfter with
    | some t => .all [
        .check s!"Für diese Aufforderung gesetzte Frist ist bei der Bewertung abgelaufen (t={t})"
          (t ≤ f.docket.assumption.obligation.asOf),
        f.docket.stillOperative t]
    | none => premise silenceSource "Fristablauf für die gesetzte Erklärungsfrist ist offen" .unknown
  | none => premise silenceSource "Maßgebliche Aufforderung mit Fristbeginn und Fristgrenze ist offen" .unknown]

def Ordinary.noApprovalByDeadline (f : Ordinary) : Guard := .all [
  f.base silenceSource, f.demandEffective, .deny f.approved,
  match f.demand.selected.bind (·.firstAfter) with
  | some t => .all [
      .check "Die rechtlich bestimmte Frist ist im Bewertungszeitpunkt abgelaufen" (t ≤ f.docket.assumption.obligation.asOf),
      f.docket.stillOperative t]
  | none => premise silenceSource "Rechtlich einschlägiger Fristablauf bleibt offen" .unknown]

def Ordinary.pending (f : Ordinary) : Guard := .all [
  f.base consentSource, f.docket.stillOperative f.docket.assumption.obligation.asOf,
  .deny f.approved, .deny f.refused, .deny f.noApprovalByDeadline]

def Ordinary.internalDuty (f : Ordinary) (rejected : Bool) : Guard :=
  let source := if rejected then deniedDutySource else interimDutySource
  .all [f.base source, if rejected then .any [f.refused, f.noApprovalByDeadline] else f.pending,
    premise source "Die im Zweifel interne Befriedigungspflicht des Übernehmers ist nach Auslegung belegt" f.internalDutyInDoubt,
    premise source "Diese interne Vereinbarung besteht für den geprüften Ausschnitt fort" f.internalAgreementStillRelevant]

def Ordinary.substitution (f : Ordinary) : Option Substitution := do
  if !f.approved.established then none else
    let d ← f.docket.approval.selected
    let a := f.docket.assumption
    pure (a.result d.received.atTime (f.docket.effectStart.when a d.received.atTime))

structure SecuredLand where
  agreement : AgreementKey
  parcel : String
  mortgage : String
  acquiredFromOutgoingDebtor : Evidence := .unknown
  coversThisOldDebtOnThisParcel : Evidence := .unknown
  isMortgageWithin416 : Evidence := .unknown
  deriving Repr

def SecuredLand.applies (l : SecuredLand) (a : Assumption) : Guard := .all [
  a.betweenDebtors salesNoticeSource,
  .check "Grundstück, Hypothek und Assumptionsversion identifizieren dasselbe Schuldverhältnis"
    (l.agreement == a.key && !l.parcel.isEmpty && !l.mortgage.isEmpty),
  premise salesNoticeSource "Beteiligte sind der Erwerber als Übernehmer und der Veräußerer als bisheriger Schuldner"
    l.acquiredFromOutgoingDebtor,
  premise salesNoticeSource "Die Hypothek besteht für diese Altverbindlichkeit an genau diesem Grundstück"
    l.coversThisOldDebtOnThisParcel,
  premise salesNoticeSource "Die dingliche Sicherheit ist rechtlich eine von § 416 erfasste Hypothek"
    l.isMortgageWithin416]

structure TitleEntry where
  agreement : AgreementKey
  parcel : String
  enteredOwner : String
  registered : Occurrence
  ownershipLegallyRecorded : Evidence := .unknown
  deriving Repr

def TitleEntry.applies (r : TitleEntry) (l : SecuredLand) (a : Assumption) (asOf : Tick) : Guard := .all [
  .check "Eintragung betrifft Erwerber, Grundstück und beurteilten Erwerb"
    (r.agreement == a.key && r.parcel == l.parcel && r.enteredOwner == a.key.incomingDebtor),
  r.registered.observed asOf "Erwerber ist als Eigentümer im Grundbuch eingetragen" [registeredSource],
  premise registeredSource "Tatsächliche Eintragung ist rechtlich Eigentumsumschreibung für genau diesen Erwerb" r.ownershipLegallyRecorded]

structure LandNotification where
  notice : Notification
  text : Form.DeclarationFacts
  textBindsSameNotice : Evidence := .unknown
  buyerStillShownAsOwner : Evidence := .unknown
  receivedAfterRegisterEntryAtSharedTick : Evidence := .unknown
  mentionsSubstitutionOnSilence : Evidence := .unknown
  warnsOfSixMonthRefusalWindow : Evidence := .unknown
  firstRelevantNoticeForFiction : Evidence := .unknown
  deriving Repr

def LandNotification.registration (n : LandNotification) (r : TitleEntry) (l : SecuredLand) (a : Assumption) : Guard :=
  .all [r.applies l a n.notice.received.atTime,
    strictlyBefore registeredSource "Grundbucheintragung als Eigentümer liegt vor der zugeordneten Mitteilung"
      r.registered.atTime n.notice.received.atTime n.receivedAfterRegisterEntryAtSharedTick,
    premise registeredSource "Die positive Eigentümereintragung betrifft den Erwerber im Zeitpunkt dieser Mitteilung"
      n.buyerStillShownAsOwner]

def LandNotification.form (n : LandNotification) : Guard := .all [
  premise textFormSource "Die beurteilte Textform gehört zu genau der tatsächlich zugegangenen Erklärung" n.textBindsSameNotice,
  Form.textForm { declarations := .single n.text }]

def LandNotification.warning (n : LandNotification) : Guard := .all [
  premise warningSource "Die Mitteilung erklärt, dass der Übernehmer ohne Verweigerung an die Stelle des bisherigen Schuldners tritt"
    n.mentionsSubstitutionOnSilence,
  premise warningSource "Die Mitteilung benennt die sechsmonatige Frist für die Erklärung der Verweigerung"
    n.warnsOfSixMonthRefusalWindow]

inductive MonthsBoundary where
  | assessed (agreement : AgreementKey) (notice : String) (actualReceipt firstAfter : Tick)
      (firstAfterLegallyCorrect : Evidence)
  | calendar (received observedThrough : AvoidanceGrounds.Moment) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays := [])
  | unknown | disputed
  deriving Repr

def MonthsBoundary.forNotice (b : MonthsBoundary) (a : Assumption) (n : LandNotification) : Option Tick × Guard :=
  let openLimit := premise sixMonthSource "Gesetzliche Sechsmonatsgrenze für den wirklich zugegangenen Mitteilungsvorgang ist offen" .unknown
  match b with
  | .assessed key id received firstAfter legal =>
    if key != a.key || id != n.notice.document || received != n.notice.received.atTime then
      (none, openLimit)
    else if legal == .yes && received < firstAfter then
      (some firstAfter, premise sixMonthSource "Der erste Zeitpunkt nach dem gesetzlichen Fristablauf ist für diesen Zugang rechtlich bestimmt" legal)
    else if legal == .disputed || legal == .yes then
      (none, premise sixMonthSource "Rechtlich bezeugte Fristgrenzen sind widersprüchlich oder zeitlich unvereinbar" .disputed)
    else (none, openLimit)
  | .calendar received asOf purpose holidays =>
    if received.tick? != some n.notice.received.atTime || asOf.tick? != some a.obligation.asOf then (none, openLimit)
    else match (Deadlines.evaluate .statute (.period received.day .event (.months 6) purpose) holidays).firstAfter? with
    | none => (none, openLimit)
    | some day =>
      let endAt : AvoidanceGrounds.Moment := ⟨day, 0⟩
      match endAt.tick? with
      | none => (none, openLimit)
      | some boundary => (some boundary, .fact
          (s!"Sechs Monate ab rechtserheblichem Empfang. Erster Tag nach Ablauf ist {Deadlines.dateText day}")
          .yes [sixMonthSource, Deadlines.eventSource, Deadlines.monthsSource, Deadlines.clipSource])
  | .unknown => (none, openLimit)
  | .disputed => (none, premise sixMonthSource "Die rechtlich einschlägige Sechsmonatsgrenze ist streitig" .disputed)

structure BuyerDemand where
  agreement : AgreementKey
  parcel : String
  buyer : String
  seller : String
  received : Occurrence
  specificallyDemandsNotification : Evidence := .unknown
  deriving Repr

structure Land where
  docket : Docket
  security : SecuredLand
  title : Record TitleEntry := {}
  notice : Record LandNotification := {}
  term : MonthsBoundary := .unknown
  buyerDemand : Record BuyerDemand := {}
  registeredBuyerAtAssessment : Evidence := .unknown
  internalDutyInDoubt : Evidence := .unknown
  internalAgreementStillRelevant : Evidence := .unknown
  deriving Repr

def Land.registration (f : Land) (n : LandNotification) : Guard :=
  f.title.guard "Eigentümereintragung vor wirksamer Mitteilung" [registeredSource]
    (fun record => n.registration record f.security f.docket.assumption)

def Land.noticeFor (f : Land) (n : LandNotification) (asOf : Tick) : Guard :=
  let a := f.docket.assumption
  .all [f.security.applies a, n.notice.bound a asOf salesNoticeSource,
    .check "Mitteilung an den Gläubiger stammt vom Veräußerer des Grundstücks" (n.notice.sender == a.key.oldDebt.debtor),
    f.registration n, n.form, n.warning]

def Land.notified (f : Land) : Guard :=
  f.notice.guard "Zugeordnete Mitteilung des Veräußerers an den Gläubiger" [salesNoticeSource]
    (fun n => f.noticeFor n f.docket.assumption.obligation.asOf)

def Land.fictionLimit (f : Land) : Option Tick × Guard :=
  match f.notice.selected with
  | none => (none, premise sixMonthSource "Tatsächliche und rechtlich einschlägige Mitteilung wurde noch nicht zugeordnet" .unknown)
  | some n =>
    let a := f.docket.assumption
    let (t, justified) := f.term.forNotice a n
    (t, .all [f.noticeFor n a.obligation.asOf, justified,
      premise sixMonthSource "Belegt ist der erste rechtlich einschlägige Empfang für die Sechsmonatsfrist"
        n.firstRelevantNoticeForFiction])

def Land.noticePrecedes (f : Land) (d : Decision) : Guard :=
  f.notice.guard "Maßgebliche wirksame Mitteilung des Veräußerers vor Genehmigung" [salesNoticeSource] fun n => .all [
    f.noticeFor n d.received.atTime,
    n.notice.beforeApproval d.received d.afterNotificationAtSharedTick salesNoticeSource]

def Land.approvalCandidate (f : Land) (d : Decision) : Guard :=
  let a := f.docket.assumption
  .all [d.common a .approval salesNoticeSource, d.toEitherDebtor a, f.noticePrecedes d, f.docket.stillOperative d.received.atTime]

def Land.refusalCandidate (f : Land) (d : Decision) : Guard :=
  let a := f.docket.assumption
  .all [d.common a .refusal sellerRefusalSource,
    .check "Verweigerung ist gerade dem Veräußerer als altem Schuldner rechtlich zugegangen" (d.toParty == a.key.oldDebt.debtor),
    f.docket.stillOperative d.received.atTime]

def Land.timelyForLimit (f : Land) (time : Tick) : Guard :=
  let applicable := f.notice.guard "Wirksame Mitteilung lag spätestens bei der Erklärung vor" [sixMonthSource]
    (fun n => f.noticeFor n time)
  let atFirstReceipt := f.notice.guard "Die Erklärung fällt auf die Zeitmarke des erstmaligen wirksamen Empfangs"
    [sixMonthSource] fun n => .all [
    f.noticeFor n time,
    .check "Erklärung und erster Zugang sind der gemeinsamen Zeitmarke zugeordnet" (n.notice.received.atTime == time),
    premise sixMonthSource "Es ist der erste rechtlich maßgebliche Empfang und die Sechsmonatsfrist kann in derselben Zeitmarke noch nicht abgelaufen sein"
      n.firstRelevantNoticeForFiction]
  .any [.deny applicable, atFirstReceipt,
    match f.fictionLimit with
    | (some t, supported) => .all [supported, .check s!"Erklärung geht vor dem ersten Zeitpunkt nach dem Fristende t={t} zu" (time < t)]
    | (none, status) => .all [status, premise sixMonthSource "Fristwahrung ist mangels wirksamer Zeitgrenze offen" .unknown]]

def Land.approvalTimely (f : Land) (d : Decision) : Guard := .all [
  f.approvalCandidate d, f.timelyForLimit d.received.atTime]

def Land.refusalTimely (f : Land) (d : Decision) : Guard := .all [
  f.refusalCandidate d, f.timelyForLimit d.received.atTime]

def Land.approved (f : Land) : Guard := .all [
  f.security.applies f.docket.assumption,
  f.docket.approval.guard "Tatsächliche rechtzeitig zugegangene Genehmigung der Grundstücksschuldübernahme" [salesNoticeSource] fun d => .all [
    f.approvalTimely d, f.docket.prefer f.docket.refusal d salesNoticeSource f.refusalTimely]]

def Land.refused (f : Land) : Guard := .all [
  f.security.applies f.docket.assumption,
  f.docket.refusal.guard "Wirksam verweigerte Genehmigung gegenüber dem Veräußerer" [sellerRefusalSource] fun d => .all [
    f.refusalTimely d, f.docket.prefer f.docket.approval d sellerRefusalSource f.approvalTimely]]

def Land.fiction (f : Land) : Guard :=
  let a := f.docket.assumption
  let (t, valid) := f.fictionLimit
  .all [f.security.applies a, f.notified, valid, .deny f.approved, .deny f.refused,
    match t with
    | some boundary => .all [
      .check s!"Seit dem wirksamen Mitteilungsempfang ist die Sechsmonatsfrist abgelaufen (t={boundary})"
        (boundary ≤ a.obligation.asOf), f.docket.stillOperative boundary]
    | none => premise sixMonthSource "Beobachtbarer Ablauf der Sechsmonatsfrist ist offen" .unknown]

def Land.approvedByLimit (f : Land) : Guard :=
  let a := f.docket.assumption
  let (t, valid) := f.fictionLimit
  .all [f.security.applies a, f.notified, valid,
    match t with
    | none => premise sixMonthSource "Der maßgebliche Fristablauf für die Grundstücksschuldübernahme ist offen" .unknown
    | some boundary => .all [
      .check "Sechs Monate sind seit dem belegten Empfang verstrichen" (boundary ≤ a.obligation.asOf),
      .any [f.approved, .all [
        f.docket.stillOperative boundary,
        .deny (f.docket.refusal.guard "Wirksame Verweigerung gegenüber dem Veräußerer vor sechsmonatigem Fristablauf" [sellerRefusalSource] fun d =>
          .all [f.refusalCandidate d, .check "Erklärung ging vor der Fiktionsgrenze zu" (d.received.atTime < boundary)])]]]]

def Land.pending (f : Land) : Guard :=
  let a := f.docket.assumption
  .all [f.security.applies a, f.docket.stillOperative a.obligation.asOf,
    .deny f.approved, .deny f.refused, .deny f.approvedByLimit]

def Land.internalDuty (f : Land) (rejected : Bool) : Guard :=
  let source := if rejected then deniedDutySource else interimDutySource
  .all [f.security.applies f.docket.assumption,
    if rejected then f.refused else f.pending,
    premise source "Für diesen Grundstückserwerb greift die interne Pflicht des Übernehmers im geprüften Zweifelsfall"
      f.internalDutyInDoubt,
    premise source "Die interne Vereinbarung besteht für den geprüften Ausschnitt fort" f.internalAgreementStillRelevant]

def Land.substitution (f : Land) : Option Substitution := do
  let time ←
    if f.approved.established then f.docket.approval.selected.map (·.received.atTime)
    else if f.fiction.established then f.fictionLimit.1
    else none
  let a := f.docket.assumption
  pure (a.result time (f.docket.effectStart.when a time))

def Land.buyerEntitledToReport (f : Land) : Guard :=
  let a := f.docket.assumption
  .all [f.security.applies a,
    f.title.guard "Eigentümereintragung für die vom Käufer verlangte Mitteilung" [noticeDutySource]
      (fun r => r.applies f.security a a.obligation.asOf),
    premise noticeDutySource "Der Käufer steht weiterhin als Eigentümer im Grundbuch"
      f.registeredBuyerAtAssessment,
    f.buyerDemand.guard "Tatsächliches Mitteilungsverlangen des Käufers" [noticeDutySource] fun d => .all [
      .check "Verlangen betrifft denselben Vertrag, Erwerber, Veräußerer und Grundstück"
        (d.agreement == a.key && d.parcel == f.security.parcel && d.buyer == a.key.incomingDebtor &&
          d.seller == a.key.oldDebt.debtor),
      d.received.observed a.obligation.asOf "Mitteilungsverlangen ging dem Veräußerer tatsächlich zu" [noticeDutySource],
      .check "Mitteilungsverlangen ist mit oder nach Abschluss des konkreten Vertrags belegt" (a.concluded.atTime ≤ d.received.atTime),
      premise noticeDutySource "Der rechtliche Inhalt verlangt die Mitteilung dieser Schuldübernahme" d.specificallyDemandsNotification]]

def Land.mustInformBuyerOfDecision (f : Land) : Guard :=
  .all [f.security.applies f.docket.assumption, .any [f.approved, f.approvedByLimit, f.refused]]

private def finding (a : Assumption) (id outcome : String) (refs : List String) (guard : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨id, refs, a.key.label, outcome, guard, if guard.established then event else none⟩

private def resultText (result : Option Substitution) : String := match result with
  | none => "Zeit und Reichweite des Schuldnerwechsels sind im angegebenen Fall zu prüfen."
  | some transfer => match transfer.effectFrom with
    | some start =>
        s!"{transfer.incoming} tritt für diese Verbindlichkeit an die Stelle von {transfer.outgoing}. Entscheidungszeitpunkt t={transfer.decidedAt}, rechtlicher Wirkungsbeginn t={start}."
    | none =>
        s!"Die Entscheidung bei t={transfer.decidedAt} trägt den Schuldnerwechsel von {transfer.outgoing} zu {transfer.incoming}. Der rechtliche Wirkungsbeginn bleibt offen."

def Assumption.directRules (a : Assumption) : List (Branch String) :=
  [finding a "direct-contract-substitutes-debtor" (resultText a.directResult) [directSource] a.direct (some a.concluded.atTime)]

def Ordinary.rules (f : Ordinary) : List (Branch String) :=
  let a := f.docket.assumption
  let effective := f.demand.selected.bind (·.firstAfter)
  [finding a "pending-assumption-needs-creditor-approval" "Die schuldnerseitig vereinbarte Übernahme wartet auf die Genehmigung des Gläubigers."
      [consentSource] f.pending,
   finding a "valid-notification-of-ordinary-assumption" "Bisheriger Schuldner oder Übernehmer hat dem Gläubiger diese Schuldübernahme wirksam mitgeteilt."
      [noticeSource] (.all [f.base noticeSource, f.notified]) (f.notice.selected.map (·.received.atTime)),
   finding a "actual-ordinary-approval-substitutes-debtor" (resultText f.substitution)
      [consentSource, noticeSource] f.approved (f.docket.approval.selected.map (·.received.atTime)),
   finding a "parties-may-revise-unapproved-agreement" "Solange die Vereinbarung besteht und der Genehmigung bedarf, können die Parteien sie ändern oder aufheben."
      [changeSource] f.pending,
   finding a "ordinary-refusal-treats-assumption-as-not-effected" "Die ausdrückliche beachtliche Verweigerung bewirkt, dass diese Schuldübernahme als nicht erfolgt gilt."
      [refusedSource] f.refused (f.docket.refusal.selected.map (·.received.atTime)),
   finding a "valid-demand-sets-exclusive-approval-limit" "Die wirksame Aufforderung bestimmt die für die Genehmigung maßgebliche Grenze."
      [demandSource] (.all [f.base demandSource, f.demandEffective]) effective,
   finding a "no-timely-approval-counts-as-refusal" "Der rechtlich bestimmte Fristablauf ohne Genehmigung und ohne früher festgestellte ausdrückliche Verweigerung trägt die gesetzliche Verweigerungsfiktion."
      [silenceSource] f.silenceCountsAsRefusal effective,
   finding a "assumption-denied-by-deadline" "Spätestens bei Ablauf der maßgeblichen Frist ist die Schuldübernahme mangels Genehmigung im geprüften Ausschnitt verweigert."
      [silenceSource, refusedSource] f.noApprovalByDeadline effective,
   finding a "internal-duty-pending-creditor-decision" "Der Übernehmer schuldet dem bisherigen Schuldner im geprüften Zweifelsfall die rechtzeitige Befriedigung des Gläubigers."
      [interimDutySource] (f.internalDuty false),
   finding a "internal-duty-continues-upon-refusal" "Auch nach Verweigerung besteht im geprüften Zweifelsfall die interne Pflicht zur rechtzeitigen Gläubigerbefriedigung."
      [deniedDutySource] (f.internalDuty true)]

def Land.rules (f : Land) : List (Branch String) :=
  let a := f.docket.assumption
  let selected := f.notice.selected
  let condition (label : String) (src : String) (qualifies : LandNotification → Guard) :=
    .all [f.security.applies a, f.notice.guard label [src] qualifies]
  [finding a "valid-seller-notification-of-mortgage-assumption" "Der Gläubiger erhielt die gesetzlich erforderliche Mitteilung des Veräußerers."
      [salesNoticeSource] f.notified (selected.map (·.notice.received.atTime)),
   finding a "actual-mortgage-assumption-approval" (resultText f.substitution)
      [salesNoticeSource, consentSource] f.approved (f.docket.approval.selected.map (·.received.atTime)),
   finding a "deemed-mortgage-assumption-approval" (resultText f.substitution)
      [sixMonthSource] f.fiction f.fictionLimit.1,
   finding a "mortgage-assumption-approved-by-six-month-limit" "Spätestens am gesetzlichen Sechsmonatsrand ist die Schuldübernahme genehmigt. Ein früherer tatsächlicher Genehmigungszeitpunkt bleibt gesondert."
      [sixMonthSource] f.approvedByLimit f.fictionLimit.1,
   finding a "timely-refusal-to-seller-excludes-transfer" "Die zuständige Gläubigerentscheidung verweigert die Genehmigung gegenüber dem Veräußerer. Diese Schuldübernahme gilt als nicht erfolgt."
      [sellerRefusalSource, refusedSource] f.refused (f.docket.refusal.selected.map (·.received.atTime)),
   finding a "ordinary-demand-deadline-not-applicable-to-mortgage-assumption" "Bei diesem Grundstückserwerb greift die gesetzliche Sechsmonatsregel. Die besondere Aufforderungsfrist nach § 415 Absatz 2 Satz 2 ist verdrängt."
      [displacedSource] (f.security.applies a),
   finding a "notification-after-buyers-title-entry" "Die maßgebliche Mitteilung folgte auf die Eintragung dieses Erwerbers als Eigentümer im Grundbuch."
      [registeredSource] (condition "Einschlägige Mitteilung und zeitlich passende Eigentümereintragung" registeredSource
        (fun n => .all [n.notice.bound a a.obligation.asOf registeredSource, f.registration n])),
   finding a "mortgage-notice-text-form" "Die mitgeteilte Schuldübernahme ist für das konkret zugegangene Dokument in Textform belegt."
      [textFormSource] (condition "Zugeordnete Textform der Mitteilung" textFormSource
        (fun n => .all [n.notice.bound a a.obligation.asOf textFormSource, n.form])),
   finding a "mortgage-notice-refusal-warning" "Die Mitteilung nennt Frist und Schuldnerwechsel bei ausbleibender Verweigerung."
      [warningSource] (condition "Zugeordneter konkreter Hinweis auf Frist und Schuldnerwechsel" warningSource
        (fun n => .all [n.notice.bound a a.obligation.asOf warningSource, n.warning])),
   finding a "seller-must-notify-at-buyers-request" "Der Veräußerer muss auf das beachtliche Verlangen dieses Erwerbers den Gläubiger von der Schuldübernahme benachrichtigen."
      [noticeDutySource] f.buyerEntitledToReport,
   finding a "seller-must-inform-buyer-after-determined-creditor-decision" "Nach feststehender Erteilung oder Verweigerung der Genehmigung muss der Veräußerer diesen Erwerber benachrichtigen."
      [informDutySource] f.mustInformBuyerOfDecision,
   finding a "mortgage-contract-parties-may-revise-unapproved-agreement" "Vor Genehmigung können die Parteien die noch bestehende konkrete Vereinbarung ändern oder aufheben."
      [changeSource] f.pending,
   finding a "mortgage-assumption-pending-internal-duty" "Beim noch nicht genehmigten Grundstückserwerb kann der Übernehmer dem Schuldner im bezeugten Zweifelsfall die rechtzeitige Befriedigung schulden."
      [interimDutySource] (f.internalDuty false),
   finding a "mortgage-assumption-refused-internal-duty" "Die Verweigerung beendet im bezeugten Zweifelsfall die interne Pflicht des Übernehmers zur Befriedigung des Gläubigers nicht."
      [deniedDutySource] (f.internalDuty true)]

theorem Ordinary.substitutionRequiresSupportedApproval (f : Ordinary) (s : Substitution)
    (derived : f.substitution = some s) : f.approved.Holds true := by
  apply (Guard.established_iff _ true).mp
  by_cases approved : f.approved.established = true
  · exact approved
  · simp [Ordinary.substitution, approved] at derived

theorem Land.substitutionRequiresSupportedActualOrDeemedApproval (f : Land) (s : Substitution)
    (derived : f.substitution = some s) : f.approved.Holds true ∨ f.fiction.Holds true := by
  by_cases approved : f.approved.established = true
  · exact .inl ((Guard.established_iff _ true).mp approved)
  · by_cases deemed : f.fiction.established = true
    · exact .inr ((Guard.established_iff _ true).mp deemed)
    · simp [Land.substitution, approved, deemed] at derived

namespace Examples

private def dated (label : String) (atTime : Tick) : Occurrence := ⟨label, atTime, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def debt : CreditorDefault.Performance := ⟨"Zahlungsanspruch K", "Zahlungsbetrag", "Schuldverhältnis K", "Dora", "Eva"⟩
private def key : AgreementKey := ⟨debt, "Felix", "Übernahmevertrag H", "Fassung A"⟩
private def matter : PerformancePlaceAndTime.Case := ⟨debt, dated "Entstehung der Altverbindlichkeit" 5, 70, .yes, .yes⟩

private def assumption : Assumption := ⟨matter, key, dated "Vertragsschluss t15" 15, .outgoingAndIncoming, .yes, .yes⟩
private def direct : Assumption := { assumption with path := .creditorAndIncoming }

private def docket : Docket := ⟨assumption, absent, absent, absent, .unknown, .default184 .yes⟩
private def notice : Notification :=
  ⟨key, "Dokument M1", "Dora", "Eva", dated "Zugang der Mitteilung t25" 25, .yes, .unknown⟩
private def accept : Decision :=
  ⟨key, "Genehmigung G1", "Eva", "Felix", .approval, dated "Wirksame Genehmigung t35" 35, .yes, .unknown, .unknown⟩
private def reject : Decision :=
  ⟨key, "Verweigerung R1", "Eva", "Dora", .refusal, dated "Wirksame Verweigerung t32" 32, .yes, .unknown, .unknown⟩
private def demand : TimeDemand :=
  ⟨key, "Aufforderung A", "Felix", "Eva", dated "Aufforderung t24" 24, some 45, .yes, .yes⟩
private def revised : Revision :=
  ⟨key, .amendment "Fassung B", dated "Materielle Änderung der Vereinbarung" 28, .yes, .unknown⟩

private def ordinary : Ordinary := ⟨docket, recorded notice, absent, .yes, .yes, .yes⟩
private def approved : Ordinary := { ordinary with docket := { docket with approval := recorded accept } }
private def refused : Ordinary := { ordinary with docket := { docket with refusal := recorded reject } }
private def elapsed : Ordinary := { ordinary with demand := recorded demand }

private def security : SecuredLand := ⟨key, "Kataster Süd Blatt 411", "Hypothek HP", .yes, .yes, .yes⟩
private def title : TitleEntry :=
  ⟨key, security.parcel, "Felix", dated "Tatsächliche Eintragung als Eigentümer t31" 31, .yes⟩
private def text : Form.DeclarationFacts :=
  { readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
    personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def landNotice : LandNotification :=
  ⟨{ notice with received := dated "Zugang nach Eintragung t35" 35 },
    text, .yes, .yes, .unknown, .yes, .yes, .yes⟩
private def term : MonthsBoundary := .assessed key landNotice.notice.document 35 65 .yes
private def askedBuyer : BuyerDemand :=
  ⟨key, security.parcel, "Felix", "Dora", dated "Konkretes Verlangen des Käufers" 33, .yes⟩
private def land : Land :=
  ⟨docket, security, recorded title, recorded landNotice, term, recorded askedBuyer, .yes, .yes, .yes⟩
private def landAccept : Decision := { accept with received := dated "Genehmigung nach Mitteilung t45" 45 }
private def landReject : Decision := { reject with received := dated "Verweigerung vor Fristablauf t64" 64 }

private def approvalAtFirstReceipt : Land :=
  { land with
    docket := { docket with approval := recorded { landAccept with
      received := dated "Genehmigung nach Mitteilung an derselben Zeitmarke" 35
      afterNotificationAtSharedTick := .yes } }
    term := .unknown }

private abbrev date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d
private def midnight (d : Deadlines.Date) : AvoidanceGrounds.Moment := ⟨d, 0⟩
private def tick (d : Deadlines.Date) : Tick := (midnight d).tick?.getD 0

private def calendarLand (asOf : Deadlines.Date) : Land :=
  { land with
    docket := { docket with assumption := { assumption with
      obligation := { matter with created := dated "Altverbindlichkeit" (tick (date 2023 8 1)), asOf := tick asOf }
      concluded := dated "Erwerbsvertrag" (tick (date 2023 8 2)) } }
    buyerDemand := absent
    title := recorded { title with registered := dated "Eintragung" (tick (date 2023 8 30)) }
    notice := recorded { landNotice with notice := { notice with received := dated "Tatsächlicher Empfang" (tick (date 2023 8 31)) } }
    term := .calendar (midnight (date 2023 8 31)) (midnight asOf) .other }

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem creditorContractAndDebtorContractHaveDifferentLegalTriggers :
  direct.direct.established ∧ (direct.directResult.map (·.effectFrom)) = some (some 15) ∧
  assumption.direct.established false ∧ ordinary.pending.established ∧ ordinary.notified.established ∧
  (ordinary.substitution.isNone) ∧
  ({ direct with meantSubstitutionOfDebtor := .no }).direct.established false ∧
  unresolved ({ ordinary with section416DoesNotApply := .unknown }).pending := by decide

theorem actualApprovalUsesTheCorrectPriorNoticeAndKeepsRetroactivityDistinct :
  approved.approved.established ∧ (approved.substitution.map (·.decidedAt)) = some 35 ∧
  (approved.substitution.map (·.effectFrom)) = some (some 15) ∧
  (({ approved with docket := { approved.docket with effectStart := .unknown } }).substitution.map Substitution.effectFrom) = some none ∧
  ({ approved with notice := recorded { notice with sender := "Felix" } }).approved.established ∧
  ({ approved with notice := recorded { notice with sender := "Dritter" } }).approved.established false ∧
  ({ approved with notice := recorded { notice with received := dated "Erst danach zugestellt" 37 } }).approved.established false ∧
  ({ approved with docket := { approved.docket with revision := recorded revised } }).approved.established false ∧
  ({ approved with docket := { approved.docket with revision := recorded { revised with agreed := dated "Spätere Änderung" 51 } } }).approved.established := by decide

theorem declaredRefusalInternalDutyAndDeadlineAreSeparate :
  refused.refused.established ∧ (refused.internalDuty true).established ∧ (ordinary.internalDuty false).established ∧
  ({ refused with internalDutyInDoubt := .no }).refused.established ∧
  (({ refused with internalDutyInDoubt := .no }).internalDuty true).established false ∧
  elapsed.demandEffective.established ∧ elapsed.silenceCountsAsRefusal.established ∧
  ({ elapsed with docket := { docket with approval := recorded { accept with received := dated "Nach Ablauf" 45 } } }).silenceCountsAsRefusal.established ∧
  ({ elapsed with docket := { docket with approval := recorded { accept with received := dated "Noch fristgerecht" 44 } } }).approved.established ∧
  unresolved ({ elapsed with docket := { docket with approval := {} } }).silenceCountsAsRefusal ∧
  ({ elapsed with docket := { docket with refusal := {} } }).noApprovalByDeadline.established := by decide

theorem receiptOrderOfActualContraryResponsesIsEvidenceAndNotArticleOrder :
  let sameTime := { reject with received := accept.received }
  let f := { approved with docket := { approved.docket with refusal := recorded sameTime } }
  unresolved f.approved ∧ unresolved f.refused ∧
  ({ f with docket := { f.docket with orderedAtSharedTick := .known sameTime.id accept.id 35 .yes } }).refused.established ∧
  ({ f with docket := { f.docket with orderedAtSharedTick := .known accept.id sameTime.id 35 .yes } }).approved.established := by decide

theorem mortgageNeedsMatchingSecurityTitleTextAndWarnings :
  land.notified.established ∧
  ({ land with notice := recorded { landNotice with notice := { landNotice.notice with sender := "Felix" } } }).notified.established false ∧
  ({ land with title := recorded { title with parcel := "Anderes Grundstück" } }).notified.established false ∧
  ({ land with title := recorded { title with registered := dated "Erst nach Mitteilung" 36 } }).notified.established false ∧
  ({ land with security := { security with isMortgageWithin416 := .no } }).notified.established false ∧
  ({ land with notice := recorded { landNotice with warnsOfSixMonthRefusalWindow := .no } }).notified.established false ∧
  unresolved ({ land with notice := recorded { landNotice with
    text := { text with sufficientlyAccessibleRetention := .unknown } } }).notified := by decide

theorem exactSellerRefusalAndActualApprovalChangeHowTheMortgageIsResolved :
  land.fiction.established ∧ (land.substitution.map (·.decidedAt)) = some 65 ∧
  ({ land with docket := { docket with refusal := recorded landReject } }).refused.established ∧
  ({ land with docket := { docket with refusal := recorded landReject } }).fiction.established false ∧
  ({ land with docket := { docket with refusal := recorded { landReject with toParty := "Felix" } } }).fiction.established ∧
  ({ land with docket := { docket with refusal := recorded { landReject with received := dated "Frist bereits abgelaufen" 65 } } }).fiction.established ∧
  ({ land with docket := { docket with approval := recorded landAccept } }).approved.established ∧
  ({ land with docket := { docket with approval := recorded landAccept } }).fiction.established false ∧
  ({ land with docket := { docket with approval := recorded landAccept, refusal := recorded landReject } }).approvedByLimit.established ∧
  ({ land with docket := { docket with approval := recorded landAccept, refusal := recorded landReject } }).refused.established false ∧
  unresolved ({ land with term := .assessed key "Andere Mitteilung" 35 65 .yes }).fiction ∧
  ({ land with docket := { docket with approval := {} } }).approvedByLimit.established ∧
  unresolved ({ land with docket := { docket with approval := {} } }).fiction := by decide

theorem firstReceiptProvesTimelinessIndependentlyOfTheUnknownCalendarEnd :
  approvalAtFirstReceipt.approved.established ∧
  (approvalAtFirstReceipt.substitution.map (·.decidedAt)) = some 35 ∧
  unresolved ({ approvalAtFirstReceipt with
    notice := recorded { landNotice with firstRelevantNoticeForFiction := .unknown }
  }).approved ∧
  unresolved ({ approvalAtFirstReceipt with docket := { docket with approval := recorded { landAccept with
    received := dated "Reihenfolge bei Gleichzeitigkeit offen" 35
    afterNotificationAtSharedTick := .unknown }
  } }).approved := by decide

theorem sixMonthCalendarBoundaryUsesMonthEndClipping :
  (calendarLand (date 2024 3 1)).fictionLimit.1 = some (tick (date 2024 3 1)) ∧
  (calendarLand (date 2024 3 1)).fiction.established ∧
  (calendarLand (date 2024 2 29)).fiction.established false := by decide

theorem buyersRequestAndNotificationOfTheResolvedDecisionAreIndependentDuties :
  land.buyerEntitledToReport.established ∧ land.mustInformBuyerOfDecision.established ∧
  ({ land with buyerDemand := absent }).buyerEntitledToReport.established false ∧
  ({ land with buyerDemand := absent }).mustInformBuyerOfDecision.established ∧
  ({ land with docket := { docket with assumption := { assumption with obligation := { matter with asOf := 60 } } } }).mustInformBuyerOfDecision.established false ∧
  ({ land with docket := { docket with refusal := recorded landReject } }).mustInformBuyerOfDecision.established := by decide

private def demo (id description : String) (a : Assumption) (rules : List (Branch String)) : PackageCase :=
  ⟨"das-" ++ id, description, rules, some a.obligation.asOf, [], []⟩

private def ordinaryDemo (id description : String) (f : Ordinary) : PackageCase :=
  demo id description f.docket.assumption f.rules

private def landDemo (id description : String) (f : Land) : PackageCase :=
  demo id description f.docket.assumption f.rules

def cases : List PackageCase := [
  demo "creditor-contract" "Eva als Gläubigerin und Felix als Übernehmer schließen t15 einen Vertrag über den Wechsel der bezeichneten Schuldnerposition."
    direct direct.directRules,
  demo "creditor-contract-not-debtor-substitution" "Der Rechtsinhalt des Vertrags betrifft ausdrücklich keinen Wechsel des Schuldners."
    { direct with meantSubstitutionOfDebtor := .no } ({ direct with meantSubstitutionOfDebtor := .no }).directRules,
  ordinaryDemo "pending-between-debtors" "Alte Schuldnerin und vorgesehener neuer Schuldner haben die Übernahme vereinbart. Die in der Abwicklung vollständige Akte belegt noch keine Genehmigung oder Verweigerung."
    ordinary,
  ordinaryDemo "approval-after-notice" "Gläubigerin Eva wird t25 über die konkrete Vereinbarung informiert und genehmigt gegenüber Felix wirksam t35. Die nach § 184 rechtsbezeugte Wirkung reicht zum Vertragsschluss t15."
    approved,
  ordinaryDemo "approval-effect-time-open" "Die Genehmigung geht nach wirksamer Mitteilung zu. Der rechtliche Eintritt ihrer möglichen Rückwirkung ist offen."
    { approved with docket := { approved.docket with effectStart := .unknown } },
  ordinaryDemo "approval-before-notice" "Die selbständig belegte Genehmigung ist früher als die Mitteilung zugegangen."
    { approved with notice := recorded { notice with received := dated "Mitteilung erst t37" 37 } },
  ordinaryDemo "notice-by-incoming-debtor" "Der neue Schuldner teilt dieselbe Übernahme t25 vor der Genehmigung t35 mit."
    { approved with notice := recorded { notice with sender := "Felix" } },
  ordinaryDemo "notice-by-unrelated-party" "Die konkrete Mitteilung stammt weder von der alten Schuldnerin noch vom Übernehmer."
    { approved with notice := recorded { notice with sender := "Dritter" } },
  ordinaryDemo "old-version-revised-before-approval" "Die Parteien haben die ursprüngliche Vertragsfassung t28 wirksam geändert. Die später erklärte Genehmigung betrifft weiterhin die alte Fassung."
    { approved with docket := { approved.docket with revision := recorded revised } },
  ordinaryDemo "actual-refusal" "Eva verweigert die konkrete Genehmigung wirksam. Die im Zweifel bezeugte interne Befriedigungspflicht besteht fort."
    refused,
  ordinaryDemo "deadline-and-silence" "Die rechtlich wirksame Aufforderung t24 setzt eine Frist bis vor t45. Nach vollständiger Akte liegt keine fristgerecht erklärte Genehmigung vor."
    elapsed,
  ordinaryDemo "late-approval" "Die tatsächliche Erklärung der Gläubigerin geht im ersten Zeitpunkt nach dem wirksam bestimmten Fristablauf ein."
    { elapsed with docket := { docket with approval := recorded { accept with received := dated "Beginn nach Ablauf" 45 } } },
  ordinaryDemo "last-timely-ordinary-approval" "Die Genehmigung geht t44 vor der ersten nicht mehr fristgerechten Zeitmarke t45 wirksam zu."
    { elapsed with docket := { docket with approval := recorded { accept with received := dated "Fristgerecht erreicht" 44 } } },
  ordinaryDemo "same-time-order-unknown" "Ausdrückliche Genehmigung und Verweigerung derselben Vertragsfassung tragen dieselbe Zeitmarke. Welche rechtlich zuerst zugeht, ist offen."
    { approved with docket := { approved.docket with refusal := recorded { reject with received := accept.received } } },
  ordinaryDemo "need-approval-record" "Die maßgebliche Frist ist abgelaufen. Bei unvollständiger Genehmigungsakte bleibt ihr etwaiges rechtzeitiges Erteilen offen."
    { elapsed with docket := { docket with approval := {} } },
  landDemo "deemed-land-approval" "Nach tatsächlicher Eintragung t31 erhält der Gläubiger t35 die zutreffend belehrte Mitteilung in Textform. Die rechtlich bestimmte Sechsmonatsgrenze t65 verstreicht ohne rechtzeitige Verweigerung."
    land,
  landDemo "actual-land-approval" "Nach wirksamem Zugang der Mitteilung des Veräußerers genehmigt die Gläubigerin die Grundstücksschuldübernahme vor Ablauf der gesetzlichen Frist ausdrücklich."
    { land with docket := { docket with approval := recorded landAccept } },
  landDemo "actual-approval-before-refusal-attempt" "Die Genehmigung geht t45 dem Übernehmer wirksam zu. Der Verweigerungsversuch t64 liegt vor dem Fristablauf, aber nach der bereits wirksamen Genehmigung."
    { land with docket := { docket with approval := recorded landAccept, refusal := recorded landReject } },
  landDemo "approval-at-first-notice-with-calendar-open" "Die Genehmigung geht in derselben Zeitmarke nachweislich nach der ersten wirksamen Mitteilung zu. Sechs Monate können noch nicht verstrichen sein, obwohl der genaue Kalendertag der Fristgrenze offen ist."
    approvalAtFirstReceipt,
  landDemo "buyer-cannot-send-notice" "Der Erwerber selbst teilt dem Gläubiger die vereinbarte Übernahme mit. Eine Veräußerermitteilung fehlt."
    { land with notice := recorded { landNotice with notice := { landNotice.notice with sender := "Felix" } } },
  landDemo "no-hypothec" "Die bezeichnete Sicherheit ist nachweislich keine auf § 416 bezogene Hypothek."
    { land with security := { security with isMortgageWithin416 := .no } },
  landDemo "title-too-late" "Die Eigentümereintragung kommt erst t36 nach Zugang der Mitteilung t35."
    { land with title := recorded { title with registered := dated "Spätere Eintragung" 36 } },
  landDemo "title-for-different-parcel" "Die als Eigentümereintragung bezeichnete Registerakte betrifft ein anderes Grundstück."
    { land with title := recorded { title with parcel := "Fremdes Grundstück" } },
  landDemo "text-form-open" "Die gesicherte Aufbewahrung des elektronischen Mitteilungstextes ist für den konkreten Empfänger ungeklärt."
    { land with notice := recorded { landNotice with text := { text with sufficientlyAccessibleRetention := .unknown } } },
  landDemo "incomplete-warning" "Die in Textform zugegangene Nachricht nennt die Sechsmonatsfrist zur Verweigerung ausdrücklich nicht."
    { land with notice := recorded { landNotice with warnsOfSixMonthRefusalWindow := .no } },
  landDemo "timely-refusal-to-seller" "Eva verweigert nachweislich t64 gegenüber der Veräußerin Dora vor der Sechsmonatsgrenze t65."
    { land with docket := { docket with refusal := recorded landReject } },
  landDemo "refusal-addressed-to-buyer" "Die ansonsten rechtzeitig eingeordnete ablehnende Erklärung geht nur dem Erwerber zu. Eine Verweigerung gegenüber dem Veräußerer ist ausdrücklich nicht eingegangen."
    { land with docket := { docket with refusal := recorded { landReject with toParty := "Felix" } } },
  landDemo "refusal-too-late" "Die geplante ablehnende Erklärung geht t65 erst mit Ablauf der Frist zu und hindert die durch Fristablauf eintretende Fiktion nicht."
    { land with docket := { docket with refusal := recorded { landReject with received := dated "Zu spät t65" 65 } } },
  landDemo "effective-notice-but-unknown-actual-approval" "Am Fristablauf steht fest, dass an die Veräußerin keine rechtzeitige Verweigerung erging. Ob die Genehmigung tatsächlich früher oder jetzt durch die Fiktion eintrat, bleibt offen."
    { land with docket := { docket with approval := {} } },
  landDemo "deadline-belongs-to-another-notice" "Die vorliegende Fristberechnung betrifft ein anderes Dokument. Für den maßgeblichen Zugang fehlt die Sechsmonatsgrenze."
    { land with term := .assessed key "Fremde Nachricht" 35 65 .yes },
  landDemo "buyer-demand-missing" "Der Gläubigerentscheid steht nach Fristablauf fest. Der Erwerber hat vom Veräußerer die ursprüngliche Mitteilung nicht verlangt."
    { land with buyerDemand := absent },
  landDemo "calendar-clips-to-leap-february-and-expires" "Empfang ist der 31. August 2023. Der maßgebliche letzte Tag ist der 29. Februar 2024 und der erste Tag nach Ablauf ist 1. März."
    (calendarLand (date 2024 3 1)),
  landDemo "calendar-last-day-still-running" "Im Bezugszeitpunkt 29. Februar 2024 ist bei Empfang am 31. August 2023 die Sechsmonatsfrist noch nicht abgelaufen."
    (calendarLand (date 2024 2 29))]

end Examples

def package : Package := ⟨"debt-assumption", "Schuldübernahme, Gläubigerentscheidung und Hypothekenfall (§§ 414–416 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.DebtAssumption
