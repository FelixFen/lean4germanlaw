import GermanLegalLean.Statutes.BGB.EstateAdministration

namespace GermanLegalLean.BGB.EstateAdministrationConclusion

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate)
open EstateLiabilities (Party Debt Claim Origin AccessToRestriction)
open EstateAdministration (Procedure)

private def managerDutyId := "bgb.1985.1.1.manage-and-settle-from-estate"
private def managerResponsibilityId := "bgb.1985.2.1.responsible-to-estate-creditors"
private def managerReferenceId := "bgb.1985.2.2.analogous-management-rules"
private def handoverId := "bgb.1986.1.1.handover-after-settlement"
private def securityId := "bgb.1986.2.1.security-for-obstructed-or-disputed-debt"
private def remoteId := "bgb.1986.2.2.remote-condition-no-present-value"
private def remunerationId := "bgb.1987.1.administrator-remuneration"
private def administrationEndsId := "bgb.1988.1.1.insolvency-opening-ends-administration"
private def liftId := "bgb.1988.2.1.lifting-for-insufficient-assets"
private def afterInsolvencyId := "bgb.1989.1.section-1973-after-insolvency"
private def insufficiencyId := "bgb.1990.1.1.insufficient-estate-refusal"
private def deliveryId := "bgb.1990.1.2.deliver-estate-for-enforcement"
private def attachmentId := "bgb.1990.2.1.later-security-no-bar"
private def managementAnalogyId := "bgb.1991.1.1.management-on-insufficiency-defense"
private def mergerId := "bgb.1991.2.1.relative-revival-after-merger"
private def judgmentId := "bgb.1991.3.1.judgment-as-satisfaction"
private def rankingId := "bgb.1991.4.1.satisfy-according-to-insolvency-rank"
private def testamentaryShortfallId := "bgb.1992.1.shortfall-caused-by-testamentary-burdens"
private def replacementId := "bgb.1992.2.payment-in-lieu-of-surrender"
private def relationId := "bgb.1976.1.revival-after-merger"
private def accountId := "bgb.1973.1.1.exhaustion-limited-refusal"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def before (description : String) (first second : Option Tick) (refs : List String) : Guard :=
  match first, second with
  | some a, some b => if a == b then .fact (description ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{description}: t={a} liegt vor t={b}" (a < b)
  | _, _ => .fact (description ++ ": maßgebliche Zeitpunkte belegt") .unknown refs

structure Administrator where
  person : String
  estate : String
  orderId : String
  appointed : Observed := {}
  lawfullyInOfficeAtRelevantTime : Evidence := .unknown
  deriving Repr

def Administrator.qualified (a : Administrator) (p : Procedure) (c : Estate) (t : Tick) (refs : List String) : Guard :=
  .all [c.contextAt t, p.startedBy c t,
    .check "Bestellung zum Nachlassverwalter betrifft dieses Amt und diesen Nachlass"
      (!a.person.isEmpty && p.event.kind == .administration && a.estate == c.estate && a.orderId == p.event.id),
    c.observe a.appointed "Der Nachlassverwalter war zu diesem Zeitpunkt bestellt" t refs,
    (match p.event.decreed.time, a.appointed.time with
     | some order, some appointment => .check "Wirksame Bestellung gehört zeitlich zu dieser Verwaltungsanordnung"
        (order ≤ appointment)
     | _, _ => .fact "Zeitlicher Bezug zwischen Bestellung und Verwaltungsanordnung belegt" .unknown refs),
    .fact "Der geprüfte Vorgang gehört zur wirksamen Amtszeit dieses Verwalters"
      a.lawfullyInOfficeAtRelevantTime refs]

namespace Management

structure ClaimFromManagement where
  id : String
  creditor : String
  relatesToAct : String
  claimConfirmed : Evidence := .unknown
  deriving Repr

structure Compensation where
  activity : String
  performed : Observed := {}
  wasOfficialActivity : Evidence := .unknown
  reasonableAmount : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  procedure : Procedure
  administrator : Administrator
  act : String
  relevantAt : Tick
  involvesEstate : Evidence := .unknown
  creditorClaim : Option ClaimFromManagement := none
  compensation : Option Compensation := none
  deriving Repr

def Facts.scope (f : Facts) : Guard := .all [
  f.administrator.qualified f.procedure f.context f.relevantAt [managerDutyId, managerResponsibilityId],
  .check "Verwaltungsvorgang ist bezeichnet" (!f.act.isEmpty),
  .fact "Der Verwaltungsvorgang betrifft genau diesen Nachlass" f.involvesEstate [managerDutyId, managerResponsibilityId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  [branch "administrator-must-manage-estate" c.estate
    "Der Nachlassverwalter muss den bezeichneten Nachlass verwalten."
    [managerDutyId] f.scope (some f.relevantAt),
   branch "administrator-must-settle-estate-debts" c.estate
    "Der Nachlassverwalter muss die Nachlassverbindlichkeiten aus dem Nachlass berichtigen."
    [managerDutyId] f.scope (some f.relevantAt),
   branch "administrator-responsible-to-estate-creditors" f.act
    "Der Nachlassverwalter ist für die Verwaltung des Nachlasses auch gegenüber den Nachlassgläubigern verantwortlich."
    [managerResponsibilityId] f.scope (some f.relevantAt),
   branch "administrator-accounting-and-petition-rules-by-analogy" f.act
    "Für die Verwaltung gelten § 1978 Abs. 2 sowie §§ 1979 und 1980 entsprechend.\nDie konkrete Berichtigung und die Voraussetzungen der Insolvenzantragspflicht müssen für den Verwalter gesondert beurteilt werden."
    [managerReferenceId] f.scope (some f.relevantAt)] ++
  f.creditorClaim.elim [] (fun q => [branch "administrator-liability-claim-attributed-to-estate" q.id
    "Der konkrete festgestellte Gläubigeranspruch aus der Nachlassverwaltung gilt als zum Nachlass gehörend."
    [managerReferenceId] (.all [f.scope,
      .check "Gläubigeranspruch ist bezeichnet und betrifft genau diesen Verwaltungsvorgang"
        (!q.id.isEmpty && !q.creditor.isEmpty && q.relatesToAct == f.act),
      .fact "Der Anspruch aus der Verwaltung gegen gerade diesen Nachlassverwalter besteht nach gesonderter Rechtsprüfung"
        q.claimConfirmed [managerReferenceId]])]) ++
  f.compensation.elim [] (fun q =>
    let official := Guard.all [c.observe q.performed "Die bezeichnete Tätigkeit ist durchgeführt worden"
        c.asOf [remunerationId], .check "Tätigkeit für die Vergütungsprüfung ist bezeichnet" (!q.activity.isEmpty),
      match q.performed.time with
      | some t => f.administrator.qualified f.procedure c t [remunerationId]
      | none => .fact "Amtszeit bei der vergütungsrelevanten Tätigkeit belegt" .unknown [remunerationId],
      .fact "Tätigkeit war Führung des Verwalteramts" q.wasOfficialActivity [remunerationId]]
    [branch "administrator-entitled-to-reasonable-remuneration" q.activity
      "Der Nachlassverwalter kann für die Führung seines Amts angemessene Vergütung verlangen."
      [remunerationId] official q.performed.time,
     branch "specified-remuneration-reasonable" q.activity
      "Die für diese Amtsführung bezeichnete Vergütung ist nach gesonderter Prüfung angemessen."
      [remunerationId] (.all [official, .fact "Angemessenheit der dem Fall zugrunde liegenden Höhe belegt"
        q.reasonableAmount [remunerationId]])])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Amtszeit und Verwaltungsvorgang sind gesondert belegt. Der entsprechende Einsatz von § 1979 und § 1980 ersetzt keine konkrete Prüfung für den Verwalter. Eine Gebührentabelle wird hier nicht berechnet."]

end Management

namespace Handover

inductive PendingKind where
  | payable | temporarilyImpossible | disputed | conditionalPending | unresolved
  deriving BEq, Repr

def PendingKind.canSecure (k : PendingKind) : Guard := match k with
  | .temporarilyImpossible | .disputed | .conditionalPending => .top
  | .payable => .bottom
  | .unresolved => .fact "Berichtigung nicht ausführbar oder streitige Verbindlichkeit festgestellt" .unknown [securityId]

structure PostedSecurity where
  providedTo : String
  forClaim : String
  deposited : Observed := {}
  adequateAndEffective : Evidence := .unknown
  deriving Repr

structure Entry where
  debt : Debt
  kind : PendingKind
  knownEstateClaim : Evidence := .unknown
  paid : Observed := {}
  fullySettled : Evidence := .unknown
  security : PostedSecurity := ⟨"", "", {}, .unknown⟩
  conditionRemote : Evidence := .unknown
  noPresentValue : Evidence := .unknown
  deriving Repr

def Entry.relevant (e : Entry) (c : Estate) (p : Party) : Guard := .all [
  .check "Forderung und Gläubiger sind bezeichnet und betreffen den ausgewählten Nachlass"
    (!e.debt.id.isEmpty && !e.debt.claimant.isEmpty && e.debt.estate == c.estate && e.debt.obligor == p.heir),
  .fact "Die Forderung ist als bekannte geltend gemachte Nachlassverbindlichkeit in die Prüfung aufzunehmen"
    e.knownEstateClaim [handoverId, securityId]]

def Entry.paidBefore (e : Entry) (c : Estate) (t : Tick) : Guard := .all [
  c.observe e.paid "Berichtigung dieser Forderung ist belegt" t [handoverId],
  before "Berichtigung ging der vorgesehenen Ausantwortung voraus" e.paid.time (some t) [handoverId],
  .fact "Die Forderung wurde vollständig und rechtlich wirksam berichtigt" e.fullySettled [handoverId]]

def Entry.securedBefore (e : Entry) (c : Estate) (t : Tick) : Guard := .all [
  e.kind.canSecure,
  match e.security.deposited.occurred with
  | .no => .fact "Für genau diese Forderung wurde bis zum Prüfzeitpunkt Sicherheit geleistet" .no [securityId]
  | .yes =>
    if e.security.providedTo == e.debt.claimant && e.security.forClaim == e.debt.id then .all [
      c.observe e.security.deposited "Die Sicherheit ist dem Gläubiger geleistet" t [securityId],
      before "Sicherheitsleistung ging der vorgesehenen Ausantwortung voraus" e.security.deposited.time (some t) [securityId],
      .fact "Sicherheit ist für diese Forderung ausreichend und rechtlich wirksam"
        e.security.adequateAndEffective [securityId]]
    else .fact "Ein Nachweis für eine andere Forderung klärt diese Sicherheitsleistung nicht" .unknown [securityId]
  | other => .fact "Sicherheitsleistung für genau diese Forderung belegt" other [securityId]]

def Entry.remoteConditional (e : Entry) : Guard := .all [
  .check "Es handelt sich um eine aufschiebend bedingte Forderung bei noch ausstehender Bedingung"
    (e.kind == .conditionalPending),
  .fact "Die Möglichkeit des Bedingungseintritts ist sehr entfernt" e.conditionRemote [remoteId],
  .fact "Wegen der entfernten Möglichkeit hat die Forderung gegenwärtig keinen Vermögenswert"
    e.noPresentValue [remoteId]]

def Entry.satisfied (e : Entry) (c : Estate) (t : Tick) : Guard :=
  .any [e.paidBefore c t, e.securedBefore c t, e.remoteConditional]

structure Facts where
  context : Estate
  heir : Party
  procedure : Procedure
  administrator : Administrator
  viewedAt : Tick
  knownLiabilities : List Entry
  completeAsToKnownLiabilities : Evidence := .unknown
  deriving Repr

def Facts.scope (f : Facts) : Guard := .all [f.context.contextAt f.viewedAt,
  f.heir.qualified f.context [handoverId],
  f.administrator.qualified f.procedure f.context f.viewedAt [handoverId]]

def Facts.allowed (f : Facts) : Guard := .all [f.scope,
  .fact "Vollständiger Aktenstand der für diese Ausantwortung bekannten Nachlassforderungen"
    (if f.completeAsToKnownLiabilities == .no then .unknown else f.completeAsToKnownLiabilities) [handoverId],
  .all (f.knownLiabilities.map (fun entry =>
    .any [.deny (entry.relevant f.context f.heir), entry.satisfied f.context f.viewedAt]))]

def Facts.blockedFor (f : Facts) (entry : Entry) : Guard := .all [f.scope, entry.relevant f.context f.heir,
  .deny (entry.satisfied f.context f.viewedAt)]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch "handover-creditor-protection-satisfied" f.context.estate
    "Die geprüften Gläubigerschutzvoraussetzungen für die Ausantwortung sind erfüllt."
    [handoverId] f.allowed (some f.viewedAt)] ++
  f.knownLiabilities.flatMap (fun entry =>
    let relevant := entry.relevant f.context f.heir
    [branch "handover-blocked-by-known-liability" entry.debt.id
      "Wegen dieser bekannten, noch nicht in der gesetzlich vorgesehenen Weise berücksichtigten Forderung darf der Nachlass nicht ausgeantwortet werden."
      [handoverId] (f.blockedFor entry) (some f.viewedAt),
     branch "security-satisfies-handover-condition" entry.debt.id
      "Bei dieser derzeit nicht ausführbaren oder streitigen Berichtigung ist die für Ausantwortung geforderte Sicherheit bereits geleistet."
      [securityId, handoverId] (.all [f.scope, relevant, entry.securedBefore f.context f.viewedAt]) (some f.viewedAt),
     branch "remote-conditional-claim-needs-no-security" entry.debt.id
      "Für diese bedingte Forderung ist wegen entfernter Eintrittsmöglichkeit und fehlenden gegenwärtigen Vermögenswerts keine Sicherheit erforderlich."
      [remoteId, securityId] (.all [f.scope, relevant, entry.remoteConditional]) (some f.viewedAt)])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Bekannte Forderung, existierender Anspruch, Berichtigung, ausreichende Sicherheit und gegenwärtiger Vermögenswert werden getrennt geprüft. Der Befund betrifft den Gläubigerschutz nach § 1986."]

end Handover

namespace Termination

inductive EndKind where
  | massDistribution | insolvencyPlan | costsDiscontinuance | insufficientMassNotice | other | undetermined
  deriving BEq, Repr

structure InsolvencyEnd where
  estate : String
  openingId : String
  kind : EndKind
  ended : Observed := {}
  legallyEffective : Evidence := .unknown
  deriving Repr

def InsolvencyEnd.qualified (e : InsolvencyEnd) (c : Estate) (p : Procedure) : Guard := .all [
  p.startedBy c c.asOf,
  .check "Beendigung gehört zur Eröffnung genau dieser Nachlassinsolvenz"
    (e.estate == c.estate && e.openingId == p.event.id && p.event.kind == .estateInsolvency),
  c.observe e.ended "Nachlassinsolvenzverfahren ist beendet" c.asOf [afterInsolvencyId],
  before "Eröffnung ging der rechtlichen Beendigung voraus" p.event.decreed.time e.ended.time [afterInsolvencyId],
  .fact "Rechtlich wirksame Beendigung mit bezeichnetem Entscheidungsgrund ist geprüft"
    e.legallyEffective [afterInsolvencyId]]

structure Lifting where
  order : String
  estate : String
  lifted : Observed := {}
  stillActiveBeforeLifting : Evidence := .unknown
  causedByCosts : Evidence := .unknown
  legallyEffective : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  administration : Procedure
  newInsolvency : Option Procedure := none
  administrationActiveBeforeOpening : Evidence := .unknown
  noAssetsToCoverCosts : Evidence := .unknown
  lifting : Option Lifting := none
  deriving Repr

def Facts.administrationStarted (f : Facts) : Guard := .all [
  f.administration.startedBy f.context f.context.asOf,
  .check "Die zuvor angeordnete Maßnahme war Nachlassverwaltung" (f.administration.event.kind == .administration)]

def Facts.automaticEnd (f : Facts) (insolvency : Procedure) : Guard := .all [f.administrationStarted,
  insolvency.startedBy f.context f.context.asOf,
  .check "Das Gericht hat das Insolvenzverfahren über diesen Nachlass eröffnet" (insolvency.event.kind == .estateInsolvency),
  before "Eröffnung folgt auf die Nachlassverwaltung" f.administration.event.decreed.time
    insolvency.event.decreed.time [administrationEndsId],
  .fact "Verwaltung war unmittelbar vor Eröffnung noch wirksam" f.administrationActiveBeforeOpening [administrationEndsId]]

def Facts.costs (f : Facts) : Guard := .fact "Die Prüfung nach Anordnung ergibt keine den Kosten entsprechende Nachlassmasse"
  f.noAssetsToCoverCosts [liftId]

def Facts.liftedForCosts (f : Facts) (l : Lifting) : Guard := .all [f.administrationStarted, f.costs,
  .check "Aufhebung gehört zur konkreten Verwaltungsanordnung dieses Nachlasses"
    (l.order == f.administration.event.id && l.estate == f.context.estate),
  f.context.observe l.lifted "Nachlassgericht hat die Verwaltung tatsächlich aufgehoben" f.context.asOf [liftId],
  before "Aufhebung folgt auf die Anordnung" f.administration.event.decreed.time l.lifted.time [liftId],
  .fact "Verwaltung bestand bis zum Aufhebungszeitpunkt" l.stillActiveBeforeLifting [liftId],
  .fact "Aufhebung ist rechtlich wirksam" l.legallyEffective [liftId],
  .fact "Fehlen kostendeckender Masse war gerade der Grund der Aufhebung" l.causedByCosts [liftId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  [branch "administration-may-be-lifted-for-cost" c.estate
    "Fehlt eine den Kosten entsprechende Masse, kann die Nachlassverwaltung aufgehoben werden."
    [liftId] (.all [f.administrationStarted, f.costs,
      match f.lifting with
      | some l => .fact "Verwaltung war im geprüften Entscheidungszeitpunkt noch wirksam"
          l.stillActiveBeforeLifting [liftId]
      | none => f.administration.inForceAt c c.asOf])] ++
  f.newInsolvency.elim [] (fun p => [branch "insolvency-opening-terminates-administration" c.estate
    "Die Nachlassverwaltung endet mit der Eröffnung des Nachlassinsolvenzverfahrens."
    [administrationEndsId] (f.automaticEnd p) p.event.decreed.time]) ++
  f.lifting.elim [] (fun l => [branch "administration-lifted-for-cost-observed" c.estate
    "Die Nachlassverwaltung ist durch die tatsächlich ergangene wirksame Aufhebung aus diesem Kostengrund beendet."
    [liftId] (f.liftedForCosts l) l.lifted.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Ein Insolvenzverfahren muss tatsächlich eröffnet sein. Aufhebungsmöglichkeit und wirksame Aufhebung bei Kostenmangel haben eigene Voraussetzungen und Ereignisse."]

structure PostInsolvency where
  context : Estate
  heir : Party
  claim : Claim
  opening : Procedure
  ending : InsolvencyEnd
  access : AccessToRestriction
  account : Option EstateLiabilities.Settlement.Account := none
  deriving Repr

def PostInsolvency.qualifies (f : PostInsolvency) : Guard := .all [
  f.ending.qualified f.context f.opening,
  f.heir.qualified f.context [afterInsolvencyId], f.claim.qualified f.context f.heir [afterInsolvencyId],
  f.access.general [afterInsolvencyId],
  if f.ending.kind == .undetermined then .fact "Beendigungsgrund ist festgestellt" .unknown [afterInsolvencyId]
  else .check "Beendigungsgrund war Verteilung der Masse oder Insolvenzplan"
    (f.ending.kind == .massDistribution || f.ending.kind == .insolvencyPlan)]

def PostInsolvency.findings (f : PostInsolvency) : List (Branch String) :=
  [branch "section-1973-applies-after-insolvency" f.claim.subject
    "Nach Beendigung durch Verteilung oder Insolvenzplan gilt § 1973 für die Haftung des Erben entsprechend."
    [afterInsolvencyId, accountId] f.qualifies f.ending.ended.time] ++
  f.account.elim [] (fun a => [branch "refusal-after-insolvency-from-verified-remainder" f.claim.subject
    (if a.balancesVerified == .yes then
      s!"Entsprechend § 1973 kann der Erbe bei belegter Erschöpfung {a.refusable} geprüfte Rechnungseinheiten verweigern."
    else "Der bezifferte Umfang der Verweigerung hängt von der noch offenen Saldenprüfung nach der Insolvenz ab.")
    [afterInsolvencyId, accountId] (.all [f.qualifies,
      a.certifiedComparison "Nach dem wirksamen Abschluss ist die Forderung aus der verbliebenen Masse nicht vollständig gedeckt"
        (0 < a.refusable)]) f.ending.ended.time])

def PostInsolvency.toPackageCase (f : PostInsolvency) : PackageCase := packageCase f.context f.findings
  ["Die Verteilung oder der Plan muss das Insolvenzverfahren tatsächlich beendet haben. Umfang, Prioritäten und andere entsprechende Einzelfolgen nach § 1973 müssen für genau diese Abwicklung gesondert geprüft werden."]

end Termination
namespace InsufficientEstate

inductive ObstacleKind where
  | administrationNotFeasible | insolvencyNotFeasible | liftedAdministration | discontinuedInsolvency | other
  deriving BEq, Repr

def ObstacleKind.label : ObstacleKind → String
  | .administrationNotFeasible => "Nachlassverwaltung wegen Kostenmangels nicht tunlich"
  | .insolvencyNotFeasible => "Nachlassinsolvenz wegen Kostenmangels nicht tunlich"
  | .liftedAdministration => "tatsächliche Aufhebung der Verwaltung wegen Kostenmangels"
  | .discontinuedInsolvency => "tatsächliche Einstellung der Nachlassinsolvenz wegen Kostenmangels"
  | .other => "anderer Verfahrensstatus"

structure Obstacle where
  estate : String
  kind : ObstacleKind
  confirmed : Observed := {}
  costsUncovered : Evidence := .unknown
  legalStatusProved : Evidence := .unknown
  originalProceeding : Option Procedure := none
  deriving Repr

def Obstacle.valid (o : Obstacle) (c : Estate) : Guard := .all [
  .check "Hindernis oder beendete Maßnahme betrifft denselben Nachlass" (o.estate == c.estate),
  c.observe o.confirmed s!"Verfahrensstatus belegt: {o.kind.label}" c.asOf [insufficiencyId],
  .fact "Dem konkreten Zustand oder der gerichtlichen Entscheidung liegt fehlende Kostendeckung zugrunde"
    o.costsUncovered [insufficiencyId],
  .fact "Rechtlich einschlägige Nichttunlichkeit oder wirksame gerichtliche Entscheidung ist gesondert geprüft"
    o.legalStatusProved [insufficiencyId],
  match o.kind with
  | .administrationNotFeasible | .insolvencyNotFeasible => .top
  | .other => .bottom
  | .liftedAdministration | .discontinuedInsolvency =>
    match o.originalProceeding with
    | some p => .all [p.startedBy c c.asOf,
      .check "Aufhebung oder Einstellung gehört zur jeweiligen früher wirksamen Maßnahme"
        (if o.kind == .liftedAdministration then p.event.kind == .administration else p.event.kind == .estateInsolvency),
      before "Ursprüngliche Maßnahme ging der Aufhebung oder Einstellung voraus" p.event.decreed.time o.confirmed.time [insufficiencyId]]
    | none => .fact "Die vorausgegangene Maßnahme ist im Verfahrensverlauf zugeordnet" .unknown [insufficiencyId]]

structure Funds where
  availableForClaim : Nat
  due : Nat
  certified : Evidence := .unknown
  deriving Repr

def Funds.refusable (f : Funds) : Nat := f.due - min f.availableForClaim f.due

def Funds.insufficient (f : Funds) : Guard :=
  if f.certified == .yes then .all [
    .fact s!"Für den Forderungsausschnitt sind rechtlich {f.availableForClaim} von {f.due} Rechnungseinheiten gedeckt"
      .yes [insufficiencyId, testamentaryShortfallId],
    .check "Ein Teil der Forderung ist ungedeckt" (0 < f.refusable)]
  else .fact "Für diese Forderung ist die verbleibende rechtlich verfügbare Nachlassmasse bewertet"
    (if f.certified == .disputed then .disputed else .unknown) [insufficiencyId, testamentaryShortfallId]

structure TestamentaryBalance where
  measuredAt : Tick
  assets : Nat
  accounts : EstateAdministration.InsolvencyPetition.Accounts
  valuationLegallyComplete : Evidence := .unknown
  deriving Repr

def TestamentaryBalance.isTestamentaryBurden : Origin → Bool
  | .heirAsSuch .legacy | .heirAsSuch .testamentaryCharge => true
  | _ => false

def TestamentaryBalance.burdenTotal (b : TestamentaryBalance) : Nat :=
  ((b.accounts.entries.filter (fun e => isTestamentaryBurden e.origin)).map (·.value)).sum

def TestamentaryBalance.causal (b : TestamentaryBalance) (c : Estate) : Guard := .all [c.contextAt b.measuredAt,
  .fact "Gesamtbewertung und rechtlicher Vergleich mit und ohne Vermächtnis- oder Auflagenverbindlichkeiten sind vollständig geprüft"
    (if b.valuationLegallyComplete == .no then .unknown else b.valuationLegallyComplete) [testamentaryShortfallId],
  b.accounts.verified,
  if b.valuationLegallyComplete == .yes && b.accounts.verified.established then
    .all [.check s!"Nachlasswert {b.assets} deckt die übrigen Verbindlichkeiten {b.accounts.relevantLiabilities}"
      (b.accounts.relevantLiabilities ≤ b.assets),
      .check s!"Mit Vermächtnis- oder Auflagenlasten von {b.burdenTotal} ist der Nachlass überschuldet"
        (b.assets < b.accounts.relevantLiabilities + b.burdenTotal)]
  else .fact "Relevante Beträge für die Kausalitätsprüfung belegt" .unknown [testamentaryShortfallId]]

/-- Kausalitätsprüfung in der geprüften vollständigen Saldenabstraktion. -/
theorem ordinary_debts_covered (b : TestamentaryBalance) (c : Estate)
    (supported : b.causal c |>.Holds true) : b.accounts.relevantLiabilities ≤ b.assets := by
  simp only [TestamentaryBalance.causal, Guard.all, Guard.Holds, if_true] at supported
  have comparison := supported.2.2.2
  split at comparison
  · simp [Guard.all, Guard.check, Guard.Holds] at comparison
    exact comparison.1
  · simp [Guard.fact, Guard.Holds] at comparison

inductive ProtectedRightKind where
  | pledge | mortgage | priorityNotice
  deriving BEq, Repr

inductive AcquisitionMethod where
  | enforcement | executionOfArrest | interimOrder | voluntary | unclear
  deriving BEq, Repr

structure LaterSecurity where
  object : String
  creditor : String
  claim : String
  kind : ProtectedRightKind
  method : AcquisitionMethod
  acquired : Observed := {}
  rightEffective : Evidence := .unknown
  deriving Repr

def LaterSecurity.qualified (s : LaterSecurity) (c : Estate) (f : Claim) : Guard := .all [
  .check "Das nach Erbfall erworbene Sicherungsrecht ist der geprüften Forderung und diesem Gläubiger zugeordnet"
    (!s.object.isEmpty && s.claim == f.debt.id && s.creditor == f.debt.claimant),
  c.observe s.acquired "Das Sicherungsrecht wurde erworben" c.asOf [attachmentId],
  before "Rechtserwerb nach Eintritt des Erbfalls" (some c.fallAt) s.acquired.time [attachmentId],
  (match s.method with
   | .unclear => .fact "Erwerbsweg der Sicherheit ist geklärt" .unknown [attachmentId]
   | .enforcement | .executionOfArrest => .check "Pfandrecht oder Hypothek durch Vollstreckung oder Arrestvollziehung"
      (s.kind == .pledge || s.kind == .mortgage)
   | .interimOrder => .check "Vormerkung durch einstweilige Verfügung" (s.kind == .priorityNotice)
   | .voluntary => .bottom),
  .fact "Erworbenes Sicherungsrecht ist rechtlich wirksam" s.rightEffective [attachmentId]]

structure Exercise where
  claim : String
  extent : String
  creditor : String
  heir : String
  spoken : Observed := {}
  assertedDefense : Evidence := .unknown
  deriving Repr

def Exercise.qualified (e : Exercise) (c : Estate) (p : Party) (claim : Claim) : Guard := .all [
  .check "Einrede betrifft genau den Gläubiger und den bezeichneten Haftungsausschnitt"
    (e.claim == claim.debt.id && e.extent == claim.extent && e.creditor == claim.debt.claimant && e.heir == p.heir),
  c.observe e.spoken "Erbe hat die Begrenzung diesem Gläubiger gegenüber tatsächlich geltend gemacht" c.asOf [deliveryId],
  .fact "Äußerung ist für den bezeichneten Anspruch eine rechtlich wirksame Ausübung dieser Einrede"
    e.assertedDefense [deliveryId]]

structure Merger where
  relationship : String
  creditor : String
  heir : String
  extinction : Observed := {}
  fromRightAndLiabilityOrEncumbrance : Evidence := .unknown
  dueToSuccession : Evidence := .unknown
  deriving Repr

def Merger.qualified (m : Merger) (c : Estate) (p : Party) (q : Claim) : Guard := .all [
  .check "Verhältnis betrifft allein den geprüften Gläubiger und diesen Erben"
    (!m.relationship.isEmpty && m.creditor == q.debt.claimant && m.heir == p.heir),
  c.observe m.extinction "Das bezeichnete Rechtsverhältnis ist früher erloschen" c.asOf [mergerId],
  .fact "Das Erlöschen beruht auf Vereinigung von Recht und Verbindlichkeit oder Recht und Belastung"
    m.fromRightAndLiabilityOrEncumbrance [mergerId, relationId],
  .fact "Die Vereinigung beruht auf diesem Erbfall" m.dueToSuccession [mergerId]]

structure RankReview where
  claim : Claim
  checkedUnderInsO : Evidence := .unknown
  allocation : String := ""
  deriving Repr

structure JudgmentReview where
  matter : Claim
  judgment : EstateLiabilities.Settlement.Judgment
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  claim : Claim
  access : AccessToRestriction
  obstacle : Option Obstacle := none
  funds : Funds
  testamentaryBalance : Option TestamentaryBalance := none
  laterSecurity : Option LaterSecurity := none
  exercise : Option Exercise := none
  merged : Option Merger := none
  verdict : Option JudgmentReview := none
  rank : Option RankReview := none
  valuePayment : Option EstateLiabilities.Settlement.ValuePayment := none
  deriving Repr

def Facts.common (f : Facts) : Guard := .all [f.context.contextAt f.context.asOf,
  f.heir.qualified f.context [insufficiencyId], f.claim.qualified f.context f.heir [insufficiencyId],
  f.access.general [insufficiencyId, testamentaryShortfallId]]

def Facts.byCost (f : Facts) : Guard := .all [f.common,
  match f.obstacle with
  | some o => o.valid f.context
  | none => .fact "Nichttunlichkeit oder Aufhebung beziehungsweise Einstellung mangels kostendeckender Masse belegt"
      .unknown [insufficiencyId]]

def Facts.byTestament (f : Facts) : Guard := .all [f.common,
  (if f.claim.debt.origin == .unsettled then
    .fact "Gerade diese Verbindlichkeit beruht auf einem Vermächtnis oder einer Auflage" .unknown [testamentaryShortfallId]
   else .check "Gerade diese Verbindlichkeit beruht auf einem Vermächtnis oder einer Auflage"
    (TestamentaryBalance.isTestamentaryBurden f.claim.debt.origin)),
  match f.testamentaryBalance with
  | some b => b.causal f.context
  | none => .fact "Auf Vermächtnis- oder Auflagenlasten beruhende Überschuldung dieses Nachlasses festgestellt"
      .unknown [testamentaryShortfallId]]

def Facts.costRefusal (f : Facts) : Guard := .all [f.byCost, f.funds.insufficient]

def Facts.testamentaryRefusal (f : Facts) : Guard := .all [f.byTestament, f.funds.insufficient]

def Facts.exerciseGuard (f : Facts) : Guard := match f.exercise with
  | none => .fact "Tatsächliche Ausübung der Einrede gegenüber diesem Gläubiger ist festgestellt" .unknown [deliveryId]
  | some e => .all [e.qualified f.context f.heir f.claim,
    .any [
      .all [f.costRefusal, match f.obstacle with
        | some o => before "Kostenhindernis ging der Ausübung der Einrede voraus" o.confirmed.time e.spoken.time [insufficiencyId]
        | none => .fact "Zeitliche Reihenfolge des Kostenhindernisses und der Einrede belegt" .unknown [insufficiencyId]],
      .all [f.testamentaryRefusal, match f.testamentaryBalance with
        | some ledger => before "Gesicherter Überschuldungszustand ging der Ausübung der Einrede voraus"
            (some ledger.measuredAt) e.spoken.time [testamentaryShortfallId]
        | none => .fact "Überschuldungszeitpunkt für die Einrede belegt" .unknown [testamentaryShortfallId]]]]

def Facts.judgmentGuard (f : Facts) (r : JudgmentReview) : Guard :=
  let j := r.judgment
  .all [f.exerciseGuard, r.matter.qualified f.context f.heir [judgmentId],
  .check "Urteil betrifft den Erben, denselben Nachlass und genau diesen Anspruch und Gläubiger"
    (j.estate == f.context.estate && j.defendant == f.heir.heir && j.creditor == r.matter.debt.claimant &&
      j.claim == r.matter.debt.id && j.extent == r.matter.extent),
  .check "Die Wirkung wird ausschließlich gegenüber einem anderen, bezeichneten Gläubiger geprüft"
    (!j.otherCreditor.isEmpty && j.otherCreditor != j.creditor),
  .fact "Die weitere Person ist Gläubiger im geprüften Nachlassverhältnis" j.otherCreditorOfEstate [judgmentId],
  f.context.observe j.final "Verurteilung zur Befriedigung ist rechtskräftig" f.context.asOf [judgmentId],
  .fact "Verurteilung betrifft die Befriedigung gerade dieses Anspruchs" j.ordersSatisfaction [judgmentId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let subject := f.claim.subject
  let exercised := f.exercise.bind (·.spoken.time)
  let applies := f.exerciseGuard
  let rankClaim := f.rank.elim f.claim (·.claim)
  let amount := if f.funds.certified == .yes then s!"{f.funds.refusable} geprüfte Rechnungseinheiten"
    else "den noch zu ermittelnden ungedeckten Teil"
  [branch "insufficient-estate-refusal" subject
    s!"Der Erbe kann nach § 1990 die Befriedigung für {amount} wegen unzureichenden Nachlasses verweigern."
    [insufficiencyId] f.costRefusal (f.obstacle.bind (·.confirmed.time)),
   branch "refusal-for-testamentary-overindebtedness" subject
    s!"Wegen der durch Vermächtnis- oder Auflagenlast verursachten Überschuldung ist eine Berichtigung im Umfang von {amount} nach §§ 1990 und 1991 möglich."
    [testamentaryShortfallId, insufficiencyId] f.testamentaryRefusal (f.testamentaryBalance.map (·.measuredAt)),
   branch "insufficiency-defense-exercised" subject
    "Erbe hat für diese Forderung von der Beschränkung tatsächlich Gebrauch gemacht."
    [insufficiencyId, deliveryId] applies exercised,
   branch "estate-to-be-delivered-for-enforcement" c.estate
    "Nach Ausübung der Einrede muss der Erbe den Nachlass zur Befriedigung im Wege der Zwangsvollstreckung herausgeben."
    [deliveryId] applies exercised,
   branch "previous-management-rules-apply-after-exercise" subject
    "Für die Verantwortlichkeit des Erben und seinen Aufwendungsersatz finden §§ 1978 und 1979 Anwendung."
    [managementAnalogyId] applies exercised,
   branch "protected-debts-settled-by-insolvency-order" rankClaim.subject
    "Die bezeichnete Verbindlichkeit aus Pflichtteil, Vermächtnis oder Auflage ist nach den Regeln ihrer Berichtigung im Insolvenzverfahren zu behandeln."
    [rankingId] (.all [applies, rankClaim.qualified c f.heir [rankingId], rankClaim.debt.origin.protectedDebt]) exercised] ++
  f.laterSecurity.elim [] (fun s => [branch "later-security-leaves-insufficiency-defense-intact" s.object
    "Dieses nach dem Erbfall auf dem gesetzlichen Weg erworbene Recht schließt die Einrede des Erben nicht aus."
    [attachmentId, insufficiencyId] (.all [s.qualified c f.claim, .any [f.costRefusal, f.testamentaryRefusal]])]) ++
  f.merged.elim [] (fun m => [
    branch "relative-merger-extinction-observed" m.relationship
      "Ausgangsrechtsverhältnis war durch die erbfallbedingte Vereinigung erloschen."
      [mergerId] (m.qualified c f.heir f.claim) m.extinction.time,
    branch "merged-relationship-relatively-preserved" m.relationship
      s!"Im Verhältnis zwischen {m.creditor} und {m.heir} gilt das bezeichnete Rechtsverhältnis als nicht erloschen."
      [mergerId] (.all [applies, m.qualified c f.heir f.claim,
        before "Vereinigung ging der Ausübung der Einrede voraus" m.extinction.time exercised [mergerId]]) exercised]) ++
  f.verdict.elim [] (fun r => [branch "judgment-counts-for-another-creditor" r.judgment.otherCreditor
    "Gegenüber dem bezeichneten anderen Gläubiger wirkt diese rechtskräftige Verurteilung wie Befriedigung."
    [judgmentId] (f.judgmentGuard r)
    (do let final ← r.judgment.final.time; let invoked ← exercised; some (max final invoked))]) ++
  f.rank.elim [] (fun r => [branch "verified-insolvency-rank-for-slice" r.claim.subject
    s!"Für diesen Ausschnitt wird die rechtsgeprüfte Insolvenzordnung angewandt: {r.allocation}."
    [rankingId] (.all [applies, r.claim.qualified c f.heir [rankingId], r.claim.debt.origin.protectedDebt,
      .check "Rangbefund für den bezeichneten Ausschnitt liegt vor" (!r.allocation.isEmpty),
      .fact "Der konkrete Rang und seine Verteilungswirkungen nach dem Insolvenzrecht sind geprüft"
        r.checkedUnderInsO [rankingId]]) exercised]) ++
  f.valuePayment.elim [] (fun v => [branch "testamentary-shortfall-value-payment" v.asset
    "Durch wirksame Zahlung des Werts wendet der Erbe die Herausgabe dieses noch vorhandenen Nachlassgegenstands ab."
    [replacementId, testamentaryShortfallId] (.all [f.testamentaryRefusal, applies, v.qualified c,
      before "Ausübung der Einrede geht der auf sie bezogenen Wertzahlung voraus" exercised v.payment.time [replacementId]]) v.payment.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.context f.findings
  ["Voraussetzungen, bezifferter ungedeckter Teil, Ausübung und relative Folgewirkungen werden getrennt geprüft. Genaue Prioritäten nach § 327 InsO und einzelne Ansprüche aus §§ 1978 und 1979 bleiben Rechtsbefunde.",
   "Aufhebung oder Einstellung mangels kostendeckender Masse unterscheidet sich von einer Anzeige der Masseunzulänglichkeit. Ein Wertausgleich betrifft nur die Herausgabe des bezeichneten noch vorhandenen Gegenstands."]

end InsufficientEstate
namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 2, 100, .yes, .yes⟩
private def heir : Party := ⟨"H", .yes⟩
private def access : AccessToRestriction := ⟨.no, .no, .no, .no⟩
private def administration : Procedure := ⟨⟨"Verwaltung A", "Nachlass N", .administration, .at 20, .yes, .yes, .yes⟩, .yes⟩
private def insolvency : Procedure := ⟨⟨"Insolvenz I", "Nachlass N", .estateInsolvency, .at 60, .yes, .unknown, .no⟩, .no⟩
private def administrator : Administrator := ⟨"V", "Nachlass N", "Verwaltung A", .at 21, .yes⟩
private def debt (source : Origin := .decedent) (id : String := "F") (creditor : String := "G") : Debt :=
  ⟨id, "Nachlass N", "H", creditor, source, .yes⟩
private def claim (source : Origin := .decedent) (id : String := "F") (creditor : String := "G") : Claim :=
  ⟨debt source id creditor, "bezeichneter Ausschnitt", .general, .yes⟩

private def administratorActs : Management.Facts := {
  context := ctx "E1985-administrator-responsibilities" "V ist bestellt. Der konkret bezeichnete Vorgang gehört zur Amtsführung für diesen Nachlass. Eine Forderung aus der Amtsführung ist gesondert bestätigt."
  procedure := administration
  administrator
  act := "Verwaltung des Nachlassvermögens"
  relevantAt := 50
  involvesEstate := .yes
  creditorClaim := some ⟨"Gläubigeranspruch R", "C", "Verwaltung des Nachlassvermögens", .yes⟩ }

private def unprovedManagementClaim : Management.Facts := { administratorActs with
  context := ctx "E1985-creditor-claim-open" "V ist auch gegenüber Gläubigern verantwortlich. Ob hier ein Anspruch aus einem konkreten Verwaltungsvorgang entstanden ist, bleibt offen."
  creditorClaim := some ⟨"Gläubigeranspruch R", "C", "Verwaltung des Nachlassvermögens", .unknown⟩ }

private def notInOffice : Management.Facts := { administratorActs with
  context := ctx "E1985-before-appointment" "Die Tätigkeit erfolgte bei t=18. Die Verwaltung wurde erst bei t=20 angeordnet und V bei t=21 bestellt."
  relevantAt := 18 }

private def remuneration : Management.Facts := { administratorActs with
  context := ctx "E1987-official-work" "Eine konkrete Amtstätigkeit von V ist bei t=45 belegt. Zur Angemessenheit der bezifferten Vergütung liegt noch keine Beurteilung vor."
  compensation := some ⟨"Nachlassinventar erstellt", .at 45, .yes, .unknown⟩ }

private def compensationNotOfficial : Management.Facts := { remuneration with
  context := ctx "E1987-private-work" "Die zur Vergütung gestellte Tätigkeit war nach gesonderter Feststellung eine reine Privattätigkeit."
  compensation := some ⟨"Private Tätigkeit", .at 45, .no, .yes⟩ }

private def knownItem (kind : Handover.PendingKind) : Handover.Entry := {
  debt := debt
  kind
  knownEstateClaim := .yes
  paid := .absent
  fullySettled := .no
  security := ⟨"G", "F", .absent, .no⟩
  conditionRemote := .no
  noPresentValue := .no }

private def handover (id description : String) (entries : List Handover.Entry)
    (complete : Evidence := .yes) : Handover.Facts := {
  context := ctx id description
  heir
  procedure := administration
  administrator
  viewedAt := 65
  knownLiabilities := entries
  completeAsToKnownLiabilities := complete }

private def paid : Handover.Facts := handover "E1986-known-debts-settled"
  "Die bekannte Nachlassverbindlichkeit wurde vor der vorgesehenen Ausantwortung wirksam vollständig berichtigt. Die Akte über bekannte Verbindlichkeiten ist vollständig."
  [{ (knownItem .payable) with paid := .at 55, fullySettled := .yes }]

private def knownUnpaid : Handover.Facts := handover "E1986-unpaid-blocks-even-with-incomplete-ledger"
  "Die Akte ist unvollständig. Eine bekannte und sofort berichtigbare Nachlassverbindlichkeit ist zwar besichert, aber nachweislich noch nicht berichtigt."
  [{ (knownItem .payable) with security := ⟨"G", "F", .at 52, .yes⟩ }] .unknown

private def ledgerOpen : Handover.Facts := handover "E1986-ledger-open"
  "Die verfügbaren Unterlagen sind ausdrücklich unvollständig. Ob weitere im Verfahren bekannte Forderungen abzudecken sind, ist offen."
  [] .no

private def disputedButSecured : Handover.Facts := handover "E1986-disputed-secured"
  "Die Forderung des G ist streitig. G hat für genau diese Forderung vor Ausantwortung wirksam ausreichende Sicherheit erhalten."
  [{ (knownItem .disputed) with debt := { debt with established := .unknown }, security := ⟨"G", "F", .at 52, .yes⟩ }]

private def temporarilyDoesNotPay : Handover.Facts := handover "E1986-performance-temporarily-impossible"
  "Berichtigung ist zeitweilig nicht ausführbar. Der richtigen Person wurde vorher eine rechtlich ausreichende Sicherheit geleistet."
  [{ (knownItem .temporarilyImpossible) with security := ⟨"G", "F", .at 52, .yes⟩ }]

private def securityMissing : Handover.Facts := handover "E1986-disputed-not-secured"
  "Forderung ist streitig, nicht berichtigt und es ist ausdrücklich keine Sicherheit geleistet."
  [knownItem .disputed]

private def secondCreditorOnly : Handover.Facts := handover "E1986-security-for-different-claim"
  "Die einzige vorgelegte Sicherheitsurkunde betrifft eine andere Forderung. Ob G die benötigte Sicherheit erhalten hat, lässt sich nicht feststellen."
  [{ (knownItem .disputed) with security := ⟨"Andere Person", "Q", .at 54, .yes⟩ }]

private def remoteWithoutValue : Handover.Facts := handover "E1986-remote-and-without-value"
  "Die Bedingung ist ausstehend und ihr Eintritt äußerst fern. Daher hat die Forderung nach Rechtsprüfung keinen gegenwärtigen Vermögenswert."
  [{ (knownItem .conditionalPending) with conditionRemote := .yes, noPresentValue := .yes }]

private def remoteButValuable : Handover.Facts := handover "E1986-remote-but-value-exists"
  "Der Bedingungseintritt ist fern, doch die Forderung besitzt einen gegenwärtigen Vermögenswert. Ihr Gläubiger erhielt keine Sicherheit."
  [{ (knownItem .conditionalPending) with conditionRemote := .yes, noPresentValue := .no }]

private def openedEndsAdministration : Termination.Facts := {
  context := ctx "E1988-insolvency-ends-administration" "Bis t=60 bestand die Verwaltung. Gericht eröffnet bei t=60 das Nachlassinsolvenzverfahren."
  administration := administration
  newInsolvency := some insolvency
  administrationActiveBeforeOpening := .yes }

private def mereInsolvencyRequest : Termination.Facts := { openedEndsAdministration with
  context := ctx "E1988-insolvency-request-only" "Ein Insolvenzantrag liegt vor, eine Eröffnungsentscheidung wurde nicht getroffen."
  newInsolvency := some { insolvency with event := { insolvency.event with kind := .applicationOnly } } }

private def canLift : Termination.Facts := {
  context := ctx "E1988-costs-may-lift" "Kostendeckende Masse für die Verwaltung fehlt. Eine tatsächliche Aufhebung ist noch nicht ergangen."
  administration := administration
  noAssetsToCoverCosts := .yes
  lifting := some ⟨"Verwaltung A", "Nachlass N", .absent, .yes, .yes, .yes⟩ }

private def didLift : Termination.Facts := { canLift with
  context := ctx "E1988-costs-actual-lift" "Nachlassgericht hebt die Verwaltung wegen fehlender Kostendeckung bei t=52 tatsächlich und wirksam auf."
  lifting := some ⟨"Verwaltung A", "Nachlass N", .at 52, .yes, .yes, .yes⟩ }

private def costCoverOpen : Termination.Facts := { canLift with
  context := ctx "E1988-costs-open" "Ob Masse in zur Kostendeckung hinreichender Höhe vorhanden ist, bleibt offen."
  noAssetsToCoverCosts := .unknown }

private def postInsolvency (id description : String) (kind : Termination.EndKind) : Termination.PostInsolvency := {
  context := ctx id description
  heir
  claim := claim
  opening := insolvency
  ending := ⟨"Nachlass N", "Insolvenz I", kind, .at 85, .yes⟩
  access
  account := some ⟨80, 65, 30, .yes⟩ }

private def distribution : Termination.PostInsolvency := postInsolvency "E1989-mass-distribution"
  "Nachlassinsolvenz endet wirksam bei t=85 nach ausgeführter Verteilung. Für die ausgewählte Forderung sind Vergleichsrechnung und Voraussetzungen nach § 1973 geprüft." .massDistribution

private def plan : Termination.PostInsolvency := postInsolvency "E1989-insolvency-plan"
  "Die Beendigung durch Insolvenzplan bei t=85 ist wirksam. Die verbliebene Masse reicht für diesen Forderungsausschnitt nicht aus." .insolvencyPlan

private def merePlan : Termination.PostInsolvency := { plan with
  context := ctx "E1989-plan-without-termination" "Ein Insolvenzplan liegt vor; das Nachlassinsolvenzverfahren ist noch nicht beendet."
  ending := { plan.ending with ended := .absent } }

private def endedForCosts : Termination.PostInsolvency := postInsolvency "E1989-insolvency-discontinued-for-cost"
  "Nachlassinsolvenz wurde aus Kostengründen eingestellt. Grund war weder eine Verteilung noch ein Insolvenzplan." .costsDiscontinuance

private def endingReasonOpen : Termination.PostInsolvency := postInsolvency "E1989-ending-reason-open"
  "Das Insolvenzverfahren ist tatsächlich beendet. Der rechtlich maßgebliche Beendigungsgrund ist noch nicht ermittelt." .undetermined

private def exercise (q : Claim := claim) (atTime : Tick := 40) : InsufficientEstate.Exercise :=
  ⟨q.debt.id, q.extent, q.debt.claimant, "H", .at atTime, .yes⟩

private def costObstacle (kind : InsufficientEstate.ObstacleKind) (when : Tick := 30)
    (original : Option Procedure := none) : InsufficientEstate.Obstacle :=
  ⟨"Nachlass N", kind, .at when, .yes, .yes, original⟩

private def costCase (id description : String) : InsufficientEstate.Facts := {
  context := ctx id description
  heir
  claim := claim
  access
  obstacle := some (costObstacle .administrationNotFeasible)
  funds := ⟨60, 100, .yes⟩
  exercise := some (exercise claim) }

private def costInsufficient : InsufficientEstate.Facts := costCase "E1990-partial-refusal-and-delivery"
  "Nachlassverwaltung ist wegen fehlender Kostendeckung nicht tunlich. Für die Forderung 100 sind nur 60 verfügbar, und H erhebt bei t=40 gegenüber G die Einrede."

private def notRaised : InsufficientEstate.Facts := { (costCase "E1990-defense-not-exercised"
    "Die Einrede ist verfügbar. Der Erbe hat sie G gegenüber ausdrücklich noch nicht erhoben.") with
  exercise := some { (exercise claim) with spoken := .absent, assertedDefense := .no } }

private def insolvencyNotFeasible : InsufficientEstate.Facts := { (costCase "E1990-insolvency-not-feasible"
    "Die Eröffnung der Nachlassinsolvenz ist mangels kostendeckender Masse rechtlich als nicht tunlich beurteilt.") with
  obstacle := some (costObstacle .insolvencyNotFeasible) }

private def administrationLifted : InsufficientEstate.Facts := { (costCase "E1990-administration-lifted-for-cost"
    "Die zuvor angeordnete Verwaltung wurde wegen Kostenmangels rechtswirksam aufgehoben und H erhebt anschließend die Einrede.") with
  obstacle := some (costObstacle .liftedAdministration 35 (some administration)) }

private def insolvencyDiscontinued : InsufficientEstate.Facts := { (costCase "E1990-insolvency-discontinued-for-cost"
    "Das zuvor eröffnete Nachlassinsolvenzverfahren ist bei t=73 mangels kostendeckender Masse wirksam eingestellt worden.") with
  obstacle := some (costObstacle .discontinuedInsolvency 73 (some insolvency))
  exercise := some (exercise claim 80) }

private def insufficientMassNotice : InsufficientEstate.Facts := { (costCase "E1990-mass-insufficiency-not-costs"
    "Der Insolvenzverwalter zeigt bei laufendem Verfahren Masseunzulänglichkeit trotz gedeckter Verfahrenskosten an.") with
  obstacle := some { (costObstacle .other) with costsUncovered := .no } }

private def fundsOpen : InsufficientEstate.Facts := { (costCase "E1990-availability-open"
    "Das Kostenhindernis ist belegt. Die für diese Forderung aus dem Nachlass verfügbaren Mittel sind noch nicht verlässlich ermittelt.") with
  funds := ⟨0, 0, .no⟩ }

private def levyPledge : InsufficientEstate.Facts := { (costCase "E1990-post-death-enforcement-pledge"
    "Nach dem Erbfall erlangt G durch Zwangsvollstreckung ein Pfandrecht an X. Kostenbedingte Einrede und Sicherung werden für denselben Anspruch beurteilt.") with
  laterSecurity := some ⟨"X", "G", "F", .pledge, .enforcement, .at 25, .yes⟩ }

private def arrestMortgage : InsufficientEstate.Facts := { (costCase "E1990-post-death-arrest-mortgage"
    "G hat erst nach Erbfall durch Arrestvollziehung eine Hypothek erworben.") with
  laterSecurity := some ⟨"X", "G", "F", .mortgage, .executionOfArrest, .at 25, .yes⟩ }

private def interimPriority : InsufficientEstate.Facts := { (costCase "E1990-post-death-interim-priority-notice"
    "G hat nach Erbfall im Wege einstweiliger Verfügung eine Vormerkung auf X erlangt.") with
  laterSecurity := some ⟨"X", "G", "F", .priorityNotice, .interimOrder, .at 25, .yes⟩ }

private def voluntarySecurity : InsufficientEstate.Facts := { (costCase "E1990-no-statutory-acquisition-method"
    "Eine Sicherung wurde rechtsgeschäftlich aus eigenem Entschluss bestellt. Der geprüfte Erwerb ist keiner der Wege des § 1990 Abs. 2.") with
  laterSecurity := some ⟨"X", "G", "F", .priorityNotice, .voluntary, .at 25, .yes⟩ }

private def protectedDebtClaim : Claim := claim (.heirAsSuch .mandatoryShare) "P" "K"

private def forMergerRankAndVerdict : InsufficientEstate.Facts := { (costCase "E1991-relative-effects-after-exercise"
    "H erhebt die Einrede gegen G. Das Verhältnis zu G war durch Vereinigung erloschen. Ein Urteil über die weitere Nachlassforderung K ist rechtskräftig und wirkt gegenüber L. Der konkrete Insolvenzrang dieser weiteren Pflichtteilsforderung ist vorgeprüft.") with
  merged := some ⟨"Ausgangsverhältnis Z", "G", "H", .at 2, .yes, .yes⟩
  verdict := some ⟨protectedDebtClaim, ⟨"Nachlass N", "H", "K", "P", "bezeichneter Ausschnitt", "L", .at 35, .yes, .yes⟩⟩
  rank := some ⟨protectedDebtClaim, .yes, "Pflichtteilsrang nach § 39 InsO und vor den im Fall nachrangigen Vermächtnis- oder Auflagenforderungen"⟩ }

private def otherMergerCreditor : InsufficientEstate.Facts := { forMergerRankAndVerdict with
  context := ctx "E1991-merger-effect-not-for-other-creditor" "Das vereinigte Rechtsverhältnis betrifft K. Die festgestellte Einrede wurde allein dem G gegenüber ausgeübt."
  merged := some ⟨"Ausgangsverhältnis Z", "K", "H", .at 2, .yes, .yes⟩ }

private def verdictNotFinal : InsufficientEstate.Facts := { forMergerRankAndVerdict with
  context := ctx "E1991-judgment-finality-open" "Ein Urteil ist vorhanden, aber seine Rechtskraft zu diesem Zeitpunkt ist noch nicht geklärt."
  verdict := some ⟨protectedDebtClaim, ⟨"Nachlass N", "H", "K", "P", "bezeichneter Ausschnitt", "L", {}, .yes, .yes⟩⟩ }

private def verdictSameCreditor : InsufficientEstate.Facts := { forMergerRankAndVerdict with
  context := ctx "E1991-judgment-same-creditor" "Die Befriedigungswirkung soll gegenüber genau dem im Urteil begünstigten Gläubiger als eigenständige Folge des § 1991 Abs. 3 geprüft werden."
  verdict := some ⟨protectedDebtClaim, ⟨"Nachlass N", "H", "K", "P", "bezeichneter Ausschnitt", "K", .at 35, .yes, .yes⟩⟩ }

private def rankStillOpen : InsufficientEstate.Facts := { forMergerRankAndVerdict with
  context := ctx "E1991-rank-open" "Die Pflicht zur insolvenzentsprechenden Berichtigung gilt. Die genaue Rangfolge für den ausgewählten Anspruchsausschnitt ist noch offen."
  rank := some ⟨protectedDebtClaim, .unknown, "Rang nach den konkreten Insolvenzregeln"⟩ }

private def legacyClaim : Claim := claim (.heirAsSuch .legacy)
private def burdenLedger : InsufficientEstate.TestamentaryBalance := {
  measuredAt := 28
  assets := 100
  accounts := ⟨[⟨"Altschuld", .decedent, 55⟩, ⟨"Pflichtteil", .heirAsSuch .mandatoryShare, 25⟩,
    ⟨"Vermächtnis", .heirAsSuch .legacy, 35⟩, ⟨"Auflage", .heirAsSuch .testamentaryCharge, 10⟩], .yes⟩
  valuationLegallyComplete := .yes }

private def byTestament : InsufficientEstate.Facts := { (costCase "E1992-testamentary-cause-independent"
    "Übrige Nachlassverbindlichkeiten sind mit 80 bei 100 Vermögen gedeckt. Vermächtnis und Auflage erhöhen die Verbindlichkeiten um 45. Ein Kostenhindernis nach § 1990 besteht ausdrücklich nicht.") with
  claim := legacyClaim
  obstacle := some { (costObstacle .other) with costsUncovered := .no }
  testamentaryBalance := some burdenLedger
  exercise := some (exercise legacyClaim)
  funds := ⟨15, 35, .yes⟩ }

private def chargeCause : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-charge-only" "Auch die eine ausgewiesene Auflage von 45 führt erst zur Überschuldung, da den übrigen 80 Verpflichtungen 100 Vermögen gegenüberstehen."
  claim := claim (.heirAsSuch .testamentaryCharge)
  testamentaryBalance := some { burdenLedger with accounts :=
    ⟨[⟨"Altschuld", .decedent, 80⟩, ⟨"Auflage", .heirAsSuch .testamentaryCharge, 45⟩], .yes⟩ }
  exercise := some (exercise (claim (.heirAsSuch .testamentaryCharge))) }

private def independentDeficit : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-ordinary-debts-already-insolvent" "Schon die Nachlassschulden ohne Vermächtnis und Auflage übersteigen das Vermögen."
  testamentaryBalance := some { burdenLedger with assets := 60 } }

private def mandatoryShareNotSpecial : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-no-special-defense-for-mandatory-share" "Die Überschuldung beruht auf Vermächtnislasten. Geprüft wird jedoch die besondere Einrede gegenüber einer Pflichtteilsforderung."
  claim := protectedDebtClaim
  exercise := some (exercise protectedDebtClaim) }

private def originOpen : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-debt-kind-open" "Die Überschuldung aus Vermächtnis- oder Auflagenlasten ist belegt. Ob gerade diese Verbindlichkeit auf einem Vermächtnis oder einer Auflage beruht, ist offen."
  claim := claim .unsettled
  exercise := some (exercise (claim .unsettled)) }

private def paidReplacement : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-substitution-payment" "Nach der gesetzlich gestützten Geltendmachung zahlt H für einen noch vorhandenen Gegenstand seinen rechtsgeprüften Wert zur Abwendung der Herausgabe."
  valuePayment := some ⟨"Nachlassgegenstand X", .yes, 15, .yes, .at 65, 15, .yes⟩ }

private def paymentTooSmall : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-incomplete-value-payment" "Die bestimmte Zahlung von 14 erreicht den geprüften Wert von 15 für den herauszugebenden Gegenstand nicht."
  valuePayment := some ⟨"Nachlassgegenstand X", .yes, 15, .yes, .at 65, 14, .yes⟩ }

private def causationLedgerOpen : InsufficientEstate.Facts := { byTestament with
  context := ctx "E1992-ledger-incomplete" "Die für den Kausalvergleich vorgeschlagenen Beträge stammen aus einem ausdrücklich unvollständigen Vermögensbefund."
  testamentaryBalance := some { burdenLedger with valuationLegallyComplete := .no } }

def cases : List PackageCase :=
  [administratorActs, unprovedManagementClaim, notInOffice, remuneration, compensationNotOfficial].map Management.Facts.toPackageCase ++
  [paid, knownUnpaid, ledgerOpen, disputedButSecured, temporarilyDoesNotPay, securityMissing, secondCreditorOnly,
    remoteWithoutValue, remoteButValuable].map Handover.Facts.toPackageCase ++
  [openedEndsAdministration, mereInsolvencyRequest, canLift, didLift, costCoverOpen].map Termination.Facts.toPackageCase ++
  [distribution, plan, merePlan, endedForCosts, endingReasonOpen].map Termination.PostInsolvency.toPackageCase ++
  [costInsufficient, notRaised, insolvencyNotFeasible, administrationLifted, insolvencyDiscontinued, insufficientMassNotice,
    fundsOpen, levyPledge, arrestMortgage, interimPriority, voluntarySecurity, forMergerRankAndVerdict, otherMergerCreditor,
    verdictNotFinal, verdictSameCreditor, rankStillOpen, byTestament, chargeCause, independentDeficit, mandatoryShareNotSpecial,
    originOpen, paidReplacement, paymentTooSmall, causationLedgerOpen].map InsufficientEstate.Facts.toPackageCase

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
theorem administrativeDutiesChecked :
    supported administratorActs.findings "administrator-must-manage-estate" = true ∧
    supported administratorActs.findings "administrator-must-settle-estate-debts" = true ∧
    supported administratorActs.findings "administrator-responsible-to-estate-creditors" = true ∧
    supported administratorActs.findings "administrator-accounting-and-petition-rules-by-analogy" = true ∧
    supported administratorActs.findings "administrator-liability-claim-attributed-to-estate" = true ∧
    unresolved unprovedManagementClaim.findings "administrator-liability-claim-attributed-to-estate" = true ∧
    refuted notInOffice.findings "administrator-responsible-to-estate-creditors" = true ∧
    supported remuneration.findings "administrator-entitled-to-reasonable-remuneration" = true ∧
    unresolved remuneration.findings "specified-remuneration-reasonable" = true ∧
    refuted compensationNotOfficial.findings "administrator-entitled-to-reasonable-remuneration" = true := by decide

open Examples in
theorem handoverChecked :
    supported paid.findings "handover-creditor-protection-satisfied" = true ∧
    supported knownUnpaid.findings "handover-blocked-by-known-liability" = true ∧
    refuted knownUnpaid.findings "handover-creditor-protection-satisfied" = true ∧
    refuted knownUnpaid.findings "security-satisfies-handover-condition" = true ∧
    unresolved ledgerOpen.findings "handover-creditor-protection-satisfied" = true ∧
    supported disputedButSecured.findings "security-satisfies-handover-condition" = true ∧
    supported disputedButSecured.findings "handover-creditor-protection-satisfied" = true ∧
    supported temporarilyDoesNotPay.findings "security-satisfies-handover-condition" = true ∧
    refuted securityMissing.findings "handover-creditor-protection-satisfied" = true ∧
    unresolved secondCreditorOnly.findings "handover-creditor-protection-satisfied" = true ∧
    supported remoteWithoutValue.findings "remote-conditional-claim-needs-no-security" = true ∧
    supported remoteWithoutValue.findings "handover-creditor-protection-satisfied" = true ∧
    refuted remoteButValuable.findings "remote-conditional-claim-needs-no-security" = true ∧
    supported remoteButValuable.findings "handover-blocked-by-known-liability" = true := by decide

open Examples in
theorem terminationChecked :
    supportedAt openedEndsAdministration.findings "insolvency-opening-terminates-administration" 60 = true ∧
    refuted mereInsolvencyRequest.findings "insolvency-opening-terminates-administration" = true ∧
    supported canLift.findings "administration-may-be-lifted-for-cost" = true ∧
    refuted canLift.findings "administration-lifted-for-cost-observed" = true ∧
    supportedAt didLift.findings "administration-lifted-for-cost-observed" 52 = true ∧
    unresolved costCoverOpen.findings "administration-may-be-lifted-for-cost" = true := by decide

open Examples in
theorem insolvencyConclusionChecked :
    supportedAt distribution.findings "section-1973-applies-after-insolvency" 85 = true ∧
    supported plan.findings "section-1973-applies-after-insolvency" = true ∧
    supported plan.findings "refusal-after-insolvency-from-verified-remainder" = true ∧
    refuted merePlan.findings "section-1973-applies-after-insolvency" = true ∧
    refuted endedForCosts.findings "section-1973-applies-after-insolvency" = true ∧
    unresolved endingReasonOpen.findings "section-1973-applies-after-insolvency" = true := by decide

open Examples in
theorem insufficiencyChecked :
    costInsufficient.funds.refusable = 40 ∧
    supported costInsufficient.findings "insufficient-estate-refusal" = true ∧
    supported costInsufficient.findings "estate-to-be-delivered-for-enforcement" = true ∧
    supported notRaised.findings "insufficient-estate-refusal" = true ∧
    refuted notRaised.findings "estate-to-be-delivered-for-enforcement" = true ∧
    supported insolvencyNotFeasible.findings "insufficient-estate-refusal" = true ∧
    supported administrationLifted.findings "insufficient-estate-refusal" = true ∧
    supported insolvencyDiscontinued.findings "insufficient-estate-refusal" = true ∧
    refuted insufficientMassNotice.findings "insufficient-estate-refusal" = true ∧
    unresolved fundsOpen.findings "insufficient-estate-refusal" = true ∧
    supported levyPledge.findings "later-security-leaves-insufficiency-defense-intact" = true ∧
    supported arrestMortgage.findings "later-security-leaves-insufficiency-defense-intact" = true ∧
    supported interimPriority.findings "later-security-leaves-insufficiency-defense-intact" = true ∧
    refuted voluntarySecurity.findings "later-security-leaves-insufficiency-defense-intact" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem relativeConsequencesChecked :
    supported forMergerRankAndVerdict.findings "previous-management-rules-apply-after-exercise" = true ∧
    refuted notRaised.findings "previous-management-rules-apply-after-exercise" = true ∧
    supportedAt forMergerRankAndVerdict.findings "relative-merger-extinction-observed" 2 = true ∧
    supportedAt forMergerRankAndVerdict.findings "merged-relationship-relatively-preserved" 40 = true ∧
    refuted otherMergerCreditor.findings "merged-relationship-relatively-preserved" = true ∧
    supportedAt forMergerRankAndVerdict.findings "judgment-counts-for-another-creditor" 40 = true ∧
    unresolved verdictNotFinal.findings "judgment-counts-for-another-creditor" = true ∧
    refuted verdictSameCreditor.findings "judgment-counts-for-another-creditor" = true ∧
    supported rankStillOpen.findings "protected-debts-settled-by-insolvency-order" = true ∧
    unresolved rankStillOpen.findings "verified-insolvency-rank-for-slice" = true ∧
    supported forMergerRankAndVerdict.findings "verified-insolvency-rank-for-slice" = true := by decide

open Examples in
theorem testamentaryShortfallChecked :
    burdenLedger.accounts.relevantLiabilities = 80 ∧ burdenLedger.burdenTotal = 45 ∧
    supported byTestament.findings "refusal-for-testamentary-overindebtedness" = true ∧
    refuted byTestament.findings "insufficient-estate-refusal" = true ∧
    supported byTestament.findings "estate-to-be-delivered-for-enforcement" = true ∧
    supported chargeCause.findings "refusal-for-testamentary-overindebtedness" = true ∧
    refuted independentDeficit.findings "refusal-for-testamentary-overindebtedness" = true ∧
    refuted mandatoryShareNotSpecial.findings "refusal-for-testamentary-overindebtedness" = true ∧
    unresolved originOpen.findings "refusal-for-testamentary-overindebtedness" = true ∧
    supportedAt paidReplacement.findings "testamentary-shortfall-value-payment" 65 = true ∧
    refuted paymentTooSmall.findings "testamentary-shortfall-value-payment" = true ∧
    unresolved causationLedgerOpen.findings "refusal-for-testamentary-overindebtedness" = true := by decide

def package : Package :=
  ⟨"estate-administration-conclusion", "BGB §§ 1985–1992 – Ausantwortung und Einreden der Erbenhaftung", Examples.cases⟩

end GermanLegalLean.BGB.EstateAdministrationConclusion
